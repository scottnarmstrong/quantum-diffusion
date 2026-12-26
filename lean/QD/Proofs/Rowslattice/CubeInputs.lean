module

public import QD.Proofs.Rowslattice.CubeSample
public import QD.Proofs.Rowslattice.CubeSize
public import QD.Proofs.Rowslattice.Boundary
public import QD.Lib.CutBlock

/-!
# Proposition 18.2, piece (a): the hypotheses of `meshOk_of_sample` from the conclusions of the rows inputs

proof of Proposition 18.2. At one sample (cube path `Hs`, field fixed):
* `leading_hL`: the conclusion of Lemma 18.7 at one entry, two upper parameters `z₁, z₂`, signs `up₁, up₂` and a test `f`
  (both sign cases) is the hypothesis `hL` of `meshOk_of_sample`, with `κ = Ψ_f` (`0` for equal signs) and the multiplier
  `f_r = sampleScaled r f`;
* `initial_hab`, `initial_hE`: the first clause of Lemma 18.3 gives `ha, hb` (the resolvents at `s_b` against `G_{s_J}(E)`)
  and `hE` (`G_1(E + ir⁻²)` against `G_{s_J}(E)`, at the entry `(E, r⁻², [E + ir⁻²])` of the list);
* `branches_of_rowsEvent`: x.rows-event gives the stability branches at every time `s ∈ [s_J, 1]` for the parameters of an entry
  with `η > 0`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate ComplexOrder NNReal

namespace QD.Rowslattice

variable {M : ℕ} {Λ : Finset Site}

/-- **The hypothesis `hL` of `meshOk_of_sample` from Lemma 18.7.** -/
lemma leading_hL {Hs1 GE Ga Gb : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {S : Matrix Λ Λ ℝ} {z₁ z₂ : ℂ}
    (hz₁ : 0 < z₁.im) (hz₂ : 0 < z₂.im) (up₁ up₂ : Bool) (g1 : ℂ → Λ → ℂ) (D : Matrix (Fin 3) (Fin 3) ℝ)
    {r J ε₀ : ℝ} (f : R3 → ℝ) {x y : Site} (hx : x ∈ Λ) (hy : y ∈ Λ)
    (hlead : ∀ ψ₂ ψ₁ : Λ × Fin M → ℂ, (∀ a : Λ × Fin M, a.1 ≠ ⟨x, hx⟩ → ψ₂ a = 0) →
      (∀ a : Λ × Fin M, a.1 ≠ ⟨y, hy⟩ → ψ₁ a = 0) → rowForm J GE ψ₁ = 1 → rowForm J GE ψ₂ = 1 →
      let G1₁ := M13.signedRes up₁ (shiftedResolvent Hs1 S ((1 : ℝ≥0) : ℝ) z₁ (g1 z₁))
      let G1₂ := M13.signedRes up₂ (shiftedResolvent Hs1 S ((1 : ℝ≥0) : ℝ) z₂ (g1 z₂))
      let fr : Λ → ℂ := fun w => ((sampleScaled r f w.1 : ℝ) : ℂ)
      let lhs : ℂ := ((r ^ 2)⁻¹ : ℂ) * M13.rowPair (rowVector G1₂ G1₁ ψ₂ ψ₁) fr
      (up₁ ≠ up₂ →
        ‖lhs - (star ψ₂ ⬝ᵥ (((2 * Complex.I)⁻¹ • difOf up₁ up₂ Ga Gb) *ᵥ ψ₁)) *
            rowSolutionPair D r (M13.signedParam up₁ z₁) (M13.signedParam up₂ z₂) f (r⁻¹ • Site.toE x)‖ ≤ ε₀) ∧
      (up₁ = up₂ → ‖lhs‖ ≤ ε₀)) :
    ∀ ψ₂ ψ₁ : Λ × Fin M → ℂ, (∀ a : Λ × Fin M, a.1 ≠ ⟨x, hx⟩ → ψ₂ a = 0) →
      (∀ a : Λ × Fin M, a.1 ≠ ⟨y, hy⟩ → ψ₁ a = 0) → rowForm J GE ψ₁ = 1 → rowForm J GE ψ₂ = 1 →
      ‖((r ^ 2)⁻¹ : ℂ) * M13.rowPair (rowVector (M13.signedRes up₂ ((Hs1 - z₂ • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹))
          (M13.signedRes up₁ ((Hs1 - z₁ • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹)) ψ₂ ψ₁)
          (fun p => (fun w : Site => ((sampleScaled r f w : ℝ) : ℂ)) p.1) -
        (star ψ₂ ⬝ᵥ (((2 * Complex.I)⁻¹ • difOf up₁ up₂ Ga Gb) *ᵥ ψ₁)) *
          rowSolutionPair D r (M13.signedParam up₁ z₁) (M13.signedParam up₂ z₂) f (r⁻¹ • Site.toE x)‖ ≤ ε₀ := by
  intro ψ₂ ψ₁ h₂ h₁ hf₁ hf₂
  have k := hlead ψ₂ ψ₁ h₂ h₁ hf₁ hf₂
  simp only [shiftedResolvent_one'] at k
  by_cases hup : up₁ = up₂
  · rw [rowSolutionPair_signed_eq_zero D r hz₁ hz₂ hup, mul_zero, sub_zero]
    exact k.2 hup
  · exact k.1 hup

/-- **`ha, hb` of `meshOk_of_sample` from Lemma 18.3**: the resolvent at `s_b` at a parameter of an entry against
`G_{s_J}(E)`, both orders of the sites. -/
lemma initial_hab {Hsb GE : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {S : Matrix Λ Λ ℝ} {sb : ℝ≥0} {z : ℂ} {g : Λ → ℂ} {e : ℝ}
    (hI : ∀ x y : Λ, matOpNorm (block (shiftedResolvent Hsb S sb z g - GE) x y) ≤ e) (x y : Λ) :
    ‖block (shiftedResolvent Hsb S sb z g - GE) x y‖ ≤ e ∧ ‖block (shiftedResolvent Hsb S sb z g - GE) y x‖ ≤ e :=
  ⟨hI x y, hI y x⟩

/-- **`hE` of `meshOk_of_sample` from Lemma 18.3** at time one (`shiftedResolvent` at `s = 1` is `(H₁ - z)⁻¹`). -/
lemma initial_hE {Hs1 GE : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {S : Matrix Λ Λ ℝ} {z : ℂ} {g : Λ → ℂ} {e : ℝ}
    (hI : ∀ x y : Λ, matOpNorm (block (shiftedResolvent Hs1 S ((1 : ℝ≥0) : ℝ) z g - GE) x y) ≤ e) (x y : Λ) :
    let G1r := (Hs1 - z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹
    ‖block (GE - G1r) x y‖ ≤ e ∧ ‖block (GE - G1r) y x‖ ≤ e ∧ ‖block (GE - G1r) x x‖ ≤ e ∧
      ‖block (GE - G1r) y y‖ ≤ e := by
  intro G1r
  have k : ∀ a b : Λ, ‖block (GE - G1r) a b‖ ≤ e := by
    intro a b
    have h := hI a b
    rw [shiftedResolvent_one'] at h
    rw [block_sub, norm_sub_rev, ← block_sub]
    exact h
  exact ⟨k x y, k y x, k x x, k y y⟩

lemma finalTime_toNNReal {n : ℕ} {η : ℝ} (hη : η ≠ 0) : (M7.finalTime n η).toNNReal = 1 := by
  simp only [M7.finalTime, hη, ↓reduceIte, Real.toNNReal_one]

/-- **Stability branches from x.rows-event**: at every time `s ∈ [s_J, 1]`, for every parameter of an entry with `η ≠ 0`. -/
lemma branches_of_rowsEvent {p : M9.Params} {κ : M13.RowsConstants} {μ : ℝ} {c : Cond} {j n : ℕ} {Λ : Finset (Fin 3 → ℤ)}
    [Nonempty Λ] {𝒢 : Finpartition Λ} {𝓛 : List (ℝ × ℝ × List ℂ)} {Ta : Finset ℝ≥0}
    {Hs : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hev : M13.RowsEvent p κ μ c M j Λ n 𝒢 𝓛 Ta Hs)
    {e : ℝ × ℝ × List ℂ} (he : e ∈ 𝓛) (hη : e.2.1 ≠ 0) {s : ℝ≥0} (hs₁ : (timeOf (lengthJ M p.B j)).toNNReal ≤ s)
    (hs₂ : s ≤ 1) : ∃ g : ℂ → Λ → ℂ, ∀ z ∈ e.2.2, M4.IsStabilityBranch (Hs s) (walkMatrix c Λ) s z (g z) := by
  classical
  have k := (hev e he).2.2.2.1.1 s hs₁ (by rw [finalTime_toNNReal hη]; exact hs₂)
  refine ⟨fun z => if hz : z ∈ e.2.2 then (k z hz).choose else 0, fun z hz => ?_⟩
  simp only [hz, ↓reduceDIte]
  exact (k z hz).choose_spec

/-- **`hC` of `meshOk_of_sample` from (15.1)**: the blocks of the cube resolvent against those of the lattice resolvent, at
the four pairs of `x, y`, from the vector clause of Proposition 15.1 at the columns `x` and `y`. -/
lemma cut_hC {A : Hil M →L[ℂ] Hil M} {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {x y : Site} (hx : x ∈ Λ) (hy : y ∈ Λ)
    {β : ℝ} (hβ : 0 ≤ β)
    (hcut : ∀ a ∈ ({x, y} : Set Site), ∀ ψ : Hil M, (∀ p : Site × Fin M, ψ p ≠ 0 → p.1 = a) →
      ‖A ψ - extendCubeVec (G *ᵥ restrictToCube Λ ψ)‖ ≤ β * ‖ψ‖) :
    ‖block G ⟨x, hx⟩ ⟨y, hy⟩ - siteBlock M A x y‖ ≤ β ∧ ‖block G ⟨y, hy⟩ ⟨x, hx⟩ - siteBlock M A y x‖ ≤ β ∧
      ‖block G ⟨x, hx⟩ ⟨x, hx⟩ - siteBlock M A x x‖ ≤ β ∧ ‖block G ⟨y, hy⟩ ⟨y, hy⟩ - siteBlock M A y y‖ ≤ β := by
  have k : ∀ (a : Site) (ha : a ∈ Λ), a ∈ ({x, y} : Set Site) → ∀ (b : Site) (hb : b ∈ Λ),
      ‖block G ⟨b, hb⟩ ⟨a, ha⟩ - siteBlock M A b a‖ ≤ β := by
    intro a ha ham b hb
    have h := QD.Lib.CutBlock.cut_block A G ha hβ (hcut a ham) b
    simp only [hb, ↓reduceDIte] at h
    rwa [norm_sub_rev]
  exact ⟨k y hy (Or.inr rfl) x hx, k x hx (Or.inl rfl) y hy, k x hx (Or.inl rfl) x hx, k y hy (Or.inr rfl) y hy⟩

/-- **`hB` of `meshOk_of_sample` from `BoundaryOk`**: the lattice blocks at `E + iη` against those at `E + iη₀`, `0 < η ≤ η₀`. -/
lemma boundary_hB {h : Mat M} (g : QD.Lib.ResolventLimit.Good h) {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M}
    (hΦ : UnboundedSpectral.IsBorelCalculus (hamOp h).closure Φ) {a b η₀ δ η E : ℝ} {S : Finset Site} (hab : a ≤ b)
    (hη₀ : 0 < η₀) (hB : BoundaryOk a b η₀ δ S h) {x y : Site} (hx : x ∈ S) (hy : y ∈ S) (hE : E ∈ Set.Icc a b)
    (hη : η ∈ Set.Ioc 0 η₀) :
    ∀ u ∈ ({x, y} : Set Site), ∀ v ∈ ({x, y} : Set Site),
      ‖siteBlock M (Φ fun s => ((s : ℂ) - ((E : ℂ) + (η : ℂ) * Complex.I))⁻¹) u v -
        resBlk ((E : ℂ) + (η₀ : ℂ) * Complex.I) u v h‖ ≤ δ := by
  have hS : ∀ u ∈ ({x, y} : Set Site), u ∈ S := by
    rintro u (rfl | rfl)
    exacts [hx, hy]
  intro u hu v hv
  have hz : ((E : ℂ) + (η : ℂ) * Complex.I).im ≠ 0 := by simpa using hη.1.ne'
  have k := boundaryOk_at g hab hη₀ hB (hS u hu) (hS v hv) hE hη
  rw [resBlk_eq g hΦ hz] at k
  exact k

/-- **`hlx` of `meshOk_of_sample`**: (15.2) at `E + iη₀` from `BoundaryOk` and the two-sided lag bounds of a boundary
block `B_{xx}`. -/
lemma lag_hl {h : Mat M} (g : QD.Lib.ResolventLimit.Good h) {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M}
    (hΦ : UnboundedSpectral.IsBorelCalculus (hamOp h).closure Φ) {a b η₀ δ E c c' : ℝ} {S : Finset Site} (hab : a ≤ b)
    (hη₀ : 0 < η₀) (hB : BoundaryOk a b η₀ δ S h) {x : Site} (hx : x ∈ S) (hE : E ∈ Set.Icc a b)
    {Bxx : Matrix (Fin M) (Fin M) ℂ} (hBxx : IsBoundaryBlock Φ E x x Bxx)
    (hlo : (matImPart Bxx - ((c : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosSemidef)
    (hhi : (((c' : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) - matImPart Bxx).PosSemidef) :
    ‖resBlk ((E : ℂ) + (η₀ : ℂ) * Complex.I) x x h - Bxx‖ ≤ δ ∧
      (matImPart Bxx - ((c : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosSemidef ∧
      (((c' : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) - matImPart Bxx).PosSemidef := by
  have hz : ((E : ℂ) + (η₀ : ℂ) * Complex.I).im ≠ 0 := by simpa using hη₀.ne'
  have k := boundaryBlock_sub_le g hΦ hab hη₀ hB hx hx hE hBxx
  rw [← resBlk_eq g hΦ hz] at k
  refine ⟨?_, hlo, hhi⟩
  rw [norm_sub_rev]
  exact k

/-- **`hd, hj` of `meshOk_of_sample` from the vector clause of Proposition 15.1**, for vectors at a site `a` of the cube at
distance
`≥ R` from its complement, at a parameter `z` with `0 < Im z ≤ 1`, with any `K` above the bound of (15.1). -/
lemma cut_hd {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} {H1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {Cc cc bn R K : ℝ} {n : ℕ}
    (hcutv : ∀ (E η R : ℝ), 0 < η → η ≤ 1 → 0 ≤ R →
      ∀ ψ : Hil M, (∀ p : Site × Fin M, ψ p ≠ 0 → p.1 ∈ Λ ∧ ∀ y : Site, y ∉ Λ → R ≤ (supDist p.1 y : ℝ)) →
        ‖Φ (fun s => ((s : ℂ) - ((E : ℂ) + (η : ℂ) * Complex.I))⁻¹) ψ -
            extendCubeVec ((H1 - ((E : ℂ) + (η : ℂ) * Complex.I) • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹ *ᵥ
              restrictToCube Λ ψ)‖ ≤ Cc * (n : ℝ) ^ 4 * bn * η ^ (-2 : ℤ) * Real.exp (-(cc * R * η / bn)) * ‖ψ‖ ∧
        ‖ContinuousLinearMap.adjoint (Φ (fun s => ((s : ℂ) - ((E : ℂ) + (η : ℂ) * Complex.I))⁻¹)) ψ -
            extendCubeVec (((H1 - ((E : ℂ) + (η : ℂ) * Complex.I) • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹)ᴴ *ᵥ
              restrictToCube Λ ψ)‖ ≤ Cc * (n : ℝ) ^ 4 * bn * η ^ (-2 : ℤ) * Real.exp (-(cc * R * η / bn)) * ‖ψ‖)
    {a : Site} (ha : a ∈ Λ) (hR : 0 ≤ R) (haR : ∀ y : Site, y ∉ Λ → R ≤ (supDist a y : ℝ)) {z : ℂ} (hz : 0 < z.im)
    (hz1 : z.im ≤ 1) (hK : Cc * (n : ℝ) ^ 4 * bn * z.im ^ (-2 : ℤ) * Real.exp (-(cc * R * z.im / bn)) ≤ K) :
    (∀ ψ : Hil M, (∀ p : Site × Fin M, ψ p ≠ 0 → p.1 = a) → ‖Φ (fun s => ((s : ℂ) - z)⁻¹) ψ -
      extendCubeVec ((H1 - z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹ *ᵥ restrictToCube Λ ψ)‖ ≤ K * ‖ψ‖) ∧
    (∀ ψ : Hil M, (∀ p : Site × Fin M, ψ p ≠ 0 → p.1 = a) →
      ‖ContinuousLinearMap.adjoint (Φ fun s => ((s : ℂ) - z)⁻¹) ψ -
      extendCubeVec (((H1 - z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹)ᴴ *ᵥ restrictToCube Λ ψ)‖ ≤ K * ‖ψ‖) := by
  have hzz : (z.re : ℂ) + (z.im : ℂ) * Complex.I = z := Complex.re_add_im z
  have k : ∀ ψ : Hil M, (∀ p : Site × Fin M, ψ p ≠ 0 → p.1 = a) → _ := fun ψ hψ =>
    hcutv z.re z.im R hz hz1 hR ψ fun p hp => by
      rw [hψ p hp]
      exact ⟨ha, haR⟩
  have hKψ : ∀ ψ : Hil M, Cc * (n : ℝ) ^ 4 * bn * z.im ^ (-2 : ℤ) * Real.exp (-(cc * R * z.im / bn)) * ‖ψ‖ ≤ K * ‖ψ‖ :=
    fun ψ => mul_le_mul_of_nonneg_right hK (norm_nonneg ψ)
  refine ⟨fun ψ hψ => ?_, fun ψ hψ => ?_⟩
  · have h := (k ψ hψ).1
    rw [hzz] at h
    exact h.trans (hKψ ψ)
  · have h := (k ψ hψ).2
    rw [hzz] at h
    exact h.trans (hKψ ψ)

end QD.Rowslattice
