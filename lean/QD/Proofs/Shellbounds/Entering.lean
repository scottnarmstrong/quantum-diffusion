module

public import QD.Proofs.Shellbounds.Conclusion
public import QD.Proofs.Shellbounds.Cut
public import QD.Proofs.Shellbounds.Numerics
public import QD.Lib.EntryOpNorm

/-!
# Proposition 19.4: the events give the good set

On the events of the inputs, the sample `H` lies in the good set: the uniform convergence of
the blocks (Proposition 3.4, at the run on `I''`) gives the Cauchy conditions; (15.2) of Proposition 15.2 the height
conditions; Proposition 15.1 the entry bound and the comparison of the resolvent entries of `H` and `H^Λ₁` on `𝖢⁺`; Lemma 19.9
the
conditions at the mesh energies and the hopping bounds.
-/

@[expose] public section

open Filter Topology QD.Lib.GoodHamSet QD.Lib.ResolventLimit QD.Lib.L1Shells UnboundedSpectral
open scoped Matrix ComplexOrder

namespace QD.Shellbounds

variable {M : ℕ}

/-- **The Cauchy conditions** from the uniform convergence of the blocks on `I'' ⊇ I'`. -/
lemma mem_cauchySet_of_blocks {h : Mat M} (g : QD.Lib.ResolventLimit.Good h) {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M}
    (hΦ : IsBorelCalculus (hamOp h).closure Φ) {a b a'' b'' : ℝ} (hsub : Set.Icc a b ⊆ Set.Icc a'' b'')
    {t : ℕ → Set (ℝ × ℝ × ℝ)} (ht : IsCauchyGrid a b t) (T : Finset (Site × Fin M))
    (hunif : ∀ x y : Site, ∃ Bf : ℝ → Matrix (Fin M) (Fin M) ℂ, ContinuousOn Bf (Set.Icc a'' b'') ∧
      TendstoUniformlyOn (fun (η : ℝ) (E : ℝ) => latticeResolventBlock Φ ((E : ℂ) + (η : ℂ) * Complex.I) x y) Bf (𝓝[>] 0)
        (Set.Icc a'' b'')) :
    h ∈ cauchySet T t := by
  refine mem_cauchySet ht fun x _ y _ => ?_
  obtain ⟨Bf, -, hB⟩ := hunif x.1 y.1
  have he : UniformContinuous fun A : Matrix (Fin M) (Fin M) ℂ => A x.2 y.2 :=
    UniformContinuous.comp (Pi.uniformContinuous_proj _ y.2) (Pi.uniformContinuous_proj _ x.2)
  refine ⟨fun E => Bf E x.2 y.2, ((he.comp_tendstoUniformlyOn hB).mono hsub).congr ?_⟩
  filter_upwards [self_mem_nhdsWithin] with q hq E _
  exact block_apply_eq g hΦ x.1 y.1 x.2 y.2 (ne_of_gt hq)

/-- **The height conditions** from (15.2). -/
lemma mem_heightSet_of_blocks {h : Mat M} (g : QD.Lib.ResolventLimit.Good h) {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M}
    (hΦ : IsBorelCalculus (hamOp h).closure Φ) {a b a'' b'' ηL e : ℝ} (hsub : Set.Icc a b ⊆ Set.Icc a'' b'')
    (hηL : 0 < ηL) {s : Set (ℝ × ℝ)} (hs : IsHeightGrid a b ηL s) (P : Finset Site)
    (hbd : ∀ x ∈ P, ∀ E ∈ Set.Icc a'' b'', ∀ y : Site, ∀ η : ℝ, 0 < η → η ≤ ηL →
      matOpNorm (latticeResolventBlock Φ ((E : ℂ) + (η : ℂ) * Complex.I) x y -
        latticeResolventBlock Φ ((E : ℂ) + (ηL : ℂ) * Complex.I) x y) ≤ e) :
    h ∈ heightSet (orb P) s ηL e := by
  refine mem_heightSet hs fun x hx y _ E hE q hq => ?_
  rw [← block_apply_eq g hΦ x.1 y.1 x.2 y.2 (ne_of_gt hq.1), ← block_apply_eq g hΦ x.1 y.1 x.2 y.2 hηL.ne',
    ← Matrix.sub_apply]
  exact (QD.Lib.EntryOpNorm.norm_entry_le _ _ _).trans (hbd x.1 (Finset.mem_product.1 hx).1 E (hsub hE) y.1 q hq.1 hq.2)

/-- **The entry bound** from Proposition 15.1. -/
lemma entryCond_of_blocks {h : Mat M} {P Λ : Finset Site} {bn B : ℝ} (hPΛ : ∀ x ∈ P, x ∈ Λ)
    (hblk : ∀ x y : Site, (x ∈ Λ ∨ y ∈ Λ) → matOpNorm (fun o o' : Fin M => h (x, o) (y, o')) ≤ bn) (hB : bn ≤ B) :
    EntryCond P B h := fun a b =>
  ((QD.Lib.EntryOpNorm.norm_entry_le (fun o o' : Fin M => h (a.1.1, o) (b.1.1, o')) a.2 b.2).trans
    (hblk a.1.1 b.1.1 (Or.inl (hPΛ _ a.1.2)))).trans hB

/-- `b e^{-x/b}` increases in `b ≥ 0`. -/
lemma mul_exp_le {b B x : ℝ} (hb : 0 ≤ b) (hbB : b ≤ B) (hx : 0 ≤ x) :
    b * Real.exp (-(x / b)) ≤ B * Real.exp (-(x / B)) := by
  rcases hb.eq_or_lt with rfl | hb'
  · simp only [zero_mul]
    exact mul_nonneg (hb.trans hbB) (Real.exp_pos _).le
  · have h1 : x / B ≤ x / b := div_le_div_of_nonneg_left hx hb' hbB
    exact mul_le_mul hbB (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le (hb.trans hbB)

/-- The cut bound `b_n ≤ B_c`. -/
lemma cutBound_le {CD : ℝ} {n M : ℕ} (hM : 1 ≤ M) (hn : 1 ≤ n) :
    cutBound CD n M ≤ (|CD| + 1) * (1 + √(Real.log n)) := by
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have h1 : √(Real.log n / M) ≤ √(Real.log n) :=
    Real.sqrt_le_sqrt (div_le_self hlog (by exact_mod_cast hM))
  have h2 := Real.sqrt_nonneg (Real.log n / M)
  unfold cutBound
  have h3 : CD ≤ |CD| := le_abs_self CD
  have h4 := abs_nonneg CD
  nlinarith

/-- **The comparison of the resolvent entries** on `𝖢⁺` at `η = L^{-12}`, from Proposition 15.1 at
`R = n/4`. -/
lemma cut_entry_le {h : Mat M} (g : QD.Lib.ResolventLimit.Good h) {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M}
    (hΦ : IsBorelCalculus (hamOp h).closure Φ) {Λ : Finset Site} {L Ccut ccut CDa bn E : ℝ}
    (hL : 1 ≤ L) (hCcut : 0 < Ccut) (hccut : 0 < ccut) (hbn0 : 0 ≤ bn) (hbn : bn ≤ bcOf CDa L)
    {G1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (a b : Site × Fin M) (ha : a.1 ∈ Λ) (hb : b.1 ∈ Λ)
    (hcut : ‖Φ (fun s => ((s : ℂ) - ((E : ℂ) + ((L ^ (-12 : ℝ) : ℝ) : ℂ) * Complex.I))⁻¹) (basisVec b.1 b.2) -
      extendCubeVec (G1 *ᵥ restrictToCube Λ (basisVec b.1 b.2))‖ ≤
      Ccut * (nOf L : ℝ) ^ 4 * bn * (L ^ (-12 : ℝ)) ^ (-2 : ℤ) *
        Real.exp (-(ccut * ((nOf L : ℝ) / 4) * L ^ (-12 : ℝ) / bn)) * ‖(basisVec b.1 b.2 : Hil M)‖) :
    ‖ent a b h (E, L ^ (-12 : ℝ)) - cubeToMat G1 a b‖ ≤ e2Of Ccut ccut CDa L := by
  have hL0 : 0 < L := by linarith
  have hη := Real.rpow_pos_of_pos hL0 (-12 : ℝ)
  refine (norm_ent_sub_cube_le g hΦ hη.ne' a b ha hb hcut).trans ?_
  rw [basisVec, lp.norm_single (by norm_num), norm_one, mul_one]
  have hx : 0 ≤ ccut * ((nOf L : ℝ) / 4) * L ^ (-12 : ℝ) := by positivity
  have hz : 0 < (L ^ (-12 : ℝ)) ^ (-2 : ℤ) := zpow_pos hη _
  have hn4 : 0 ≤ Ccut * (nOf L : ℝ) ^ 4 := by positivity
  have h1 := mul_exp_le hbn0 hbn hx
  unfold e2Of
  calc Ccut * (nOf L : ℝ) ^ 4 * bn * (L ^ (-12 : ℝ)) ^ (-2 : ℤ) *
        Real.exp (-(ccut * ((nOf L : ℝ) / 4) * L ^ (-12 : ℝ) / bn))
      = Ccut * (nOf L : ℝ) ^ 4 * (L ^ (-12 : ℝ)) ^ (-2 : ℤ) *
        (bn * Real.exp (-(ccut * ((nOf L : ℝ) / 4) * L ^ (-12 : ℝ) / bn))) := by ring
    _ ≤ Ccut * (nOf L : ℝ) ^ 4 * (L ^ (-12 : ℝ)) ^ (-2 : ℤ) *
        (bcOf CDa L * Real.exp (-(ccut * ((nOf L : ℝ) / 4) * L ^ (-12 : ℝ) / bcOf CDa L))) :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg hn4 hz.le)
    _ = _ := by ring

/-- A basis vector is supported at its index. -/
lemma eq_of_basisVec_ne_zero {x : Site} {o : Fin M} {p : Site × Fin M} (hp : (basisVec x o : Hil M) p ≠ 0) :
    p = (x, o) := by
  by_contra hne
  apply hp
  simp only [basisVec, lp.single_apply, Pi.single_apply, hne, ↓reduceIte]

/-- **The hopping bounds** from (19.8). -/
lemma hopCond_of_transfer {h : Mat M} {x₀ : Site} {l : ℕ} {Λ : Finset Site} {H1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {c : ℝ} (hagree : AgreeOn (shellBall x₀ (l + 1)) H1 h)
    (hhop : ∀ k ≤ l, c ≤ leastSingularValue (hoppingBlock H1 x₀ k)) : HopCond x₀ l c h := fun k hk u => by
  rw [← hoppingBlock_eq hagree hk.le]
  exact le_of_leastSingularValue (hhop k hk.le) u

/-- **The conditions at a mesh energy** from the event of Lemma 19.9 and Proposition 15.1. -/
lemma meshCond_of_transfer {h : Mat M} (g : QD.Lib.ResolventLimit.Good h) {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M}
    (hΦ : IsBorelCalculus (hamOp h).closure Φ) {x₀ : Site} {l : ℕ} {Λ : Finset Site}
    {H1 G G1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (o : Fin M) {L Ccut ccut CDa Cl κ bn E : ℝ}
    (hL : 1 ≤ L) (hCcut : 0 < Ccut) (hccut : 0 < ccut) (hbn0 : 0 ≤ bn) (hbn : bn ≤ bcOf CDa L)
    (he2 : 0 ≤ e2Of Ccut ccut CDa L)
    (hcard : (Fintype.card (shellBall x₀ (l + 1) × Fin M) : ℝ) ≤ κ * L ^ (1 / 1000 : ℝ))
    (hagree : AgreeOn (shellBall x₀ (l + 1)) H1 h) (hPΛ : ∀ x ∈ shellBall x₀ (l + 1), x ∈ Λ)
    (hU : IsUnit (ballMatrix (cubeToMat H1) x₀ l (E : ℂ)))
    (hR : ∃ R : ℝ, (∀ u, vecNorm2 (shellLoad (cubeToMat H1) x₀ l *ᵥ u) ≤ R * vecNorm2 u) ∧
      matOpNorm (ballMatrix (cubeToMat H1) x₀ l (E : ℂ)) + matOpNorm (ballMatrix (cubeToMat H1) x₀ l (E : ℂ))⁻¹ + R +
        matOpNorm (matCompress (cubeToMat (matImPart G)) (shellBall x₀ (l + 1)) (shellBall x₀ (l + 1))) ≤
          L ^ (1 / 100 : ℝ))
    (hpsd : ((shellLoad (cubeToMat H1) x₀ l)ᴴ *
      matCompress (cubeToMat (matImPart G)) (shellBall x₀ (l + 1)) (shellBall x₀ (l + 1)) *
        shellLoad (cubeToMat H1) x₀ l - ((L ^ (-(1 / 100 : ℝ)) : ℝ) : ℂ) • 1).PosSemidef)
    (hcomp : matOpNorm (matCompress (cubeToMat (matImPart G1)) (shellBall x₀ (l + 1)) (shellBall x₀ (l + 1)) -
      matCompress (cubeToMat (matImPart G)) (shellBall x₀ (l + 1)) (shellBall x₀ (l + 1))) ≤ Cl * L ^ (-(1 / 4 : ℝ)))
    (hcut : ∀ b : Site × Fin M, b.1 ∈ shellBall x₀ (l + 1) →
      ‖Φ (fun s => ((s : ℂ) - ((E : ℂ) + ((L ^ (-12 : ℝ) : ℝ) : ℂ) * Complex.I))⁻¹) (basisVec b.1 b.2) -
        extendCubeVec (G1 *ᵥ restrictToCube Λ (basisVec b.1 b.2))‖ ≤
        Ccut * (nOf L : ℝ) ^ 4 * bn * (L ^ (-12 : ℝ)) ^ (-2 : ℤ) *
          Real.exp (-(ccut * ((nOf L : ℝ) / 4) * L ^ (-12 : ℝ) / bn)) * ‖(basisVec b.1 b.2 : Hil M)‖)
    (hε1 : eps0Of κ Cl Ccut ccut CDa L ≤ 1) :
    MeshCond x₀ l (L ^ (1 / 100 : ℝ)) (L ^ (-12 : ℝ))
      (L ^ (-(1 / 100 : ℝ)) - (L ^ (1 / 100 : ℝ)) ^ 2 * eps0Of κ Cl Ccut ccut CDa L) E h := by
  rw [ballMatrix_eq hagree] at hU hR
  rw [shellLoad_eq hagree] at hR hpsd
  rw [compress_cube_matImPart] at hR hpsd hcomp
  rw [compress_cube_matImPart] at hcomp
  obtain ⟨R, hR1, hR2⟩ := hR
  have hcut' : ∀ a b, ‖entMat (shellBall x₀ (l + 1)) h (E, L ^ (-12 : ℝ)) a b -
      matCompress (cubeToMat G1) (shellBall x₀ (l + 1)) (shellBall x₀ (l + 1)) a b‖ ≤ e2Of Ccut ccut CDa L :=
    fun a b => cut_entry_le g hΦ hL hCcut hccut hbn0 hbn (a.1.1, a.2) (b.1.1, b.2) (hPΛ _ a.1.2) (hPΛ _ b.1.2)
      (hcut (b.1.1, b.2) b.1.2)
  have hε : Cl * L ^ (-(1 / 4 : ℝ)) + (Fintype.card (shellBall x₀ (l + 1) × Fin M) : ℝ) * e2Of Ccut ccut CDa L ≤
      eps0Of κ Cl Ccut ccut CDa L := by
    unfold eps0Of
    have h1 : Cl * L ^ (-(1 / 4 : ℝ)) ≤ |Cl| * L ^ (-(1 / 4 : ℝ)) :=
      mul_le_mul_of_nonneg_right (le_abs_self Cl) (Real.rpow_nonneg (by linarith) _)
    have h2 := mul_le_mul_of_nonneg_right hcard he2
    linarith
  exact meshCond_of o hU hR1 (QD.Lib.ImaginaryTools.isHermitian_matImPart _) hR2 hpsd hcomp hcut' he2 hε hε1

end QD.Shellbounds
