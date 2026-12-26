module

public import QD.Proofs.Rowslattice.CubeObs
public import QD.Proofs.Rowslattice.CubeQ
public import QD.Proofs.Rowslattice.CubeAt
public import QD.Proofs.Rowslattice.CubeAdjoint
public import QD.Proofs.Rowslattice.Support

/-!
# Proposition 18.2, piece (a): every observation of the mesh at one sample

At a fixed field and sample (cube path `Hs`, lattice matrix `h`), `meshOk_of_events`
gives `MeshOk` at every datum of `meshQ` from the conclusions of the inputs at the mesh energies, in the shapes the inputs give
them once their prefixes are applied:
* `hbr`: the stability branches of x.rows-event at every time `s ∈ [s_J, 1]` (`branches_of_rowsEvent`);
* `hinit`: the first clause of Lemma 18.3 (the bound `e` of the comparison with `G_{s_J}(E)`);
* `hlead`: the conclusion of Lemma 18.7 after its `∀ D`, at the mesh matrix `Dof E` (bound `ε₀`);
* `hcutv`: the vector clause of Proposition 15.1 on the cube; `hBd`: `BoundaryOk`; `hlag`: the diagonal boundary blocks with
  the lag
  bounds `c ≤ Im B ≤ c'`;
* the numerical bounds: `hK`, `hβ` (the cut error at the heights of the mesh and at `r⁻²`), `hκn` (the coefficient), `hε` (the
  error of `meshOk_of_inputs` is at most `ε`).
-/

@[expose] public section

open scoped Matrix ComplexConjugate ComplexOrder NNReal

namespace QD.Rowslattice

variable {M : ℕ} {Λ : Finset Site}

/-- `MeshOk` is monotone in the error. -/
lemma MeshOk.mono {h : Mat M} {s η₀ ε ε' : ℝ} {q : MeshDatum} (hq : MeshOk s η₀ ε q h) (hε : ε ≤ ε') :
    MeshOk s η₀ ε' q h :=
  le_trans hq hε

/-- **Every observation of the mesh at one sample**, from the conclusions of the inputs at the mesh energies. -/
lemma meshOk_of_events {h : Mat M} (g : QD.Lib.ResolventLimit.Good h) {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M}
    (hΦ : UnboundedSpectral.IsBorelCalculus (hamOp h).closure Φ)
    {Hs : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH1 : (Hs 1).IsHermitian) {S : Matrix Λ Λ ℝ}
    {r J ν₁ ν₂ η₀ a b δ eI ε₀ β K c c' Cc cc bn R ε κn F : ℝ} {n : ℕ} {Es : Finset ℝ} {Sb W : Finset Site}
    {Lf : List (R3 → ℝ)} {Dof : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hr : 1 ≤ r) (hJ : 1 ≤ J) (hν₁ : 0 < ν₁) (hJr : J ^ ν₁ ≤ r ^ 2) (hε₀ : 0 ≤ ε₀) (hc' : 0 ≤ c') (hK0 : 0 ≤ K)
    (hβ0 : 0 ≤ β) (hR : 0 ≤ R) (hab : a ≤ b) (hη₀ : 0 < η₀) (hrη₀ : (r ^ 2)⁻¹ ≤ η₀) (hF : 0 ≤ F)
    (hEs : ∀ E ∈ Es, E ∈ Set.Icc a b)
    (hSb : ∀ x ∈ Sb, x ∈ Λ ∧ ∀ w : Site, w ∉ Λ → R ≤ (supDist x w : ℝ))
    (hLfF : ∀ f ∈ Lf, ∀ u, ‖f u‖ ≤ F) (hLfW : ∀ f ∈ Lf, ∀ w ∉ W, (((sampleScaled r f w : ℝ)) : ℂ) = 0)
    (hsb : ∀ η : ℝ, 0 < η → r ^ 2 * η ≤ J ^ ν₁ →
      (timeOf J).toNNReal ≤ (lastTime r J ν₂ η).toNNReal ∧ lastTime r J ν₂ η ≤ 1)
    (hbr : ∀ E ∈ Es, ∀ e ∈ meshList r J ν₁ E, e.2.1 ≠ 0 → ∀ s : ℝ≥0, (timeOf J).toNNReal ≤ s → s ≤ 1 →
      ∃ g : ℂ → Λ → ℂ, ∀ z ∈ e.2.2, M4.IsStabilityBranch (Hs s) S s z (g z))
    (hinit : ∀ E ∈ Es, (∃ gE : Λ → ℂ, IsPositiveBranch (Hs (timeOf J).toNNReal) S (timeOf J).toNNReal E gE) ∧
      ∀ gE : Λ → ℂ, IsPositiveBranch (Hs (timeOf J).toNNReal) S (timeOf J).toNNReal E gE →
      ∀ e ∈ meshList r J ν₁ E, 0 < e.2.1 → ∀ z ∈ e.2.2, ∀ s : ℝ≥0, (timeOf J).toNNReal ≤ s →
        (s : ℝ) ≤ M7.finalTime n e.2.1 → ∀ g : Λ → ℂ, M4.IsStabilityBranch (Hs s) S s z g → ∀ x y : Λ,
          matOpNorm (block (shiftedResolvent (Hs s) S s z g -
            shiftedResolvent (Hs (timeOf J).toNNReal) S (timeOf J).toNNReal (E : ℂ) gE) x y) ≤ eI)
    (hlead : ∀ E ∈ Es, ∀ gE : Λ → ℂ, IsPositiveBranch (Hs (timeOf J).toNNReal) S (timeOf J).toNNReal E gE →
      let GE := shiftedResolvent (Hs (timeOf J).toNNReal) S (timeOf J).toNNReal (E : ℂ) gE
      ∀ e ∈ meshList r J ν₁ E, 0 < e.2.1 → J ^ (-ν₁) ≤ r ^ 2 * e.2.1 → r ^ 2 * e.2.1 ≤ J ^ ν₁ →
      ∀ z₁ ∈ e.2.2, ∀ z₂ ∈ e.2.2, r ^ 2 * (|z₁.re - E| + |z₂.re - E|) ≤ 2 * J ^ ν₁ →
      ∀ up₁ up₂ : Bool,
      let sb : ℝ≥0 := (lastTime r J ν₂ e.2.1).toNNReal
      ∀ gb g1 : ℂ → Λ → ℂ, (∀ z ∈ e.2.2, M4.IsStabilityBranch (Hs sb) S sb z (gb z)) →
        (∀ z ∈ e.2.2, M4.IsStabilityBranch (Hs 1) S 1 z (g1 z)) →
      let Gb₁ := M13.signedRes up₁ (shiftedResolvent (Hs sb) S sb z₁ (gb z₁))
      let Gb₂ := M13.signedRes up₂ (shiftedResolvent (Hs sb) S sb z₂ (gb z₂))
      let G1₁ := M13.signedRes up₁ (shiftedResolvent (Hs 1) S 1 z₁ (g1 z₁))
      let G1₂ := M13.signedRes up₂ (shiftedResolvent (Hs 1) S 1 z₂ (g1 z₂))
      ∀ f ∈ Lf, ∀ x₀ y : Λ, ∀ ψ₂ ψ₁ : Λ × Fin M → ℂ, (∀ a : Λ × Fin M, a.1 ≠ x₀ → ψ₂ a = 0) →
        (∀ a : Λ × Fin M, a.1 ≠ y → ψ₁ a = 0) → rowForm J GE ψ₁ = 1 → rowForm J GE ψ₂ = 1 →
      let fr : Λ → ℂ := fun x => ((sampleScaled r f x.1 : ℝ) : ℂ)
      let lhs : ℂ := ((r ^ 2)⁻¹ : ℂ) * M13.rowPair (rowVector G1₂ G1₁ ψ₂ ψ₁) fr
      (up₁ ≠ up₂ →
        let Dif := if up₁ then Gb₁ - Gb₂ else Gb₂ - Gb₁
        ‖lhs - (star ψ₂ ⬝ᵥ (((2 * Complex.I)⁻¹ • Dif) *ᵥ ψ₁)) *
            rowSolutionPair (Dof E) r (M13.signedParam up₁ z₁) (M13.signedParam up₂ z₂) f (r⁻¹ • Site.toE x₀.1)‖ ≤
          ε₀) ∧
      (up₁ = up₂ → ‖lhs‖ ≤ ε₀))
    (hcutv : ∀ (E η R : ℝ), 0 < η → η ≤ 1 → 0 ≤ R →
      ∀ ψ : Hil M, (∀ p : Site × Fin M, ψ p ≠ 0 → p.1 ∈ Λ ∧ ∀ y : Site, y ∉ Λ → R ≤ (supDist p.1 y : ℝ)) →
        ‖Φ (fun s => ((s : ℂ) - ((E : ℂ) + (η : ℂ) * Complex.I))⁻¹) ψ -
            extendCubeVec ((Hs 1 - ((E : ℂ) + (η : ℂ) * Complex.I) • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹ *ᵥ
              restrictToCube Λ ψ)‖ ≤ Cc * (n : ℝ) ^ 4 * bn * η ^ (-2 : ℤ) * Real.exp (-(cc * R * η / bn)) * ‖ψ‖ ∧
        ‖ContinuousLinearMap.adjoint (Φ (fun s => ((s : ℂ) - ((E : ℂ) + (η : ℂ) * Complex.I))⁻¹)) ψ -
            extendCubeVec (((Hs 1 - ((E : ℂ) + (η : ℂ) * Complex.I) • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹)ᴴ *ᵥ
              restrictToCube Λ ψ)‖ ≤ Cc * (n : ℝ) ^ 4 * bn * η ^ (-2 : ℤ) * Real.exp (-(cc * R * η / bn)) * ‖ψ‖)
    (hβ : Cc * (n : ℝ) ^ 4 * bn * ((r ^ 2)⁻¹) ^ (-2 : ℤ) * Real.exp (-(cc * R * (r ^ 2)⁻¹ / bn)) ≤ β)
    (hK : ∀ η : ℝ, J ^ (-ν₁) ≤ r ^ 2 * η → η ≤ 1 →
      Cc * (n : ℝ) ^ 4 * bn * η ^ (-2 : ℤ) * Real.exp (-(cc * R * η / bn)) ≤ K)
    (hBd : BoundaryOk a b η₀ δ Sb h)
    (hlag : ∀ E ∈ Es, ∀ x ∈ Sb, ∃ Bxx : Matrix (Fin M) (Fin M) ℂ, IsBoundaryBlock Φ E x x Bxx ∧
      (matImPart Bxx - ((c : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosSemidef ∧
      (((c' : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) - matImPart Bxx).PosSemidef)
    (hec : eI + β + 2 * δ ≤ c)
    (hκn : ∀ E ∈ Es, ∀ η : ℝ, J ^ (-ν₁) ≤ r ^ 2 * η → r ^ 2 * η ≤ J ^ ν₁ → ∀ w₁ w₂ : ℂ, w₁.im = η → w₂.im = η →
      ∀ up₁ up₂ : Bool, ∀ f ∈ Lf, ∀ u : R3,
        ‖rowSolutionPair (Dof E) r (M13.signedParam up₁ w₁) (M13.signedParam up₂ w₂) f u‖ ≤ κn)
    (hε : ∀ η : ℝ, J ^ (-ν₁) ≤ r ^ 2 * η → r ^ 2 * η ≤ J ^ ν₁ → ∀ κ : ℂ, ‖κ‖ ≤ κn →
      ε₀ * ((c' + (eI + β + 2 * δ)) + J ^ (-(1 / 10 ^ 10 : ℝ))) + |(r ^ 2)⁻¹| * (F * K * (η⁻¹ + η⁻¹ + K)) +
        ‖κ‖ * (2 * eI + β + δ) ≤ ε) :
    ∀ q ∈ meshQ r J ν₁ Es Sb W Lf Dof, MeshOk ((r ^ 2)⁻¹) η₀ ε q h := by
  intro q hq
  obtain ⟨E, hE, e, he, hη, z₁, hz₁, z₂, hz₂, hre, up₁, up₂, f, hf, x, hx, y, hy, rfl⟩ := exists_of_mem_meshQ hq
  obtain ⟨hlo, hhi, him⟩ := meshList_pos hr hJ hν₁ he hη
  have hr0 : 0 < r := by linarith
  have hr2 : 0 < r ^ 2 := by positivity
  have hJ0 : 0 < J := by linarith
  have hη1 : e.2.1 ≤ 1 := by
    have : r ^ 2 * e.2.1 ≤ r ^ 2 * 1 := by linarith
    exact le_of_mul_le_mul_left this hr2
  have hr1 : (r ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hr)
  have hsJ1 : (timeOf J).toNNReal ≤ 1 := by
    rw [Real.toNNReal_le_one]
    simp only [timeOf]
    linarith [Real.rpow_nonneg hJ0.le (-2 : ℝ)]
  obtain ⟨hsJb, hsb1⟩ := hsb e.2.1 hη hhi
  have hsb1' : (lastTime r J ν₂ e.2.1).toNNReal ≤ 1 := Real.toNNReal_le_one.2 hsb1
  have hfin : ∀ η : ℝ, η ≠ 0 → M7.finalTime n η = 1 := fun η hη => by simp [M7.finalTime, hη]
  obtain ⟨xΛ, hxR⟩ := hSb x hx
  obtain ⟨yΛ, hyR⟩ := hSb y hy
  obtain ⟨gE, hgE⟩ := (hinit E hE).1
  obtain ⟨gb, hgb⟩ := hbr E hE e he hη.ne' _ hsJb hsb1'
  obtain ⟨g1, hg1⟩ := hbr E hE e he hη.ne' 1 hsJ1 le_rfl
  -- the entry `(E, r⁻², [E + ir⁻²])`
  set zE : ℂ := (E : ℂ) + (((r ^ 2)⁻¹ : ℝ) : ℂ) * Complex.I with hzE
  have heE : (E, (r ^ 2)⁻¹, [zE]) ∈ meshList r J ν₁ E := mem_meshList.2 (Or.inr (Or.inl rfl))
  have hrinv : (r ^ 2)⁻¹ ≠ 0 := (inv_pos.2 hr2).ne'
  obtain ⟨gZ, hgZ⟩ := hbr E hE _ heE hrinv 1 hsJ1 le_rfl
  have hIE := (hinit E hE).2 gE hgE _ heE (inv_pos.2 hr2) zE (List.mem_singleton_self _) 1 hsJ1
    (by rw [hfin _ hrinv]; simp) (gZ zE) (hgZ zE (List.mem_singleton_self _))
  have hIa := (hinit E hE).2 gE hgE e he hη z₁ hz₁ _ hsJb
    (by rw [hfin _ hη.ne']; exact_mod_cast hsb1') (gb z₁) (hgb z₁ hz₁)
  have hIb := (hinit E hE).2 gE hgE e he hη z₂ hz₂ _ hsJb
    (by rw [hfin _ hη.ne']; exact_mod_cast hsb1') (gb z₂) (hgb z₂ hz₂)
  have hL := hlead E hE gE hgE e he hη hlo hhi z₁ hz₁ z₂ hz₂ hre up₁ up₂ gb g1 hgb hg1 f hf ⟨x, xΛ⟩ ⟨y, yΛ⟩
  obtain ⟨Bxx, hBxx, hlx⟩ := hlag E hE x hx
  obtain ⟨Byy, hByy, hly⟩ := hlag E hE y hy
  have hzi₁ := him z₁ hz₁
  have hzi₂ := him z₂ hz₂
  have hzn₁ : z₁.im ≠ 0 := by rw [hzi₁]; exact hη.ne'
  have hzn₂ : z₂.im ≠ 0 := by rw [hzi₂]; exact hη.ne'
  have hobs := meshOk_of_inputs g hΦ hH1 (S := S) (sb := (lastTime r J ν₂ e.2.1).toNNReal) hzi₁ hzi₂ hη hη1 up₁ up₂
    gb g1 (gZ zE) (Dof E) xΛ yΛ f (fun w => norm_sampleScaled_le (hLfF f hf) w) hF (hLfW f hf)
    (E := E) (η₀ := η₀) (J := J) (ε₀ := ε₀) (e := eI) (β := β) (δ := δ) (K := K) (c := c) (c' := c')
    (Cc := Cc) (cc := cc) (bn := bn) (R := R) (a := a) (b := b) (n := n) (Sb := Sb)
    hJ0 hε₀ hc' hr0 hK0 (fun ψ₂ ψ₁ h1 h2 h3 h4 => hL ψ₂ ψ₁ h1 h2 h3 h4) hIa hIb hIE hcutv hR hxR hyR hr1 hβ0 hβ
    (hK e.2.1 hlo hη1) hab hη₀ hBd hx hy (hEs E hE) hrη₀ hBxx hByy hlx hly hec
    (adjoint_res hΦ hzn₁) (adjoint_res hΦ hzn₂)
  refine hobs.mono (hε e.2.1 hlo hhi _ ?_)
  exact hκn E hE e.2.1 hlo hhi z₁ z₂ hzi₁ hzi₂ up₁ up₂ f hf _

end QD.Rowslattice
