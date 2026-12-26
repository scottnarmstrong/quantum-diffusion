module

public import QD.Statements.M14.M14SplitClaim
public import QD.Defs.Observables.Position
public import QD.Lib.L1Shells
public import QD.Proofs.Shells.Forms
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Proposition 19.3 (a): the shell identity

Source: (Step 1).
-/

public section

open MeasureTheory Complex UnboundedSpectral
open scoped Matrix InnerProductSpace ComplexConjugate

namespace QD.Shells

open QD.Lib.WindowCalc

open QD.Lib.ExtendCube QD.Lib.ExtendCubeMem QD.Lib.L1Shells QD.Lib.LatticeSelfAdjoint

variable {M : ℕ} {H : Mat M} {x₀ : Site} {l : ℕ} {E δ : ℝ}

lemma entry_eq_zero_of_notMem_near (hH : IsShellSetting H) (a b : Site × Fin M) (h : b.1 ∉ near a.1) : H a b = 0 := by
  refine hH.2.1 a b ?_
  obtain ⟨i, hi⟩ := not_forall.1 fun k => h (mem_near.2 k)
  have h1 : 2 ≤ |(a.1 - b.1) i| := by
    rw [Pi.sub_apply, le_abs]
    omega
  have h2 : |(a.1 - b.1) i| ≤ Site.norm1 (a.1 - b.1) :=
    Finset.single_le_sum (f := fun j => |(a.1 - b.1) j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  omega

lemma hamOp_eq_tsum (hH : IsShellSetting H) (v : (hamOp H).domain) (a : Site × Fin M) :
    hamOp H v a = ∑' b, H a b * (v : Hil M) b := by
  have hv : (Function.support ((v : Hil M) : Site × Fin M → ℂ)).Finite := v.2
  have h0 : ∀ b, b ∉ hv.toFinset → (v : Hil M) b = 0 := fun b hb => by
    by_contra k
    exact hb (hv.mem_toFinset.2 k)
  rw [hamOp_apply (entry_eq_zero_of_notMem_near hH) v _ h0, tsum_eq_sum (s := hv.toFinset)]
  intro b hb
  rw [h0 b hb, mul_zero]

lemma ext_ballToPlus (u : shellBall x₀ l × Fin M → ℂ) :
    extendCubeVec (ballToPlus x₀ l *ᵥ u) = extendCubeVec u := by
  have hsub : ∀ q : shellBall x₀ l × Fin M, q.1.1 ∈ shellBall x₀ (l + 1) := fun q =>
    mem_shellBall.2 ((mem_shellBall.1 q.1.2).trans (by omega))
  simp only [extendCubeVec, Matrix.mulVec, dotProduct, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_eq_single (⟨q.1.1, hsub q⟩, q.2)]
  · rw [ballToPlus, ite_eq_left ⟨rfl, rfl⟩, one_mul]
  · intro p _ hp
    rw [ballToPlus, ite_eq_right, zero_mul, zero_smul]
    exact fun e => hp (Prod.ext (Subtype.ext e.1) e.2)
  · exact fun k => absurd (Finset.mem_univ _) k

/-- `(H - E)u` for `u` on `𝖢`, extended by zero. -/
@[expose] noncomputable def diffVec (H : Mat M) (x₀ : Site) (l : ℕ) (E : ℝ) (u : shellBall x₀ l × Fin M → ℂ) : Hil M :=
  hamOp H ⟨extendCubeVec u, extendCubeVec_mem u⟩ - (E : ℂ) • extendCubeVec u

lemma diffVec_eq (h14 : QD.M14SplitClaim.Stmt) (hH : IsShellSetting H) (u : shellBall x₀ l × Fin M → ℂ) :
    diffVec H x₀ l E u = extendCubeVec (ballMatrix H x₀ l (E : ℂ) *ᵥ u) +
      extendCubeVec (shellLoad H x₀ l *ᵥ (ballToBoundary x₀ l *ᵥ u)) := by
  rw [← ext_ballToPlus (ballMatrix H x₀ l (E : ℂ) *ᵥ u), ← ext_add]
  refine lp.ext (funext fun a => ?_)
  rw [← h14 M H hH x₀ l E u a, diffVec, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    hamOp_eq_tsum hH]

lemma shellCoeff_low {ψ : Hil M} {k : ℕ} (hk : k ≤ l) :
    shellCoeff H x₀ l E δ ψ k = -((δ : ℂ) ^ k) • (shellLoad H x₀ l *ᵥ (ballToBoundary x₀ l *ᵥ
      ((ballMatrix H x₀ l (E : ℂ))⁻¹ ^ (k + 1) *ᵥ restrictToCube (shellBall x₀ l) ψ))) := by
  rw [shellCoeff, ite_eq_left hk, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

lemma shellCoeff_top {ψ : Hil M} :
    shellCoeff H x₀ l E δ ψ (l + 1) = ((δ : ℂ) ^ (l + 1)) • (ballToPlus x₀ l *ᵥ
      ((ballMatrix H x₀ l (E : ℂ))⁻¹ ^ (l + 1) *ᵥ restrictToCube (shellBall x₀ l) ψ)) := by
  rw [shellCoeff, ite_eq_right (by omega), ite_eq_left rfl, Matrix.mulVec_mulVec]

/-- The three relations between `ψ`, the inverse powers `a_k = A^{-(k+1)}ψ` and the shell coefficients. -/
lemma chain (h14 : QD.M14SplitClaim.Stmt) (hH : IsShellSetting H) (hA : IsUnit (ballMatrix H x₀ l (E : ℂ)))
    (hδ : 0 < δ) {ψ : Hil M} (hψ : IsLocalPreparation M l x₀ ψ) :
    ∃ a : ℕ → (shellBall x₀ l × Fin M → ℂ),
      ψ = extendCubeVec (shellCoeff H x₀ l E δ ψ 0) + diffVec H x₀ l E (a 0) ∧
      (∀ j < l, extendCubeVec (a j) = diffVec H x₀ l E (a (j + 1)) +
        ((δ : ℂ) ^ (j + 1))⁻¹ • extendCubeVec (shellCoeff H x₀ l E δ ψ (j + 1))) ∧
      extendCubeVec (shellCoeff H x₀ l E δ ψ (l + 1)) = ((δ : ℂ) ^ (l + 1)) • extendCubeVec (a l) := by
  set A := ballMatrix H x₀ l (E : ℂ) with hAdef
  set ψC := restrictToCube (shellBall x₀ l) ψ with hψC
  have hψe : extendCubeVec ψC = ψ := ext_restrict fun a ha => mem_shellBall.2 (hψ.2 a ha)
  have hinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det _).1 hA)
  have hrec : ∀ j, A *ᵥ (A⁻¹ ^ (j + 1) *ᵥ ψC) = A⁻¹ ^ j *ᵥ ψC := fun j => by
    rw [Matrix.mulVec_mulVec, pow_succ', ← Matrix.mul_assoc, hinv, Matrix.one_mul]
  have hδ0 : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hδ.ne'
  refine ⟨fun k => A⁻¹ ^ (k + 1) *ᵥ ψC, ?_, fun j hj => ?_, ?_⟩
  · rw [diffVec_eq h14 hH, ← hAdef, hrec, pow_zero, Matrix.one_mulVec, hψe, shellCoeff_low (Nat.zero_le l),
      pow_zero, ext_smul, neg_one_smul, ← hAdef, ← hψC]
    abel
  · rw [diffVec_eq h14 hH, ← hAdef, hrec (j + 1), shellCoeff_low (show j + 1 ≤ l by omega), ← hAdef, ← hψC, ext_smul,
      smul_smul, mul_neg, inv_mul_cancel₀ (pow_ne_zero _ hδ0), neg_one_smul]
    abel
  · rw [shellCoeff_top, ← hAdef, ← hψC, ext_smul, ext_ballToPlus]

lemma restrict_diffVec (hH : IsShellSetting H) {S : Finset Site} (hS : shellBall x₀ l ⊆ S)
    (u : shellBall x₀ l × Fin M → ℂ) :
    restrictToCube S (diffVec H x₀ l E u) =
      (matCompress H S S - (E : ℂ) • 1) *ᵥ restrictToCube S (extendCubeVec u) := by
  have he : extendCubeVec (restrictToCube S (extendCubeVec u)) = extendCubeVec u := by
    refine ext_restrict fun a ha => hS ?_
    by_contra k
    rw [extendCubeVec_apply, dite_eq_right k] at ha
    exact ha rfl
  funext p
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  change (diffVec H x₀ l E u) (p.1.1, p.2) =
    (matCompress H S S *ᵥ restrictToCube S (extendCubeVec u)) p - (E : ℂ) * extendCubeVec u (p.1.1, p.2)
  rw [diffVec, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hamOp_eq_tsum hH]
  congr 1
  change ∑' b, H (p.1.1, p.2) b * extendCubeVec u b = _
  rw [← he, tsum_mul_extendCubeVec, he]
  rfl

/-- **The identity `ψ = ∑_k ((H - E)/δ)^k w_k`** (proof of Proposition 19.3), computed on the larger
ball. -/
lemma shell_expansion (h14 : QD.M14SplitClaim.Stmt) (hH : IsShellSetting H)
    (hA : IsUnit (ballMatrix H x₀ l (E : ℂ))) (hδ : 0 < δ) {ψ : Hil M} (hψ : IsLocalPreparation M l x₀ ψ) :
    let S := shellBall x₀ (2 * l + 2)
    ψ = extendCubeVec (∑ k ∈ Finset.range (l + 2),
        ((δ⁻¹ : ℂ) • (matCompress H S S - (E : ℂ) • 1)) ^ k *ᵥ
          restrictToCube S (extendCubeVec (shellCoeff H x₀ l E δ ψ k))) := by
  intro S
  set T := (δ⁻¹ : ℂ) • (matCompress H S S - (E : ℂ) • 1) with hT
  set W := fun k => restrictToCube S (extendCubeVec (shellCoeff H x₀ l E δ ψ k)) with hW
  have hsub : shellBall x₀ l ⊆ S := fun x hx => mem_shellBall.2 ((mem_shellBall.1 hx).trans (by omega))
  obtain ⟨a, h0, hstep, htop⟩ := chain h14 hH hA hδ hψ
  have hδ0 : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hδ.ne'
  have hTv : ∀ (j : ℕ) (u : shellBall x₀ l × Fin M → ℂ),
      T *ᵥ ((δ : ℂ) ^ (j + 1) • restrictToCube S (extendCubeVec u)) =
        (δ : ℂ) ^ j • restrictToCube S (diffVec H x₀ l E u) := by
    intro j u
    rw [restrict_diffVec hH hsub, hT, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, pow_succ', ← mul_assoc,
      inv_mul_cancel₀ hδ0, one_mul]
  have key : ∀ j ≤ l, restrictToCube S ψ = ∑ k ∈ Finset.range (j + 1), T ^ k *ᵥ W k +
      T ^ (j + 1) *ᵥ ((δ : ℂ) ^ (j + 1) • restrictToCube S (extendCubeVec (a j))) := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [Finset.sum_range_one, pow_zero, Matrix.one_mulVec, zero_add, pow_one T, ← zero_add 1, hTv 0, pow_zero,
        one_smul, hW]
      conv_lhs => rw [h0]
      rfl
    | succ j ih =>
      intro hj
      have hr : restrictToCube S (extendCubeVec (a j)) = restrictToCube S (diffVec H x₀ l E (a (j + 1))) +
          ((δ : ℂ) ^ (j + 1))⁻¹ • W (j + 1) := by
        rw [hstep j (by omega)]
        rfl
      have h1 : (δ : ℂ) ^ (j + 1) • restrictToCube S (extendCubeVec (a j)) =
          T *ᵥ ((δ : ℂ) ^ (j + 1 + 1) • restrictToCube S (extendCubeVec (a (j + 1)))) + W (j + 1) := by
        rw [hr, hTv (j + 1), smul_add, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hδ0), one_smul]
      rw [ih (by omega), h1, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← pow_succ, Finset.sum_range_succ _ (j + 1)]
      abel
  have hlast : (δ : ℂ) ^ (l + 1) • restrictToCube S (extendCubeVec (a l)) = W (l + 1) := by
    rw [hW]
    change _ = restrictToCube S (extendCubeVec (shellCoeff H x₀ l E δ ψ (l + 1)))
    rw [htop]
    rfl
  have h := key l le_rfl
  rw [hlast, ← Finset.sum_range_succ (fun k => T ^ k *ᵥ W k) (l + 1)] at h
  change ψ = extendCubeVec (∑ k ∈ Finset.range (l + 2), T ^ k *ᵥ W k)
  rw [← h]
  exact (ext_restrict fun b hb => hsub (mem_shellBall.2 (hψ.2 b hb))).symm

variable {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} {j₁ j₂ : ℝ}

lemma calc_diffVec (hAlg : UnboundedSpectral.BorelCalculusAlgebra.Stmt) (hΦ : IsBorelCalculus (hamOp H).closure Φ)
    {F : ℝ → ℂ} (hF : Window j₁ j₂ F) (u : shellBall x₀ l × Fin M → ℂ) :
    Φ F (diffVec H x₀ l E u) = Φ (fun s => F s * ((s : ℂ) - E)) (extendCubeVec u) := by
  have hFs : BddBorel fun s => F s * (s : ℂ) := (hF.mul_continuous Complex.continuous_ofReal).1
  have hmem : extendCubeVec u ∈ (hamOp H).closure.domain := (hamOp H).le_closure.1 (extendCubeVec_mem u)
  have hcl : (hamOp H).closure ⟨extendCubeVec u, hmem⟩ = hamOp H ⟨extendCubeVec u, extendCubeVec_mem u⟩ :=
    ((hamOp H).le_closure.2 rfl).symm
  have h1 := calc_apply hAlg hΦ hF.1 hFs (fun _ => rfl) ⟨extendCubeVec u, hmem⟩
  rw [hcl] at h1
  have hc : BddBorel fun s => (-(E : ℂ)) * F s := BddBorel.mul ⟨measurable_const, _, fun _ => le_rfl⟩ hF.1
  have hfun : (fun s => F s * ((s : ℂ) - E)) = fun s => F s * (s : ℂ) + (-(E : ℂ)) * F s := by
    funext s
    ring
  rw [diffVec, map_sub, map_smul, h1, hfun, calc_add hAlg hΦ hFs hc, calc_smul hAlg hΦ hF.1, neg_smul,
    ← sub_eq_add_neg]

/-- `F(H)ψ = ∑_k (F(s) θ^k)(H) w_k` with `θ = (s - E)/δ` (proof of Proposition 19.3). -/
lemma calc_expansion (h14 : QD.M14SplitClaim.Stmt) (hAlg : UnboundedSpectral.BorelCalculusAlgebra.Stmt)
    (hH : IsShellSetting H) (hΦ : IsBorelCalculus (hamOp H).closure Φ)
    (hA : IsUnit (ballMatrix H x₀ l (E : ℂ))) (hδ : 0 < δ) {ψ : Hil M} (hψ : IsLocalPreparation M l x₀ ψ)
    {F : ℝ → ℂ} (hF : Window j₁ j₂ F) :
    Φ F ψ = ∑ k ∈ Finset.range (l + 2),
      Φ (fun s => F s * (((s - E) / δ : ℝ) : ℂ) ^ k) (extendCubeVec (shellCoeff H x₀ l E δ ψ k)) := by
  obtain ⟨a, h0, hstep, htop⟩ := chain h14 hH hA hδ hψ
  have hδ0 : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hδ.ne'
  set G : ℕ → ℝ → ℂ := fun k s => F s * ((s : ℂ) - E) ^ k with hG
  have hGw : ∀ k, Window j₁ j₂ (G k) := fun k =>
    hF.mul_continuous ((Complex.continuous_ofReal.sub continuous_const).pow k)
  set t : ℕ → Hil M := fun k =>
    Φ (fun s => F s * (((s - E) / δ : ℝ) : ℂ) ^ k) (extendCubeVec (shellCoeff H x₀ l E δ ψ k)) with ht
  have hτ : ∀ (k : ℕ) (u : Hil M),
      Φ (fun s => F s * (((s - E) / δ : ℝ) : ℂ) ^ k) u = ((δ : ℂ) ^ k)⁻¹ • Φ (G k) u := by
    intro k u
    rw [← calc_smul hAlg hΦ (hGw k).1]
    refine congrArg (fun f => Φ f u) (funext fun s => ?_)
    rw [hG]
    push_cast
    rw [div_pow]
    ring
  have key : ∀ j ≤ l, Φ F ψ = ∑ k ∈ Finset.range (j + 1), t k + Φ (G (j + 1)) (extendCubeVec (a j)) := by
    intro j
    induction j with
    | zero =>
      intro _
      have e0 : (fun s => F s * (((s - E) / δ : ℝ) : ℂ) ^ 0) = F := by
        funext s
        rw [pow_zero, mul_one]
      have e1 : (fun s => F s * ((s : ℂ) - E)) = G (0 + 1) := by
        funext s
        rw [hG]
        change _ = F s * ((s : ℂ) - E) ^ 1
        rw [pow_one]
      conv_lhs => rw [h0]
      rw [map_add, calc_diffVec hAlg hΦ hF, e1, Finset.sum_range_one, ht]
      change _ = Φ (fun s => F s * (((s - E) / δ : ℝ) : ℂ) ^ 0) _ + _
      rw [e0]
    | succ j ih =>
      intro hj
      have e1 : (fun s => G (j + 1) s * ((s : ℂ) - E)) = G (j + 1 + 1) := by
        funext s
        simp only [hG]
        rw [pow_succ _ (j + 1), mul_assoc]
      rw [ih (by omega), Finset.sum_range_succ _ (j + 1), hstep j (by omega), map_add, map_smul,
        calc_diffVec hAlg hΦ (hGw (j + 1)), e1, ← hτ]
      change _ = _ + t (j + 1) + _
      rw [ht]
      abel
  rw [key l le_rfl, Finset.sum_range_succ t (l + 1), ht]
  congr 1
  change _ = Φ (fun s => F s * (((s - E) / δ : ℝ) : ℂ) ^ (l + 1)) _
  rw [htop, map_smul, hτ, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hδ0), one_smul]

/-- The quadratic form of `Y` at the shell polynomial. -/
lemma form_shellPoly {ψ : Hil M} (θ : ℝ)
    (Z : Matrix (shellBall x₀ (l + 1) × Fin M) (shellBall x₀ (l + 1) × Fin M) ℂ) :
    star (shellPoly H x₀ l E δ ψ θ) ⬝ᵥ (Z *ᵥ shellPoly H x₀ l E δ ψ θ) =
      ∑ k ∈ Finset.range (l + 2), ∑ k' ∈ Finset.range (l + 2), (θ : ℂ) ^ k * (θ : ℂ) ^ k' *
        (star (shellCoeff H x₀ l E δ ψ k) ⬝ᵥ (Z *ᵥ shellCoeff H x₀ l E δ ψ k')) := by
  rw [shellPoly, star_sum, sum_dotProduct]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mulVec_sum, dotProduct_sum]
  refine Finset.sum_congr rfl fun k' _ => ?_
  rw [star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, star_pow,
    Complex.star_def, Complex.conj_ofReal, mul_assoc]

/-- **Proposition 19.3 (a)**, the measure identity. -/
lemma shell_identity (h14 : QD.M14SplitClaim.Stmt) (hAlg : UnboundedSpectral.BorelCalculusAlgebra.Stmt)
    (hH : IsShellSetting H) (hΦ : IsBorelCalculus (hamOp H).closure Φ) {K : ℝ}
    {Y : ℝ → Matrix (shellBall x₀ (l + 1) × Fin M) (shellBall x₀ (l + 1) × Fin M) ℂ}
    (hY : ShellBoundsWith H Φ x₀ l K (Set.Icc j₁ j₂) Y)
    (hA : IsUnit (ballMatrix H x₀ l (E : ℂ))) (hδ : 0 < δ) {ψ : Hil M} (hψ : IsLocalPreparation M l x₀ ψ)
    {f g : ℝ → ℂ} (hf : BddBorel f) (hg : BddBorel g) (hsupp : ∀ θ, f θ ≠ 0 → E + δ * θ ∈ Set.Icc j₁ j₂) :
    let fH : Hil M →L[ℂ] Hil M := Φ fun s => f ((s - E) / δ)
    let h : ℝ → ℂ := fun θ => ((‖f θ‖ ^ 2 : ℝ) : ℂ) * g (E + δ * θ) *
      (star (shellPoly H x₀ l E δ ψ θ) ⬝ᵥ (Y (E + δ * θ) *ᵥ shellPoly H x₀ l E δ ψ θ))
    Integrable h ∧ ⟪fH ψ, Φ g (fH ψ)⟫_ℂ = ((δ / Real.pi : ℝ) : ℂ) * ∫ θ, h θ := by
  intro fH h
  set F : ℝ → ℂ := fun s => f ((s - E) / δ) with hFdef
  have hcancel : ∀ s : ℝ, E + δ * ((s - E) / δ) = s := fun s => by
    rw [mul_div_cancel₀ _ hδ.ne', add_sub_cancel]
  have hF : Window j₁ j₂ F := by
    obtain ⟨C, hC⟩ := hf.2
    refine ⟨⟨hf.1.comp ((measurable_id.sub_const E).div_const δ), C, fun s => hC _⟩, fun s hs => ?_⟩
    by_contra k
    exact hs (hcancel s ▸ hsupp _ k)
  set T : ℕ → ℝ → ℂ := fun k s => F s * (((s - E) / δ : ℝ) : ℂ) ^ k with hT
  have hTw : ∀ k, Window j₁ j₂ (T k) := fun k => hF.mul_continuous
    ((Complex.continuous_ofReal.comp ((continuous_id.sub continuous_const).div_const δ)).pow k)
  set w : ℕ → (shellBall x₀ (l + 1) × Fin M → ℂ) := fun k => shellCoeff H x₀ l E δ ψ k with hw
  set G : ℕ → ℕ → ℝ → ℂ := fun k k' s => starRingEnd ℂ (T k s) * (g s * T k' s) with hG
  have hGw : ∀ k k', Window j₁ j₂ (G k k') := fun k k' =>
    ⟨(hTw k).1.conj.mul (hg.mul (hTw k').1), fun s hs => by simp only [hG, (hTw k').2 s hs, mul_zero]⟩
  have hterm : ∀ k k', ⟪Φ (T k) (extendCubeVec (w k)), Φ g (Φ (T k') (extendCubeVec (w k')))⟫_ℂ =
      (Real.pi : ℂ)⁻¹ * ∫ s in Set.Icc j₁ j₂, G k k' s * (star (w k) ⬝ᵥ (Y s *ᵥ w k')) := by
    intro k k'
    rw [calc_adjoint hAlg hΦ (hTw k).1, ← calc_mul hAlg hΦ hg (hTw k').1,
      ← calc_mul hAlg hΦ (hTw k).1.conj (hg.mul (hTw k').1), inner_window hΦ hY (hGw k k')]
  have hint : ∀ k k', IntegrableOn (fun s => G k k' s * (star (w k) ⬝ᵥ (Y s *ᵥ w k'))) (Set.Icc j₁ j₂) :=
    fun k k' => (form_expand hY (hGw k k').1 (w k) (w k')).2.1
  set R : ℝ → ℂ := fun s => ((‖F s‖ ^ 2 : ℝ) : ℂ) * g s *
    (star (shellPoly H x₀ l E δ ψ ((s - E) / δ)) ⬝ᵥ (Y s *ᵥ shellPoly H x₀ l E δ ψ ((s - E) / δ))) with hR
  have hRsum : R = fun s => ∑ k ∈ Finset.range (l + 2), ∑ k' ∈ Finset.range (l + 2),
      G k k' s * (star (w k) ⬝ᵥ (Y s *ᵥ w k')) := by
    funext s
    rw [hR]
    simp only [form_shellPoly, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
    simp only [hG, hT, hw, map_mul, map_pow, Complex.conj_ofReal, Complex.ofReal_pow, ← Complex.conj_mul']
    ring
  have hR0 : ∀ s, s ∉ Set.Icc j₁ j₂ → R s = 0 := fun s hs => by
    simp [hR, hF.2 s hs]
  have hRi : Integrable R := by
    refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := Set.Icc j₁ j₂) ?_ hR0
    rw [hRsum]
    exact integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun k' _ => hint k k'
  have hhR : h = fun θ => R (E + δ * θ) := by
    funext θ
    have e : (E + δ * θ - E) / δ = θ := by rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hδ.ne']
    simp only [h, hR, hFdef, e]
  refine ⟨?_, ?_⟩
  · rw [hhR]
    exact (hRi.comp_add_left E).comp_mul_left' hδ.ne'
  have hchange : ∫ θ, h θ = ((δ⁻¹ : ℝ) : ℂ) * ∫ s, R s := by
    rw [hhR, Measure.integral_comp_mul_left (fun y => R (E + y)) δ, integral_add_left_eq_self R E,
      abs_of_pos (inv_pos.2 hδ), Complex.real_smul]
  have hexp : fH ψ = ∑ k ∈ Finset.range (l + 2), Φ (T k) (extendCubeVec (w k)) :=
    calc_expansion h14 hAlg hH hΦ hA hδ hψ hF
  have hsum : ⟪fH ψ, Φ g (fH ψ)⟫_ℂ = (Real.pi : ℂ)⁻¹ * ∫ s, R s := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hR0, hRsum,
      integral_finsetSum _ fun k _ => integrable_finsetSum _ fun k' _ => hint k k', hexp, sum_inner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_finsetSum _ fun k' _ => hint k k', map_sum, inner_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k' _ => hterm k k'
  have hδ0 : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hδ.ne'
  rw [hsum, hchange]
  push_cast
  field_simp

end QD.Shells
