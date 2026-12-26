module

public import QD.Proofs.M8Insert.Operators
public import QD.Proofs.M8Insert.Boxes
public import QD.Proofs.M8Insert.Roots
public import QD.Lib.M8Shared

/-!
# Lemma 13.6: the two bounds

The truncated parts of the boxes; the norm of their displaced subsums between the square roots
of the average `Ψ̂` (the outer factors have norm at most one and orthogonal ranges unless the boxes are near); the rank of the
discarded part from the Hilbert-Schmidt norm of `Ψ_Q^{1/2} Y'_Q Ψ_Q^{1/2}`.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder ComplexConjugate
open QD.Lib.M8Shared
open QD.Lib.TruncatedPart (spectralTruncate_facts)
open QD.Lib.TruncatedPartExposed (boxIncl boxEmbed_eq conjTranspose_boxIncl_mul norm_boxIncl_le)

namespace QD.M8Insert

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The first bound of (13.15), between the square roots of the average (proof of Lemma 13.6). -/
lemma insert_bound (split : QD.M2SplitClaim.Stmt) {γ : ℕ → ℝ} (hγ : IsDenominatorSeq γ) {hT : ℝ} {N q : ℕ}
    (Q : Fin N → Finset (Fin 3 → ℤ)) (xQ : Fin N → Fin 3 → ℤ) {Ψh : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hΨh : Ψh.PosDef)
    (hfar : ∀ i j, ¬ Near hT (Q i) (Q j) → (boxIncl M Λ (Q i))ᴴ * Ψh * boxIncl M Λ (Q j) = 0)
    (hWpos : ∀ i, (M8.boxWeight (M := M) (Λ := Λ) (Q i) (xQ i) γ q Ψh).PosDef)
    (hdom : ∀ i, ∀ a ∈ M8.ordersUpTo q, (M8.boxWeight (Q i) (xQ i) γ q Ψh -
      (M8.boxMultiplier (Q i) (xQ i) γ a)ᴴ * ((boxIncl M Λ (Q i))ᴴ * Ψh * boxIncl M Λ (Q i)) *
        M8.boxMultiplier (Q i) (xQ i) γ a).PosSemidef)
    (Y : ∀ i, Matrix (M8.BoxSites Λ (Q i) × Fin M) (M8.BoxSites Λ (Q i) × Fin M) ℂ) (hY : ∀ i, (Y i).IsHermitian)
    {θ D c : ℝ} (hθ : 0 ≤ θ) (hD : 0 ≤ D) (T : Finset (Fin N))
    (hcard : ∀ i, ∀ S : Finset (Fin N), (∀ j ∈ S, Near hT (Q i) (Q j)) → (S.card : ℝ) ≤ D)
    {k : Fin 3 → ℕ} (habs : ∀ a ≤ k, a ∈ M8.ordersUpTo q)
    (hcoef : ∑ a ∈ Finset.Iic k, splitCoeff γ a (k - a) 0 ≤ c) :
    ‖cfc Real.sqrt Ψh * orbDisplaceNorm γ k (∑ i ∈ T, M8.boxEmbed (Q i)
        (M8.truncatedBoxPart θ (M8.boxWeight (Q i) (xQ i) γ q Ψh) (Y i))) * cfc Real.sqrt Ψh‖ ≤ c * (D * θ) := by
  classical
  set W : (i : Fin N) → Matrix (M8.BoxSites Λ (Q i) × Fin M) (M8.BoxSites Λ (Q i) × Fin M) ℂ :=
    fun i => M8.boxWeight (Q i) (xQ i) γ q Ψh with hWdef
  set Sm : (i : Fin N) → (Fin 3 → ℕ) → Matrix (M8.BoxSites Λ (Q i) × Fin M) (M8.BoxSites Λ (Q i) × Fin M) ℂ :=
    fun i a => M8.boxMultiplier (Q i) (xQ i) γ a with hSm
  set Pw : (i : Fin N) → Matrix (M8.BoxSites Λ (Q i) × Fin M) (M8.BoxSites Λ (Q i) × Fin M) ℂ :=
    fun i => cfc (fun x : ℝ => (Real.sqrt x)⁻¹) (W i) with hPw
  set Tc : (i : Fin N) → Matrix (M8.BoxSites Λ (Q i) × Fin M) (M8.BoxSites Λ (Q i) × Fin M) ℂ :=
    fun i => M8.spectralTruncate θ (cfc Real.sqrt (W i) * Y i * cfc Real.sqrt (W i)) with hTc
  set C : (i : Fin N) → Matrix (M8.BoxSites Λ (Q i) × Fin M) (M8.BoxSites Λ (Q i) × Fin M) ℂ :=
    fun i => Pw i * Tc i * Pw i with hC
  have hPwH : ∀ i, (Pw i)ᴴ = Pw i := fun i => (cfc_sqrt_facts (hWpos i)).1
  have hTcn : ∀ i, ‖Tc i‖ ≤ θ := by
    intro i
    have hA : (cfc Real.sqrt (W i) * Y i * cfc Real.sqrt (W i)).IsHermitian := by
      have h := Matrix.isHermitian_mul_mul_conjTranspose (cfc Real.sqrt (W i)) (hY i)
      rwa [show (cfc Real.sqrt (W i))ᴴ = cfc Real.sqrt (W i) from (cfc_sqrt_facts (hWpos i)).2.1] at h
    exact (spectralTruncate_facts hA hθ).2.1
  change ‖cfc Real.sqrt Ψh * orbDisplaceNorm γ k (∑ i ∈ T, M8.boxEmbed (Q i) (C i)) * cfc Real.sqrt Ψh‖ ≤ c * (D * θ)
  set κ : (Fin 3 → ℕ) → ℝ := fun a => splitCoeff γ a (k - a) 0 * (-1) ^ multiIndexAbs (k - a) with hκ
  set X := cfc Real.sqrt Ψh with hX
  set F : Fin N → (Fin 3 → ℕ) → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun i a =>
    X * boxIncl M Λ (Q i) * Sm i a * Pw i * (boxIncl M Λ (Q i))ᴴ with hF
  set T' : Fin N → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun i =>
    boxIncl M Λ (Q i) * Tc i * (boxIncl M Λ (Q i))ᴴ with hT'
  have hXH : Xᴴ = X := (cfc_sqrt_facts hΨh).2.1
  have hXX : X * X = Ψh := (cfc_sqrt_facts hΨh).2.2.1
  have hFH : ∀ i a, (F i a)ᴴ = boxIncl M Λ (Q i) * Pw i * Sm i a * (boxIncl M Λ (Q i))ᴴ * X := by
    intro i a
    have hSH : (Sm i a)ᴴ = Sm i a := conjTranspose_boxMultiplier _ _ _ _
    simp only [hF, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hXH, hSH, hPwH, Matrix.mul_assoc]
  have hprod : ∀ i a a', F i a * T' i * (F i a')ᴴ = X * M8.boxEmbed (Q i) (Sm i a * C i * Sm i a') * X := by
    intro i a a'
    have hEE := conjTranspose_boxIncl_mul (M := M) (Λ := Λ) (Q i)
    have hEE' : ∀ Z : Matrix (M8.BoxSites Λ (Q i) × Fin M) (Λ × Fin M) ℂ,
        (boxIncl M Λ (Q i))ᴴ * (boxIncl M Λ (Q i) * Z) = Z := fun Z => by
      rw [← Matrix.mul_assoc, hEE, Matrix.one_mul]
    rw [hFH, boxEmbed_eq]
    simp only [hF, hT', hC, Matrix.mul_assoc, hEE']
  have hdisp : orbDisplaceNorm γ k (∑ i ∈ T, M8.boxEmbed (Q i) (C i)) =
      ∑ a ∈ Finset.Iic k, ((κ a : ℝ) : ℂ) • ∑ i ∈ T, M8.boxEmbed (Q i) (Sm i a * C i * Sm i (k - a)) := by
    have hlin : orbDisplaceNorm γ k (∑ i ∈ T, M8.boxEmbed (Q i) (C i)) =
        ∑ i ∈ T, orbDisplaceNorm γ k (M8.boxEmbed (Q i) (C i)) := by
      ext p r
      simp only [orbDisplaceNorm, orbDisplace, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum]
    rw [hlin]
    simp only [Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact orbDisplaceNorm_boxEmbed split hγ k (Q i) (xQ i) (C i)
  have hsandwich : X * orbDisplaceNorm γ k (∑ i ∈ T, M8.boxEmbed (Q i) (C i)) * X =
      ∑ a ∈ Finset.Iic k, ((κ a : ℝ) : ℂ) • ∑ i ∈ T, F i a * T' i * (F i (k - a))ᴴ := by
    rw [hdisp, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
    simp only [hprod]
  have hFn : ∀ i, ∀ a ≤ k, ‖F i a‖ ≤ 1 := by
    intro i a ha
    have h1 := norm_outer_le (E := boxIncl M Λ (Q i)) (S := Sm i a) hΨh (hWpos i) (hdom i a (habs a ha))
    refine (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul h1 ?_ (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
    rw [Matrix.l2_opNorm_conjTranspose]
    exact norm_boxIncl_le _
  have hTn : ∀ i, ‖T' i‖ ≤ θ := by
    intro i
    have h1 : ‖boxIncl M Λ (Q i) * Tc i‖ ≤ θ :=
      (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul (norm_boxIncl_le _) (hTcn i) (norm_nonneg _)
        zero_le_one).trans_eq (one_mul θ))
    refine (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul h1 ?_ (norm_nonneg _) hθ).trans_eq (mul_one θ))
    rw [Matrix.l2_opNorm_conjTranspose]
    exact norm_boxIncl_le _
  have horth : ∀ i j a, ¬ Near hT (Q i) (Q j) → (F i a)ᴴ * F j a = 0 := by
    intro i j a h
    have h0 := hfar i j h
    rw [← hXX] at h0
    have e : (F i a)ᴴ * F j a = boxIncl M Λ (Q i) * Pw i * Sm i a *
        ((boxIncl M Λ (Q i))ᴴ * (X * X) * boxIncl M Λ (Q j)) * Sm j a * Pw j * (boxIncl M Λ (Q j))ᴴ := by
      rw [hFH]
      simp only [hF, Matrix.mul_assoc]
    rw [e, h0, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
  have hboxes : ∀ a ≤ k, ‖∑ i ∈ T, F i a * T' i * (F i (k - a))ᴴ‖ ≤ D * θ := by
    intro a ha
    exact norm_sum_mul_mul_le T (fun i j => Near hT (Q i) (Q j)) (fun _ _ h => h.symm) hD hθ
      (fun i _ => hcard i _ fun j hj => (Finset.mem_filter.1 hj).2)
      (fun i => F i a) T' (fun i => F i (k - a)) (fun i _ => hFn i a ha) (fun i _ => hFn i _ tsub_le_self)
      (fun i _ => hTn i) (fun i _ j _ h => horth i j a h) (fun i _ j _ h => horth i j _ h)
  have hκ0 : ∀ a, 0 ≤ splitCoeff γ a (k - a) 0 := fun a =>
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by positivity))
      (div_nonneg (mul_nonneg (mul_nonneg (hγ.1 _).le (hγ.1 _).le) (hγ.1 _).le) (hγ.1 _).le)
  rw [hsandwich]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hcoef (mul_nonneg hD hθ)))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun a ha => ?_
  have e : ‖((κ a : ℝ) : ℂ)‖ = splitCoeff γ a (k - a) 0 := by
    rw [Complex.norm_real, Real.norm_eq_abs, hκ]
    dsimp only
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one, abs_of_nonneg (hκ0 a)]
  rw [norm_smul, e]
  exact mul_le_mul_of_nonneg_left (hboxes a (Finset.mem_Iic.1 ha)) (hκ0 a)

/-- The rank of the discarded part (proof of Lemma 13.6). -/
lemma rank_bound {N : ℕ} (B : Fin N → Finset (Fin 3 → ℤ)) (assign : Root Λ → Fin N)
    (hassign : ∀ r : Root Λ, (Root.site r).1 ∈ B (assign r) ∨ ∃ b : BondIndex Λ, r = .inr b ∧ b.upper.1 ∈ B (assign r))
    {Y' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hY' : Y'.IsHermitian) (hrange : IsRangeOne Y')
    (W : ∀ i, Matrix (M8.BoxSites Λ (M8.layerEnlarge Λ (B i)) × Fin M)
      (M8.BoxSites Λ (M8.layerEnlarge Λ (B i)) × Fin M) ℂ)
    (hW : ∀ i, (W i).PosDef) {θ K : ℝ} (hθ : 0 ≤ θ) (hK : 0 ≤ K) (hWP : ∀ i w, ‖W i * siteProj M w‖ ^ 2 ≤ K) :
    θ ^ 2 * ((Y' - ∑ i, M8.boxEmbed (M8.layerEnlarge Λ (B i)) (M8.truncatedBoxPart θ (W i)
        (M8.boxRestrict (M8.layerEnlarge Λ (B i)) (assignedPart assign Y' i)))).rank : ℝ) ≤
      7 * K * ∑ p, ∑ q, ‖Y' p q‖ ^ 2 := by
  set Q : Fin N → Finset (Fin 3 → ℤ) := fun i => M8.layerEnlarge Λ (B i) with hQ
  set Yb : (i : Fin N) → Matrix (M8.BoxSites Λ (Q i) × Fin M) (M8.BoxSites Λ (Q i) × Fin M) ℂ :=
    fun i => M8.boxRestrict (Q i) (assignedPart assign Y' i) with hYb
  have hYbH : ∀ i, (Yb i).IsHermitian := fun i => (isHermitian_assignedPart assign hY' i).submatrix _
  set Pw : (i : Fin N) → Matrix (M8.BoxSites Λ (Q i) × Fin M) (M8.BoxSites Λ (Q i) × Fin M) ℂ :=
    fun i => cfc (fun x : ℝ => (Real.sqrt x)⁻¹) (W i) with hPw
  set Rt : (i : Fin N) → Matrix (M8.BoxSites Λ (Q i) × Fin M) (M8.BoxSites Λ (Q i) × Fin M) ℂ :=
    fun i => cfc Real.sqrt (W i) with hRt
  set Av : (i : Fin N) → Matrix (M8.BoxSites Λ (Q i) × Fin M) (M8.BoxSites Λ (Q i) × Fin M) ℂ :=
    fun i => Rt i * Yb i * Rt i with hAv
  set Tc : (i : Fin N) → Matrix (M8.BoxSites Λ (Q i) × Fin M) (M8.BoxSites Λ (Q i) × Fin M) ℂ :=
    fun i => M8.spectralTruncate θ (Av i) with hTc
  have hRtH : ∀ i, (Rt i)ᴴ = Rt i := fun i => (cfc_sqrt_facts (hW i)).2.1
  have hAvH : ∀ i, (Av i).IsHermitian := by
    intro i
    have h := Matrix.isHermitian_mul_mul_conjTranspose (Rt i) (hYbH i)
    rwa [hRtH i] at h
  have hrank : ∀ i, θ ^ 2 * ((Av i - Tc i).rank : ℝ) ≤ 7 * K * ∑ p, ∑ q, ‖Yb i p q‖ ^ 2 := by
    intro i
    refine (spectralTruncate_facts (hAvH i) hθ).2.2.trans ((sum_norm_sq_sqrt_conj_le (hW i) (hYbH i)).trans ?_)
    refine sum_norm_sq_mul_le_of_nbr (hW i).isHermitian (shiftNbr (Q i)) (card_shiftNbr_le (Q i)) ?_ (hWP i)
    intro p q hpq
    by_contra h
    obtain ⟨r, -, hr, -⟩ := exists_of_assignedPart_ne_zero assign
      (i := i) (p := (p.1.1, p.2)) (q := (q.1.1, q.2)) h
    exact hpq (mem_shiftNbr hr.eq_or_isNNBond)
  have hYsum : ∑ i, ∑ p, ∑ q, ‖Yb i p q‖ ^ 2 ≤ ∑ p, ∑ q, ‖Y' p q‖ ^ 2 := by
    have h1 : ∀ i, ∑ p, ∑ q, ‖Yb i p q‖ ^ 2 ≤ ∑ p, ∑ q, ‖assignedPart assign Y' i p q‖ ^ 2 := by
      intro i
      set f : M8.BoxSites Λ (Q i) × Fin M → Λ × Fin M := fun q => (q.1.1, q.2) with hf
      have hinj : Function.Injective f := by
        intro p q h
        simp only [hf, Prod.mk.injEq] at h
        exact Prod.ext (Subtype.ext h.1) h.2
      have hle : ∀ g : Λ × Fin M → ℝ, (∀ p, 0 ≤ g p) → ∑ p, g (f p) ≤ ∑ p, g p := by
        intro g hg
        rw [← Finset.sum_image (f := g) hinj.injOn]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ => hg p
      refine le_trans (Finset.sum_le_sum fun p _ => ?_)
        (hle (fun p => ∑ q, ‖assignedPart assign Y' i p q‖ ^ 2) fun p => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      exact hle (fun q => ‖assignedPart assign Y' i (f p) q‖ ^ 2) fun _ => sq_nonneg _
    refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun q _ => sum_norm_sq_assignedPart_le assign p q
  have hdiff : Y' - ∑ i, M8.boxEmbed (Q i) (M8.truncatedBoxPart θ (W i) (Yb i)) =
      ∑ i, boxIncl M Λ (Q i) * (Pw i * (Av i - Tc i) * Pw i) * (boxIncl M Λ (Q i))ᴴ := by
    have hY'sum : Y' = ∑ i, boxIncl M Λ (Q i) * Yb i * (boxIncl M Λ (Q i))ᴴ := by
      conv_lhs => rw [← sum_assignedPart assign hrange]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← boxEmbed_eq]
      refine (boxEmbed_boxRestrict fun p q h => ?_).symm
      refine mem_layerEnlarge_of_assignedPart_ne_zero assign (fun r hr => ?_) h
      rw [← hr]
      exact hassign r
    have hPAP : ∀ i, Pw i * Av i * Pw i = Yb i := by
      intro i
      obtain ⟨-, -, -, hRP, hPR, -⟩ := cfc_sqrt_facts (hW i)
      change Pw i * (Rt i * Yb i * Rt i) * Pw i = Yb i
      have e : Pw i * (Rt i * Yb i * Rt i) * Pw i = (Pw i * Rt i) * Yb i * (Rt i * Pw i) := by
        simp only [Matrix.mul_assoc]
      rw [e, show Pw i * Rt i = 1 from hPR, show Rt i * Pw i = 1 from hRP, Matrix.one_mul, Matrix.mul_one]
    conv_lhs => arg 1; rw [hY'sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : M8.boxEmbed (Q i) (M8.truncatedBoxPart θ (W i) (Yb i)) =
        boxIncl M Λ (Q i) * (Pw i * Tc i * Pw i) * (boxIncl M Λ (Q i))ᴴ := boxEmbed_eq _ _
    rw [e, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.mul_sub (Pw i), Matrix.sub_mul (Pw i * Av i), hPAP]
  change θ ^ 2 * ((Y' - ∑ i, M8.boxEmbed (Q i) (M8.truncatedBoxPart θ (W i) (Yb i))).rank : ℝ) ≤ _
  have hrk : (Y' - ∑ i, M8.boxEmbed (Q i) (M8.truncatedBoxPart θ (W i) (Yb i))).rank ≤ ∑ i, (Av i - Tc i).rank := by
    rw [hdiff]
    refine (rank_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans
      ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)))
  have h2 : ((Y' - ∑ i, M8.boxEmbed (Q i) (M8.truncatedBoxPart θ (W i) (Yb i))).rank : ℝ) ≤
      ∑ i, ((Av i - Tc i).rank : ℝ) := by exact_mod_cast hrk
  refine (mul_le_mul_of_nonneg_left h2 (sq_nonneg θ)).trans ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun i _ => hrank i).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hYsum (mul_nonneg (by norm_num) hK)

end QD.M8Insert
