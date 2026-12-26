module

public import QD.Lib.M9RemovalWard
public import QD.Lib.M9RemovalProfile
public import QD.Lib.MatImPart
public import QD.Lib.Box
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Removing a correction: tools (proof of Lemma 14.17)

The site `ℓ²` norm and the contraction principle in it, the pointwise bound from an excess, a box of given side in a cube,
Schur's test for `p_J²` on site vectors, the resolvent bound from a Ward identity, and the lower bound of a diagonal imaginary
block from a full comparison.
-/

@[expose] public section

open Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder NNReal

namespace QD.M9Removal

open QD.Lib.M9RemovalBlocks

/-- The site `ℓ²` norm `(∑ₓ ‖vₓ‖²)^{1/2}`. -/
noncomputable def nrm2 {ι : Type*} [Fintype ι] (v : ι → ℂ) : ℝ :=
  √(∑ x, ‖v x‖ ^ 2)

section L2

variable {ι : Type*} [Fintype ι]

lemma nrm2_eq (v : ι → ℂ) : ‖(EuclideanSpace.equiv ι ℂ).symm v‖ = nrm2 v := by
  rw [EuclideanSpace.norm_eq]
  rfl

lemma nrm2_nonneg (v : ι → ℂ) : 0 ≤ nrm2 v :=
  Real.sqrt_nonneg _

lemma nrm2_zero : nrm2 (0 : ι → ℂ) = 0 := by
  simp [nrm2]

lemma nrm2_add_le (v w : ι → ℂ) : nrm2 (v + w) ≤ nrm2 v + nrm2 w := by
  rw [← nrm2_eq, ← nrm2_eq, ← nrm2_eq, map_add]
  exact norm_add_le _ _

lemma nrm2_smul (c : ℂ) (v : ι → ℂ) : nrm2 (c • v) = ‖c‖ * nrm2 v := by
  rw [← nrm2_eq, ← nrm2_eq, map_smul, norm_smul]

lemma nrm2_le_real {v : ι → ℂ} {a : ι → ℝ} (h : ∀ x, ‖v x‖ ≤ a x) : nrm2 v ≤ √(∑ x, a x ^ 2) :=
  Real.sqrt_le_sqrt (sum_le_sum fun x _ => pow_le_pow_left₀ (norm_nonneg _) (h x) 2)

variable [DecidableEq ι]

/-- `‖Av‖₂ ≤ ‖A‖ ‖v‖₂`. -/
lemma nrm2_mulVec_le (A : Matrix ι ι ℂ) (v : ι → ℂ) : nrm2 (A *ᵥ v) ≤ ‖A‖ * nrm2 v := by
  have h := Matrix.l2_opNorm_mulVec A ((EuclideanSpace.equiv ι ℂ).symm v)
  have e : ((EuclideanSpace.equiv ι ℂ).symm v).ofLp = v := rfl
  rw [nrm2_eq, nrm2_eq, e] at h
  exact h

end L2

/-- **The contraction principle in the site `ℓ²` norm.** -/
lemma exists_fixed_l2 {ι : Type*} [Fintype ι] (Φ : (ι → ℂ) → ι → ℂ) {r : ℝ} (hr : 0 ≤ r)
    (h0 : nrm2 (Φ 0) ≤ r / 2)
    (hc : ∀ w w', nrm2 w ≤ r → nrm2 w' ≤ r → nrm2 (Φ w - Φ w') ≤ nrm2 (w - w') / 2) :
    ∃ w, nrm2 w ≤ r ∧ Φ w = w := by
  set e := EuclideanSpace.equiv ι ℂ with he
  set Ψ : EuclideanSpace ℂ ι → EuclideanSpace ℂ ι := fun x => e.symm (Φ (e x)) with hΨ
  have hn : ∀ x, ‖x‖ = nrm2 (e x) := fun x => by rw [← nrm2_eq, e.symm_apply_apply]
  have hmaps : Set.MapsTo Ψ (Metric.closedBall 0 r) (Metric.closedBall 0 r) := by
    intro x hx
    rw [mem_closedBall_zero_iff, hn] at hx ⊢
    have h := hc (e x) 0 hx (by rw [nrm2_zero]; exact hr)
    rw [sub_zero] at h
    simp only [hΨ, e.apply_symm_apply]
    have e1 : Φ (e x) = (Φ (e x) - Φ 0) + Φ 0 := by abel
    rw [e1]
    exact (nrm2_add_le _ _).trans (by linarith)
  have hcontr : ContractingWith (1 / 2 : ℝ≥0) (hmaps.restrict Ψ _ _) := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; push_cast; norm_num, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
    have ha := mem_closedBall_zero_iff.1 a.2
    have hb := mem_closedBall_zero_iff.1 b.2
    rw [hn] at ha hb
    rw [Subtype.dist_eq, Subtype.dist_eq, Set.MapsTo.val_restrict_apply, Set.MapsTo.val_restrict_apply, dist_eq_norm,
      dist_eq_norm, hn, hn, map_sub, map_sub]
    simp only [hΨ, e.apply_symm_apply]
    refine (hc _ _ ha hb).trans_eq ?_
    push_cast
    ring
  obtain ⟨x, hx, hfix, -⟩ := hcontr.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hmaps
    (Metric.mem_closedBall_self hr) (edist_ne_top _ _)
  refine ⟨e x, by rw [← hn]; exact mem_closedBall_zero_iff.1 hx, ?_⟩
  have h : e (Ψ x) = e x := congrArg e hfix
  simpa only [hΨ, e.apply_symm_apply] using h

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The pointwise bound from an excess**: `f x ≤ C + |Q|^{1/1000} b` at `x ∈ Q` when `excessNorm Q C f ≤ b`. -/
lemma le_of_excessNorm_le {Q : Finset (Fin 3 → ℤ)} {C b : ℝ} {f : Λ → ℝ} (hb : 0 ≤ b) (h : excessNorm Q C f ≤ b)
    {x : Λ} (hx : x.1 ∈ Q) : f x ≤ C + (Q.card : ℝ) ^ (1 / 1000 : ℝ) * b := by
  set t := max (f x - C) 0 with ht
  have hQ : (0 : ℝ) < Q.card := by exact_mod_cast Finset.card_pos.2 ⟨x.1, hx⟩
  set g : Λ → ℝ := fun y => max (f y - C) 0 ^ (1000 : ℕ) with hg
  have hg0 : ∀ y, 0 ≤ g y := fun y => pow_nonneg (le_max_right _ _) _
  have hsum : t ^ (1000 : ℕ) ≤ ∑ y ∈ univ.filter (fun y : Λ => y.1 ∈ Q), g y :=
    single_le_sum (f := g) (fun y _ => hg0 y) (mem_filter.2 ⟨mem_univ x, hx⟩)
  have hmean0 : 0 ≤ boxMean Q g := div_nonneg (sum_nonneg fun y _ => hg0 y) hQ.le
  have hmean : boxMean Q g ≤ b ^ (1000 : ℕ) := by
    have h1 : boxMean Q g ^ (1 / (1000 : ℝ)) ≤ b := by
      have : excessNorm Q C f = boxMean Q g ^ (1 / ((1000 : ℕ) : ℝ)) := rfl
      rw [this] at h
      exact_mod_cast h
    have h2 := pow_le_pow_left₀ (Real.rpow_nonneg hmean0 _) h1 1000
    rwa [← Real.rpow_natCast, ← Real.rpow_mul hmean0, (by norm_num : (1 / (1000 : ℝ)) * ((1000 : ℕ) : ℝ) = 1),
      Real.rpow_one] at h2
  have h3 : t ^ (1000 : ℕ) ≤ Q.card * b ^ (1000 : ℕ) := by
    have : boxMean Q g = (∑ y ∈ univ.filter (fun y : Λ => y.1 ∈ Q), g y) / Q.card := rfl
    rw [this, div_le_iff₀ hQ] at hmean
    linarith
  have ht0 : 0 ≤ t := le_max_right _ _
  have h4 : t ≤ (Q.card : ℝ) ^ (1 / 1000 : ℝ) * b := by
    have e1 : ((Q.card : ℝ) ^ (1 / 1000 : ℝ) * b) ^ (1000 : ℕ) = Q.card * b ^ (1000 : ℕ) := by
      rw [mul_pow, ← Real.rpow_natCast ((Q.card : ℝ) ^ (1 / 1000 : ℝ)), ← Real.rpow_mul hQ.le]
      norm_num
    rw [← e1] at h3
    exact le_of_pow_le_pow_left₀ (by norm_num) (mul_nonneg (Real.rpow_nonneg hQ.le _) hb) h3
  have : f x - C ≤ t := le_max_left _ _
  linarith

/-- **A box of side `ℓ` in a cube**, containing a given site. -/
lemma exists_box_in_cube {a : Fin 3 → ℤ} {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hn : ℓ ≤ n) {x : Fin 3 → ℤ} (hx : x ∈ cube a n) :
    ∃ Q : Finset (Fin 3 → ℤ), Q ⊆ cube a n ∧ x ∈ Q ∧ IsBoxWithSidesAtLeast (ℓ : ℝ) Q ∧ Q.card = ℓ ^ 3 := by
  rw [cube, QD.Lib.Box.mem_box_iff] at hx
  obtain ⟨lo, hlo⟩ : ∃ lo : Fin 3 → ℤ, ∀ i, lo i = min (x i) (a i + n - ℓ + 1) := ⟨_, fun _ => rfl⟩
  obtain ⟨hi, hhi⟩ : ∃ hi : Fin 3 → ℤ, ∀ i, hi i = lo i + ℓ - 1 := ⟨_, fun _ => rfl⟩
  have hℓ' : (1 : ℤ) ≤ ℓ := by exact_mod_cast hℓ
  have hn' : (ℓ : ℤ) ≤ n := by exact_mod_cast hn
  have hl1 : ∀ i, lo i ≤ x i := fun i => (hlo i).trans_le (min_le_left _ _)
  have hl2 : ∀ i, lo i ≤ a i + n - ℓ + 1 := fun i => (hlo i).trans_le (min_le_right _ _)
  have hl3 : ∀ i, a i + 1 ≤ lo i := fun i => by
    rw [hlo i]; exact le_min (hx i).1 (by omega)
  have hl4 : ∀ i, x i ≤ hi i := fun i => by
    rw [hhi i, hlo i]
    rcases le_total (x i) (a i + n - ℓ + 1) with h | h
    · rw [min_eq_left h]; omega
    · rw [min_eq_right h]; have := (hx i).2; omega
  refine ⟨box lo hi, ?_, ?_, ⟨lo, hi, fun i => by rw [hhi i]; linarith, rfl, fun i => ?_⟩, ?_⟩
  · intro z hz
    rw [QD.Lib.Box.mem_box_iff] at hz
    rw [cube, QD.Lib.Box.mem_box_iff]
    intro i
    have h1 := hz i
    have := hl2 i
    have := hl3 i
    rw [hhi i] at h1
    constructor <;> omega
  · rw [QD.Lib.Box.mem_box_iff]
    exact fun i => ⟨hl1 i, hl4 i⟩
  · rw [boxSide, hhi i]
    push_cast
    ring_nf
    exact le_rfl
  · rw [box, Pi.card_Icc]
    have : ∀ i, (Finset.Icc (lo i) (hi i)).card = ℓ := fun i => by
      rw [Int.card_Icc, hhi i]
      omega
    simp only [this, prod_const, card_univ, Fintype.card_fin]

/-- **Schur's test for `p_J²` on site vectors**: `∑ₓ (∑ᵤ p_J(x,u)² aᵤ)² ≤ (54 (C_pr q J)²)² ∑ᵤ aᵤ²`. -/
lemma sum_sq_profile_sq_le {Cpr q J : ℝ} (hC : 0 < Cpr) (hq : 40 ≤ q) (hJ : 0 < J) (hL : 1 ≤ Cpr * q * J)
    (a : Λ → ℝ) :
    ∑ x : Λ, (∑ u : Λ, profile Cpr q J x.1 u.1 ^ 2 * a u) ^ 2 ≤
      (54 * (Cpr * q * J) ^ 2) ^ 2 * ∑ u : Λ, a u ^ 2 := by
  set K := 54 * (Cpr * q * J) ^ 2 with hK
  have hrow : ∀ x : Fin 3 → ℤ, ∑ u : Λ, profile Cpr q J x u.1 ^ 2 ≤ K := fun x =>
    QD.Lib.M9RemovalProfile.sum_profile_sq_le hC hq hJ hL x
  have h1 : ∀ x : Λ, (∑ u : Λ, profile Cpr q J x.1 u.1 ^ 2 * a u) ^ 2 ≤
      K * ∑ u : Λ, profile Cpr q J x.1 u.1 ^ 2 * a u ^ 2 := by
    intro x
    have := Finset.sum_mul_sq_le_sq_mul_sq univ (fun u : Λ => profile Cpr q J x.1 u.1)
      (fun u => profile Cpr q J x.1 u.1 * a u)
    have e1 : ∀ u : Λ, profile Cpr q J x.1 u.1 * (profile Cpr q J x.1 u.1 * a u) =
        profile Cpr q J x.1 u.1 ^ 2 * a u := fun u => by ring
    have e2 : ∀ u : Λ, (profile Cpr q J x.1 u.1 * a u) ^ 2 = profile Cpr q J x.1 u.1 ^ 2 * a u ^ 2 := fun u => by ring
    simp only [e1, e2] at this
    exact this.trans (mul_le_mul_of_nonneg_right (hrow x.1) (sum_nonneg fun u _ => by positivity))
  calc ∑ x : Λ, (∑ u : Λ, profile Cpr q J x.1 u.1 ^ 2 * a u) ^ 2
      ≤ ∑ x : Λ, K * ∑ u : Λ, profile Cpr q J x.1 u.1 ^ 2 * a u ^ 2 := sum_le_sum fun x _ => h1 x
    _ = K * ∑ u : Λ, a u ^ 2 * ∑ x : Λ, profile Cpr q J u.1 x.1 ^ 2 := by
        rw [← mul_sum, sum_comm]
        congr 1
        refine sum_congr rfl fun u _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun x _ => ?_
        rw [QD.Lib.M9RemovalProfile.profile_symm]
        ring
    _ ≤ K * ∑ u : Λ, a u ^ 2 * K :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hrow u.1) (sq_nonneg _))
          (by positivity)
    _ = K ^ 2 * ∑ u : Λ, a u ^ 2 := by rw [← sum_mul]; ring

/-- **The resolvent bound from a Ward identity**: `‖A⁻¹‖ ≤ δ⁻¹`. -/
lemma norm_inv_le_of_ward {A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hA : IsUnit A) {d : Λ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hd : ∀ x, δ ≤ d x) (hAd : A - Aᴴ = (-(2 * Complex.I)) • orbDiag (fun x => ((d x : ℝ) : ℂ))) :
    ‖A⁻¹‖ ≤ δ⁻¹ := by
  have h := (QD.Lib.M9RemovalWard.ward_le hA hd hAd).1
  have h0 : 0 ≤ (δ : ℂ) • (A⁻¹ᴴ * A⁻¹) := by
    rw [← Matrix.star_eq_conjTranspose]
    exact smul_nonneg (by exact_mod_cast hδ.le) (star_mul_self_nonneg _)
  have h1 := CStarAlgebra.norm_le_norm_of_le_of_nonneg h h0
  rw [norm_smul, ← Matrix.star_eq_conjTranspose, CStarRing.norm_star_mul_self, Complex.norm_real,
    Real.norm_of_nonneg hδ.le] at h1
  have h2 := h1.trans (QD.Lib.MatImPart.norm_matImPart_le _)
  rcases (norm_nonneg A⁻¹).eq_or_lt with h3 | h3
  · rw [← h3]; exact (inv_pos.2 hδ).le
  · rw [le_inv_comm₀ h3 hδ]
    have : δ * ‖A⁻¹‖ ≤ 1 := by nlinarith
    rw [inv_eq_one_div, le_div_iff₀ h3]
    linarith

/-- **The diagonal imaginary block from a full comparison**: `Im G' ⪰ c Im G⁰`, `(Im G⁰)ₓₓ ⪰ λ`, `‖(G - G')ₓₓ‖ ≤ η` give
`(Im G)ₓₓ ⪰ cλ - η`. -/
lemma posSemidef_im_block {G G' G0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {c lam η μ : ℝ} (x : Λ)
    (h1 : (matImPart G' - ((c : ℝ) : ℂ) • matImPart G0).PosSemidef)
    (h2 : (block (matImPart G0) x x - ((lam : ℝ) : ℂ) • 1).PosSemidef) (hc : 0 ≤ c)
    (h3 : ‖block (G - G') x x‖ ≤ η) (h4 : μ ≤ c * lam - η) :
    (matImPart (block G x x) - ((μ : ℝ) : ℂ) • 1).PosSemidef := by
  have b1 : (matImPart (block G' x x) - ((c : ℝ) : ℂ) • block (matImPart G0) x x).PosSemidef := by
    have := h1.submatrix (fun a : Fin M => (x, a))
    convert this using 1
    ext a b
    simp [block, matImPart, Matrix.submatrix]
  set D := matImPart (block (G - G') x x) with hD
  have hDsa : IsSelfAdjoint D := by
    rw [hD, IsSelfAdjoint, matImPart, star_smul, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_conjTranspose]
    simp only [star_inv₀, star_mul', Complex.star_def, map_ofNat, Complex.conj_I]
    ext a b
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    field_simp
    ring
  have b3 : (D + ((‖D‖ : ℝ) : ℂ) • 1).PosSemidef := by
    have := hDsa.neg_algebraMap_norm_le_self
    rw [Matrix.le_iff, Algebra.algebraMap_eq_smul_one, RCLike.real_smul_eq_coe_smul (K := ℂ), sub_neg_eq_add] at this
    exact this
  have hDn : ‖D‖ ≤ η := (QD.Lib.MatImPart.norm_matImPart_le _).trans h3
  have hpos : ∀ r : ℝ, 0 ≤ r → (((r : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosSemidef := fun r hr =>
    Matrix.PosSemidef.one.smul (by exact_mod_cast hr)
  have hsum := ((b1.add (h2.smul (by exact_mod_cast hc : (0 : ℂ) ≤ ((c : ℝ) : ℂ)))).add
    (b3.add (hpos (η - ‖D‖) (by linarith)))).add (hpos (c * lam - η - μ) (by linarith))
  convert hsum using 1
  rw [hD]
  ext a b
  simp only [matImPart, block, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.conjTranspose_apply,
    Matrix.one_apply, smul_eq_mul, star_sub]
  push_cast
  ring

end QD.M9Removal
