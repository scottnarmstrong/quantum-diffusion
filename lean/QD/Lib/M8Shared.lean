module

public import QD.Statements.M4.Orbitalbounds
public import QD.Defs.M8.Stopping
public import QD.Defs.M8.Weight
public import QD.Lib.ColumnWeight
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Library: facts on the lengths, the orders, the weight and the bounds before stopping of §13

Source: §13.2 to §13.3.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder ComplexConjugate
open Filter

namespace QD.Lib.M8Shared

section Matrices

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A diagonal matrix has at most the norm of its largest entry. -/
lemma norm_diagonal_le_of {d : n → ℂ} {b : ℝ} (hb : 0 ≤ b) (h : ∀ i, ‖d i‖ ≤ b) : ‖Matrix.diagonal d‖ ≤ b := by
  rw [Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg hb).2 h

/-- The square roots of a positive definite matrix by the functional calculus. -/
lemma cfc_sqrt_facts {W : Matrix n n ℂ} (hW : W.PosDef) :
    let P := cfc (fun x : ℝ => (Real.sqrt x)⁻¹) W
    let Q := cfc Real.sqrt W
    Pᴴ = P ∧ Qᴴ = Q ∧ Q * Q = W ∧ Q * P = 1 ∧ P * Q = 1 ∧ P * W * P = 1 := by
  intro P Q
  have hsa : IsSelfAdjoint W := hW.isHermitian
  have hfin : (spectrum ℝ W).Finite := Matrix.finite_real_spectrum
  have hcont : ∀ f : ℝ → ℝ, ContinuousOn f (spectrum ℝ W) := fun f => hfin.continuousOn f
  have hpos : ∀ x ∈ spectrum ℝ W, 0 < x := by
    rw [hW.isHermitian.spectrum_real_eq_range_eigenvalues]
    rintro x ⟨i, rfl⟩
    exact hW.eigenvalues_pos i
  have hP : Pᴴ = P := cfc_predicate (fun x : ℝ => (Real.sqrt x)⁻¹) W
  have hQ : Qᴴ = Q := cfc_predicate Real.sqrt W
  have hQQ : Q * Q = W := by
    rw [← cfc_mul Real.sqrt Real.sqrt W (hcont _) (hcont _)]
    conv_rhs => rw [← cfc_id' ℝ W hsa]
    exact cfc_congr fun x hx => Real.mul_self_sqrt (hpos x hx).le
  have hQP : Q * P = 1 := by
    rw [← cfc_mul Real.sqrt (fun x : ℝ => (Real.sqrt x)⁻¹) W (hcont _) (hcont _), ← cfc_const_one ℝ W hsa]
    exact cfc_congr fun x hx => mul_inv_cancel₀ (Real.sqrt_pos.2 (hpos x hx)).ne'
  have hPQ : P * Q = 1 := mul_eq_one_comm.1 hQP
  refine ⟨hP, hQ, hQQ, hQP, hPQ, ?_⟩
  rw [← hQQ, ← Matrix.mul_assoc, hPQ, Matrix.one_mul, hQP]

end Matrices

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma norm_siteProj_le (x : Λ) : ‖(siteProj M x : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)‖ ≤ 1 :=
  norm_diagonal_le_of zero_le_one fun p => by
    split_ifs <;> simp

lemma conjTranspose_siteProj (x : Λ) :
    (siteProj M x : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)ᴴ = siteProj M x := by
  rw [siteProj, Matrix.diagonal_conjTranspose]
  congr 1
  funext p
  rw [Pi.star_apply]
  split_ifs <;> simp

/-- The positive summand of the weight at one parameter and one order. -/
noncomputable def term (γ h : ℕ → ℝ) (G : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (i : ℕ) (k : Fin 3 → ℕ) :
    Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  ((h i ^ (-2 : ℝ) : ℝ) : ℂ) •
    ((orbDisplaceNorm γ k (G i))ᴴ * orbDisplaceNorm γ k (G i) + orbDisplaceNorm γ k (G i) * (orbDisplaceNorm γ k (G i))ᴴ)

lemma weightMatrix_eq (Ps : Finset ℕ) (Ks : Finset (Fin 3 → ℕ)) (ℓin : ℝ) (γ h : ℕ → ℝ)
    (G : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    M8.weightMatrix Ps Ks ℓin γ h G = ((ℓin ^ 12 : ℝ) : ℂ) • 1 + ∑ i ∈ Ps, ∑ k ∈ Ks, term γ h G i k := by
  rw [M8.weightMatrix]
  rfl

/-- The weight is positive definite, lies above `ℓ_in^{12}`, and dominates `h_i^{-2}` times each of its squares. -/
lemma weight_facts (Ps : Finset ℕ) (Ks : Finset (Fin 3 → ℕ)) {ℓin : ℝ} (hℓ : 0 < ℓin) (γ : ℕ → ℝ) {h : ℕ → ℝ}
    (hh : ∀ i, 0 < h i) (G : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    let W := M8.weightMatrix Ps Ks ℓin γ h G
    W.PosDef ∧ (W - ((ℓin ^ 12 : ℝ) : ℂ) • 1).PosSemidef ∧
      ∀ i ∈ Ps, ∀ k ∈ Ks,
        (((h i ^ 2 : ℝ) : ℂ) • W - (orbDisplaceNorm γ k (G i))ᴴ * orbDisplaceNorm γ k (G i)).PosSemidef ∧
        (((h i ^ 2 : ℝ) : ℂ) • W - orbDisplaceNorm γ k (G i) * (orbDisplaceNorm γ k (G i))ᴴ).PosSemidef := by
  intro W
  have hterm : ∀ i k, (term γ h G i k).PosSemidef := fun i k =>
    ((Matrix.posSemidef_conjTranspose_mul_self _).add (Matrix.posSemidef_self_mul_conjTranspose _)).smul
      (Complex.zero_le_real.2 (Real.rpow_nonneg (hh i).le _))
  have hsum : (∑ i ∈ Ps, ∑ k ∈ Ks, term γ h G i k).PosSemidef :=
    Matrix.posSemidef_sum _ fun i _ => Matrix.posSemidef_sum _ fun k _ => hterm i k
  have hc : (0 : ℂ) < ((ℓin ^ 12 : ℝ) : ℂ) := Complex.zero_lt_real.2 (pow_pos hℓ _)
  have hW : W = ((ℓin ^ 12 : ℝ) : ℂ) • 1 + ∑ i ∈ Ps, ∑ k ∈ Ks, term γ h G i k := weightMatrix_eq ..
  have hbase : (((ℓin ^ 12 : ℝ) : ℂ) • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)).PosSemidef :=
    Matrix.PosSemidef.one.smul hc.le
  refine ⟨?_, ?_, fun i hi k hk => ?_⟩
  · rw [hW]
    exact (Matrix.PosDef.one.smul hc).add_posSemidef hsum
  · rw [hW, add_sub_cancel_left]
    exact hsum
  · have h1 : term γ h G i k ≤ ∑ i ∈ Ps, ∑ k ∈ Ks, term γ h G i k :=
      (Finset.single_le_sum (f := fun k => term γ h G i k) (fun k _ => (hterm i k).nonneg) hk).trans
        (Finset.single_le_sum (f := fun i => ∑ k ∈ Ks, term γ h G i k)
          (fun i _ => Finset.sum_nonneg fun k _ => (hterm i k).nonneg) hi)
    have h2 : (W - term γ h G i k).PosSemidef := by
      have h3 := (Matrix.le_iff.1 h1).add hbase
      rw [hW]
      convert h3 using 1
      abel
    set A := orbDisplaceNorm γ k (G i) with hA
    have h4 : ((h i ^ 2 : ℝ) : ℂ) • term γ h G i k = Aᴴ * A + A * Aᴴ := by
      rw [term, smul_smul, ← hA]
      have e : h i ^ 2 * h i ^ (-2 : ℝ) = 1 := by
        rw [Real.rpow_neg (hh i).le, Real.rpow_two, mul_inv_cancel₀ (pow_ne_zero _ (hh i).ne')]
      rw [← Complex.ofReal_mul, e, Complex.ofReal_one, one_smul]
    have h5 := h2.smul (Complex.zero_le_real.2 (sq_nonneg (h i)))
    rw [smul_sub, h4] at h5
    constructor
    · convert h5.add (Matrix.posSemidef_self_mul_conjTranspose A) using 1
      abel
    · convert h5.add (Matrix.posSemidef_conjTranspose_mul_self A) using 1
      abel

/-- The norm of the compression of the weight to a site, from the site bounds of the displaced resolvents. -/
lemma norm_siteProj_weight_le {Ps : Finset ℕ} {Ks : Finset (Fin 3 → ℕ)} {ℓin : ℝ} (hℓ : 0 ≤ ℓin) {γ h : ℕ → ℝ}
    (hh : ∀ i, 0 < h i) {G : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {a : ℝ} (ha : 0 ≤ a) (x : Λ)
    (hsize : ∀ i ∈ Ps, ∀ k ∈ Ks, ‖siteProj M x * orbDisplaceNorm γ k (G i)‖ ≤ a * h i ∧
      ‖orbDisplaceNorm γ k (G i) * siteProj M x‖ ≤ a * h i) :
    ‖siteProj M x * M8.weightMatrix Ps Ks ℓin γ h G * siteProj M x‖ ≤
      ℓin ^ 12 + (Ps.card : ℝ) * Ks.card * (2 * a ^ 2) := by
  set Px : Matrix (Λ × Fin M) (Λ × Fin M) ℂ := siteProj M x with hPx
  have hP1 : ‖Px‖ ≤ 1 := norm_siteProj_le x
  have hPH : Pxᴴ = Px := conjTranspose_siteProj x
  have hbase : ‖Px * (((ℓin ^ 12 : ℝ) : ℂ) • 1) * Px‖ ≤ ℓin ^ 12 := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (pow_nonneg hℓ _)]
    refine mul_le_of_le_one_right (pow_nonneg hℓ _) ((norm_mul_le _ _).trans ?_)
    exact (mul_le_mul hP1 hP1 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hterm : ∀ i ∈ Ps, ∀ k ∈ Ks, ‖Px * term γ h G i k * Px‖ ≤ 2 * a ^ 2 := by
    intro i hi k hk
    obtain ⟨h1, h2⟩ := hsize i hi k hk
    set A := orbDisplaceNorm γ k (G i) with hA
    have e : Px * term γ h G i k * Px =
        ((h i ^ (-2 : ℝ) : ℝ) : ℂ) • ((A * Px)ᴴ * (A * Px) + (Px * A) * (Px * A)ᴴ) := by
      rw [term, ← hA, Matrix.mul_smul, Matrix.smul_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPH,
        Matrix.mul_add, Matrix.add_mul]
      simp only [Matrix.mul_assoc]
    have hb : 0 ≤ a * h i := mul_nonneg ha (hh i).le
    have h3 : ‖(A * Px)ᴴ * (A * Px)‖ ≤ (a * h i) ^ 2 := by
      rw [sq]
      refine (norm_mul_le _ _).trans (mul_le_mul ?_ h2 (norm_nonneg _) hb)
      rw [Matrix.l2_opNorm_conjTranspose]
      exact h2
    have h4 : ‖(Px * A) * (Px * A)ᴴ‖ ≤ (a * h i) ^ 2 := by
      rw [sq]
      refine (norm_mul_le _ _).trans (mul_le_mul h1 ?_ (norm_nonneg _) hb)
      rw [Matrix.l2_opNorm_conjTranspose]
      exact h1
    have e2 : h i ^ (-2 : ℝ) * (2 * (a * h i) ^ 2) = 2 * a ^ 2 := by
      have := (hh i).ne'
      rw [Real.rpow_neg (hh i).le, Real.rpow_two]
      field_simp
    rw [e, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (hh i).le _), ← e2]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (Real.rpow_nonneg (hh i).le _)
    linarith
  rw [weightMatrix_eq, Matrix.mul_add, Matrix.add_mul]
  refine (norm_add_le _ _).trans (add_le_add hbase ?_)
  rw [Matrix.mul_sum, Matrix.sum_mul]
  have e : (Ps.card : ℝ) * Ks.card * (2 * a ^ 2) = ∑ _i ∈ Ps, ∑ _k ∈ Ks, 2 * a ^ 2 := by
    simp only [Finset.sum_const, nsmul_eq_mul]
    ring
  rw [e]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [Matrix.mul_sum, Matrix.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => hterm i hi k hk)

/-- The strict tests of the stopping rule give the tests with jumps. -/
lemma jumpTests_of_strict {S : Matrix Λ Λ ℝ} {g₀ : Λ → ℂ} {G₀ G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {L η s : ℝ}
    {qpol qstar qmax : ℕ} (h : M8.JumpTestsStrict S g₀ G₀ G L η s qpol qstar qmax) :
    M4.JumpTests 1 S g₀ G₀ G L η s qpol qstar qmax := by
  intro G' hG'
  obtain ⟨h1, h2⟩ := h G' hG'
  refine ⟨fun x₀ ψ hψ => ?_, fun p hp => ?_⟩
  · obtain ⟨h3, h4⟩ := h1 x₀ ψ hψ
    refine ⟨?_, fun p hp => ?_⟩
    · rw [M4.FourthPowerTest, one_mul]
      exact h3.le
    · rw [M4.ColumnTest, one_mul]
      exact (h4 p hp).le
  · obtain ⟨h3, h4⟩ := h2 p hp
    refine ⟨fun x y => ?_, fun Λ' hΛ' => ?_⟩
    · rw [one_mul]
      exact (h3 x y).le
    · rw [M4.SchattenTest, one_mul]
      exact (h4 Λ' hΛ').le

/-- `n ≤ 2 C log L` when `2^n ≤ L^C`. -/
lemma le_of_two_pow_le {n : ℕ} {L C : ℝ} (hL : 0 < L) (h : (2 : ℝ) ^ n ≤ L ^ C) : (n : ℝ) ≤ 2 * C * Real.log L := by
  have h1 := Real.log_le_log (by positivity) h
  rw [Real.log_pow, Real.log_rpow hL] at h1
  have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) n)
  linarith

/-- The number of corrections at or after a time is logarithmic. -/
lemma correctionsFrom_le {ℓ L C t : ℝ} (hL : 1 ≤ L) (hC : 0 ≤ C) (hℓ : ℓ ≤ L ^ C) :
    (M8.correctionsFrom ℓ L t : ℝ) ≤ 2 * C * Real.log L + 3 := by
  have hL0 : 0 < L := by linarith
  have hb : 0 ≤ 2 * C * Real.log L := mul_nonneg (by linarith) (Real.log_nonneg hL)
  set N : ℕ := ⌊2 * C * Real.log L⌋₊ + 1 with hN
  set F : Finset ℝ := {M8.startTime L, M8.finTime ℓ} ∪ (Finset.range N).image fun i => 1 - (2 ^ i * L) ^ (-2 : ℝ) with hF
  have hsub : {s' : ℝ | M8.IsCorrectionTime ℓ L s' ∧ t ≤ s'} ⊆ (F : Set ℝ) := by
    rintro s ⟨h, -⟩
    rw [Finset.mem_coe, hF, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image]
    rcases h with h | ⟨i, -, hi, h⟩ | h
    · exact Or.inl (Or.inl h)
    · refine Or.inr ⟨i, ?_, h.symm⟩
      have h1 : (2 : ℝ) ^ i ≤ L ^ C :=
        (le_mul_of_one_le_right (by positivity) hL).trans (hi.le.trans hℓ)
      have h2 := Nat.le_floor (le_of_two_pow_le hL0 h1)
      rw [Finset.mem_range]
      omega
    · exact Or.inl (Or.inr h)
  have h1 : M8.correctionsFrom ℓ L t ≤ F.card :=
    (Set.ncard_le_ncard hsub F.finite_toSet).trans (Set.ncard_coe_finset F).le
  have h2 : F.card ≤ 2 + N := by
    refine (Finset.card_union_le _ _).trans (add_le_add Finset.card_le_two ?_)
    exact Finset.card_image_le.trans (Finset.card_range N).le
  have h3 : (M8.correctionsFrom ℓ L t : ℝ) ≤ ((2 + N : ℕ) : ℝ) := Nat.cast_le.2 (h1.trans h2)
  have h4 := Nat.floor_le hb
  rw [hN] at h3
  push_cast at h3
  linarith

/-- The index of the last parameter: it is logarithmic, and its height is at least `ℓ_in^{-10}`. -/
lemma jFin_facts {ℓ L C : ℝ} (hL : 1 ≤ L) (hC : 0 ≤ C) (hℓ : 0 < ℓ) (hℓ2 : ℓ ^ 2 ≤ L ^ C) :
    (M8.jFin ℓ L : ℝ) ≤ 2 * C * Real.log L + 1 ∧ L ^ (-10 : ℝ) ≤ M8.eta ℓ (M8.jFin ℓ L) := by
  have hL0 : 0 < L := by linarith
  have he : ∀ i, M8.eta ℓ i = 2 ^ i * (ℓ ^ 2)⁻¹ := fun i => by
    rw [M8.eta, Real.rpow_neg hℓ.le, Real.rpow_two]
  have hne : {j : ℕ | L ^ (-10 : ℝ) ≤ M8.eta ℓ j}.Nonempty := by
    obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt (L ^ (-10 : ℝ) * ℓ ^ 2) (one_lt_two (α := ℝ))
    refine ⟨i, ?_⟩
    rw [Set.mem_ofPred_eq, he, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact hi.le
  refine ⟨?_, Nat.sInf_mem hne⟩
  rcases Nat.eq_zero_or_pos (M8.jFin ℓ L) with h0 | h0
  · rw [h0, Nat.cast_zero]
    have := mul_nonneg (show 0 ≤ 2 * C by linarith) (Real.log_nonneg hL)
    linarith
  obtain ⟨m, hm⟩ : ∃ m, M8.jFin ℓ L = m + 1 := ⟨M8.jFin ℓ L - 1, by omega⟩
  have h1 : M8.eta ℓ m < L ^ (-10 : ℝ) := by
    have hk : m < M8.jFin ℓ L := by omega
    exact not_le.1 (Nat.notMem_of_lt_sInf hk)
  have h2 : L ^ (-10 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num)
  have h3 : (2 : ℝ) ^ m ≤ L ^ C := by
    have h4 := h1.le.trans h2
    rw [he, ← div_eq_mul_inv, div_le_one (by positivity)] at h4
    exact h4.trans hℓ2
  have := le_of_two_pow_le hL0 h3
  rw [hm]
  push_cast
  linarith

/-- At most `(q + 1)³` multi-indices have order at most `q`. -/
lemma card_ordersUpTo_le (q : ℕ) : (M8.ordersUpTo q).card ≤ (q + 1) ^ 3 := by
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Fintype.card_piFinset]
  simp

/-- (8.7) of Proposition 8.8 with jumps, for upper solutions on an interval of energies containing `0`. -/
lemma mthree (orb : QD.Orbitalbounds.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc12 : cstar ≤ 1 / 12) {a b : ℝ} (ha : -2 < a)
    (hab : a ≤ b) (hb : b < 2) (qpol qStar : ℕ) :
    ∃ L₀ : ℝ, ∀ ℓin : ℝ, L₀ ≤ ℓin → ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)) [Nonempty Λ], IsCubeOfSide Λ n →
      ∀ cf : Cond, (∀ x j, cstar ≤ cf x j) → (∀ x, cf.degree x ≤ 1 / 2) → ∀ M : ℕ, 0 < M → ∀ z : ℂ,
      z.re ∈ Set.Icc (min a 0) (max b 0) → 0 ≤ z.im → z.im ≤ 1 → ∀ s₀ sFin t : ℝ, 1 / 2 ≤ s₀ → s₀ < sFin → sFin < 1 →
      s₀ ≤ t → t ≤ sFin → ∀ (H₀ H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g₀ g : Λ → ℂ), H₀.IsHermitian → H.IsHermitian →
      IsUpperSolution H₀ (walkMatrix cf Λ) s₀ z g₀ → IsUpperSolution H (walkMatrix cf Λ) t z g → (0 : ℝ) < qpol →
      ((M : ℝ) * (Λ.card : ℝ)) ^ (1 / (2 * (qpol : ℝ))) ≤ ℓin ^ (5 / 10 ^ 6 : ℝ) → 1 ≤ qStar → ∀ qm : ℕ, qStar ≤ qm →
      M4.BasicBounds n ℓin (M8.radius ℓin) (heightLength (1 - t) z.im) (shiftedResolvent H₀ (walkMatrix cf Λ) s₀ z g₀)
        (shiftedResolvent H (walkMatrix cf Λ) t z g) →
      M4.JumpTests 1 (walkMatrix cf Λ) g₀ (shiftedResolvent H₀ (walkMatrix cf Λ) s₀ z g₀)
        (shiftedResolvent H (walkMatrix cf Λ) t z g) ℓin z.im t qpol qStar qm →
      ∀ k : Fin 3 → ℕ, multiIndexAbs k ≤ qm →
        let G := shiftedResolvent H (walkMatrix cf Λ) t z g
        let γ := M3.jumpDenominators ℓin (heightLength (1 - t) 0) qStar
        ‖orbDisplaceNorm γ k G‖ ≤ 28 * M8.radius ℓin * ℓin ^ (1 / 10 ^ 4 : ℝ) * heightLength (1 - t) z.im ^ 2 ∧
        ∀ x : Λ, ‖siteProj M x * orbDisplaceNorm γ k G‖ ≤ 5 * M8.radius ℓin ^ 2 * heightLength (1 - t) z.im ∧
          ‖orbDisplaceNorm γ k G * siteProj M x‖ ≤ 5 * M8.radius ℓin ^ 2 * heightLength (1 - t) z.im := by
  obtain ⟨L₀, -, horb⟩ := orb cstar hc0 hc12 (min a 0) (max b 0) (lt_min ha (by norm_num))
    (min_le_max.trans (max_le_max hab le_rfl)) (max_lt hb (by norm_num)) qpol qStar 1 []
  refine ⟨L₀, fun ℓin hL n Λ _ hcube cf hcf hdeg M hM z hzre hz0 hz1 s₀ sFin t hs₀ hsF hsF1 ht0 ht1 H₀ H g₀ g
    hH₀ hH hg₀ hg hqpol hpow hqs1 qm hqm hbb htests k hk => ?_⟩
  intro G γ
  have eR : M3.lengthR ℓin (1 / 10 ^ 16) = M8.radius ℓin := by
    rw [M3.lengthR, M8.radius]
    congr 1
    norm_num
  rw [← eR] at hbb ⊢
  have hres := horb (1 / 10 ^ 16) (by positivity) le_rfl ℓin hL n Λ hcube cf hcf hdeg M hM z.re z.im hzre hz0 hz1 s₀ s₀
    sFin t hs₀ le_rfl hsF hsF1.le (fun _ => hsF1) ht0 ht1 H₀ H g₀ g hH₀ hH (Or.inl hg₀) (Or.inl hg) false ℓin [] qm
  have hmain := (hres rfl (fun h => absurd h Bool.false_ne_true)
    (fun _ => ⟨rfl, hsF1, by exact_mod_cast hqpol, hpow, hqs1, hqm⟩)
    ⟨hbb, fun h => absurd h Bool.false_ne_true⟩ htests).1
  have h3 := fun (x₀ : Λ) => hmain none (Or.inl rfl) G (Set.mem_insert _ _) x₀ (Pi.single ⟨0, hM⟩ 1)
    (QD.Lib.isUnitVec_single _) k hk
  obtain ⟨x₁⟩ := (inferInstance : Nonempty Λ)
  refine ⟨(h3 x₁).2.2.2.1, fun x => ?_⟩
  have h4 := (h3 x).2.2.2.2
  exact ⟨le_trans (le_add_of_nonneg_right (norm_nonneg _)) h4, le_trans (le_add_of_nonneg_left (norm_nonneg _)) h4⟩

/-- The number of squares in the weight is below `ℓ_in^{12}`. -/
lemma count_le {p q ℓin R K : ℝ} (hL1 : 1 ≤ ℓin) (hR0 : 0 ≤ R) (hRL : R ≤ ℓin) (hK : 0 ≤ K) (hL50 : 50 * K ^ 4 ≤ ℓin)
    (hq : 0 ≤ q) (h3 : p ≤ K * ℓin) (h4 : q ≤ (K * ℓin) ^ 3) : p * q * (50 * R ^ 4) ≤ ℓin ^ 12 := by
  have hL0 : 0 ≤ ℓin := by linarith
  have hKL : 0 ≤ K * ℓin := mul_nonneg hK hL0
  have h5 : p * q * (50 * R ^ 4) ≤ K * ℓin * (K * ℓin) ^ 3 * (50 * ℓin ^ 4) :=
    mul_le_mul (mul_le_mul h3 h4 hq hKL)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR0 hRL 4) (by norm_num)) (by positivity)
      (mul_nonneg hKL (pow_nonneg hKL 3))
  have e : K * ℓin * (K * ℓin) ^ 3 * (50 * ℓin ^ 4) = 50 * K ^ 4 * ℓin ^ 8 := by ring
  have e2 : ℓin ^ 12 = ℓin ^ 4 * ℓin ^ 8 := by ring
  refine (h5.trans_eq e).trans ?_
  rw [e2]
  exact mul_le_mul_of_nonneg_right (hL50.trans (le_self_pow₀ hL1 (by norm_num))) (by positivity)

/-- The rank factor of the jump tests, from the orders (13.10). -/
lemma card_pow_le {ℓ ℓin Cvol : ℝ} {qpol M : ℕ} {Λ : Finset (Fin 3 → ℤ)} (hcube : IsCubeOfSide Λ (M8.sideLength ℓ))
    (hM : 1 ≤ M) (hL1 : 1 ≤ ℓin) (hCvol : 0 < Cvol) (hqpol : 2 * (10 : ℝ) ^ (5 : ℕ) * Cvol ≤ qpol)
    (hord : ℓ ^ 2 + (M8.sideLength ℓ : ℝ) ^ 3 + (M : ℝ) ^ 2 ≤ ℓin ^ Cvol) :
    ((M : ℝ) * (Λ.card : ℝ)) ^ (1 / (2 * (qpol : ℝ))) ≤ ℓin ^ (5 / 10 ^ 6 : ℝ) := by
  have hL0 : 0 < ℓin := by linarith
  have hcard : Λ.card = M8.sideLength ℓ ^ 3 := by
    obtain ⟨a₀, ha₀⟩ := hcube
    rw [ha₀, cube, box, Pi.card_Icc]
    simp
  have hn : (M : ℝ) * (Λ.card : ℝ) ≤ ℓin ^ (2 * Cvol) := by
    have h1 : (M : ℝ) ≤ ℓin ^ Cvol := by
      have h2 : (M : ℝ) ≤ (M : ℝ) ^ 2 := le_self_pow₀ (by exact_mod_cast hM) two_ne_zero
      have := sq_nonneg ℓ
      have : (0 : ℝ) ≤ (M8.sideLength ℓ : ℝ) ^ 3 := by positivity
      linarith
    have h3 : (Λ.card : ℝ) ≤ ℓin ^ Cvol := by
      rw [hcard, Nat.cast_pow]
      have := sq_nonneg ℓ
      have := sq_nonneg (M : ℝ)
      linarith
    rw [two_mul, Real.rpow_add hL0]
    exact mul_le_mul h1 h3 (Nat.cast_nonneg _) (Real.rpow_nonneg hL0.le _)
  have hqpol0 : (0 : ℝ) < qpol := lt_of_lt_of_le (by positivity) hqpol
  refine (Real.rpow_le_rpow (by positivity) hn (by positivity)).trans ?_
  rw [← Real.rpow_mul hL0.le]
  refine Real.rpow_le_rpow_of_exponent_le hL1 ?_
  have e : 2 * Cvol * (1 / (2 * (qpol : ℝ))) = Cvol / qpol := by field_simp
  rw [e, div_le_iff₀ hqpol0]
  linarith

/-- The real part of a parameter stays in the interval of energies enlarged to contain `0`. -/
lemma param_re_mem {a b E ℓ : ℝ} (hE : E ∈ Set.Icc a b) (hsF : M8.finTime ℓ ≤ 1) (i : ℕ) :
    (M8.param E ℓ i).re ∈ Set.Icc (min a 0) (max b 0) := by
  have e : (M8.param E ℓ i).re = Real.sqrt (M8.finTime ℓ) * E := by simp [M8.param]
  have hsq1 : Real.sqrt (M8.finTime ℓ) ≤ 1 := by
    rw [Real.sqrt_le_one]
    exact hsF
  have hsq0 := Real.sqrt_nonneg (M8.finTime ℓ)
  rw [e]
  constructor
  · rcases le_total 0 E with hE0 | hE0
    · exact (min_le_right _ _).trans (mul_nonneg hsq0 hE0)
    · refine (min_le_left _ _).trans (hE.1.trans ?_)
      exact (one_mul E).symm.le.trans (mul_le_mul_of_nonpos_right hsq1 hE0)
  · rcases le_total 0 E with hE0 | hE0
    · refine le_trans (le_trans ?_ hE.2) (le_max_left _ _)
      exact mul_le_of_le_one_left hE0 hsq1
    · exact (mul_nonpos_of_nonneg_of_nonpos hsq0 hE0).trans (le_max_right _ _)

/-- The heights of the parameters are at most one. -/
lemma eta_le_one {ℓ ℓin : ℝ} (hℓ1 : 1 ≤ ℓ) (h28 : 28 ≤ ℓin) {i : ℕ} (hi : i ≤ M8.jFin ℓ ℓin) : M8.eta ℓ i ≤ 1 := by
  have hL1 : 1 ≤ ℓin := by linarith
  have h2 : ℓ ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hℓ1 (by norm_num)
  cases i with
  | zero => rwa [M8.eta, pow_zero, one_mul]
  | succ m =>
    have hk' : m < M8.jFin ℓ ℓin := by omega
    have h3 : M8.eta ℓ m < ℓin ^ (-10 : ℝ) := not_le.1 (Nat.notMem_of_lt_sInf hk')
    have h4 : ℓin ^ (-10 : ℝ) ≤ 1 / 2 := by
      refine (Real.rpow_le_rpow_of_exponent_le hL1 (show (-10 : ℝ) ≤ -1 by norm_num)).trans ?_
      rw [Real.rpow_neg_one, one_div]
      exact inv_anti₀ two_pos (by linarith)
    have e : M8.eta ℓ (m + 1) = 2 * M8.eta ℓ m := by
      rw [M8.eta, M8.eta, pow_succ]
      ring
    rw [e]
    linarith

/-- The initial length is strictly below the final one. -/
lemma ellIn_lt {M : ℕ} {b₁ b₂ cbox Θ ℓ : ℝ} (hM : 1 ≤ M) (hset : M8.IsSetup M b₁ b₂ cbox Θ ℓ)
    (h28 : 28 ≤ M8.ellIn M Θ) : M8.ellIn M Θ < ℓ := by
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hΘ1 : 1 ≤ Θ := (Real.one_le_rpow hMr (by norm_num)).trans hset.2.2.2.1
  have h1 : Θ ^ 2 ≤ ℓ := by
    refine le_trans ?_ hset.2.2.2.2.1
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hΘ1 hset.1
  have h2 : M8.ellIn M Θ ≤ Θ := by
    rw [M8.ellIn]
    split_ifs
    · conv_rhs => rw [← Real.rpow_one Θ]
      exact Real.rpow_le_rpow_of_exponent_le hΘ1 (by norm_num)
    · exact (Real.rpow_le_rpow_of_exponent_le hMr (by norm_num)).trans hset.2.2.2.1
  have h3 : Θ < Θ ^ 2 := by
    rw [sq]
    exact lt_mul_of_one_lt_left (by linarith) (by linarith)
  linarith

/-- The conditions on a large length `L`. -/
lemma large_length (Cvol : ℝ) : ∀ᶠ L : ℝ in atTop,
    2 ≤ L ∧ 2 ≤ L ^ ((10 : ℝ) ^ (-16 : ℤ)) ∧ Cvol * Real.log L ≤ L ^ ((10 : ℝ) ^ (-16 : ℤ)) ∧
      L ^ (-0.01 : ℝ) ≤ ((L ^ ((10 : ℝ) ^ (-16 : ℤ))) ^ 2)⁻¹ / 10 := by
  set r : ℝ := (10 : ℝ) ^ (-16 : ℤ) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : 0 < 0.01 - 2 * r := by rw [hr]; norm_num
  have h1 := (tendsto_rpow_atTop hr0).eventually_ge_atTop 2
  have h2 := ((isLittleO_log_rpow_atTop hr0).const_mul_left Cvol).def one_pos
  have h3 := (tendsto_rpow_atTop hr1).eventually_ge_atTop 10
  filter_upwards [eventually_ge_atTop (2 : ℝ), h1, h2, h3] with L hL h1 h2 h3
  have hL0 : 0 < L := by linarith
  refine ⟨hL, h1, ?_, ?_⟩
  · rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _)] at h2
    exact (Real.le_norm_self _).trans h2
  · have e : L ^ (-0.01 : ℝ) = ((L ^ r) ^ 2)⁻¹ * (L ^ (0.01 - 2 * r))⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le, ← Real.rpow_neg hL0.le, ← Real.rpow_neg hL0.le,
        ← Real.rpow_add hL0]
      congr 1
      push_cast
      ring
    rw [e, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) h3) (by positivity)

/-- The heights of the parameters are at most `2 ℓ_in^{-2}`. -/
lemma eta_le {ℓ L : ℝ} (hL : 1 ≤ L) (hLℓ : L ≤ ℓ) {j : ℕ} (hj : j ≤ M8.jFin ℓ L) :
    M8.eta ℓ j ≤ 2 * L ^ (-2 : ℝ) := by
  have hL0 : 0 < L := by linarith
  have h2 : ℓ ^ (-2 : ℝ) ≤ L ^ (-2 : ℝ) := Real.rpow_le_rpow_of_nonpos hL0 hLℓ (by norm_num)
  have h10 : L ^ (-10 : ℝ) ≤ L ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have hpos : 0 ≤ L ^ (-2 : ℝ) := Real.rpow_nonneg hL0.le _
  cases j with
  | zero =>
    rw [M8.eta, pow_zero, one_mul]
    linarith
  | succ k =>
    have hk : k < M8.jFin ℓ L := by omega
    have h := Nat.notMem_of_lt_sInf hk
    have h' : M8.eta ℓ k < L ^ (-10 : ℝ) := not_le.1 h
    have e : M8.eta ℓ (k + 1) = 2 * M8.eta ℓ k := by
      rw [M8.eta, M8.eta, pow_succ]
      ring
    rw [e]
    linarith

end QD.Lib.M8Shared
