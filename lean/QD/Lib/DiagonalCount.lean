module

public import QD.Defs.M5.Graphs
public import QD.Defs.Model.Lattice
public import QD.Lib.SchattenNorm
public import QD.Lib.Shells
public import QD.Lib.SmoothBoxes
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Library: many large eigenvalues from a trace and a Hilbert–Schmidt bound (proof of Lemma 10.11)

"Eigenvalues below a sufficiently small fixed `δ` contribute at most half the trace lower bound. By Cauchy–Schwarz, the number
of the remaining eigenvalues is at least `(cMl³)²/(CMl⁵)`."
* `count_of_trace`: for `A ⪰ 0` with `Tr A ≥ T > 0`, `∑ |A_{pq}|² ≤ Q` and `δ · card ≤ T/2`, at least `T²/(4Q)` eigenvalues
  are `≥ δ`; `le_eigDesc_of_count` turns a count into a lower bound on `λ_q` (moved unchanged from
  `QD.Proofs.M9Directions.Linear`).
* `hs_le_of_loewner`, `hs_imPart_le`: `0 ⪯ A ⪯ 3B` gives `‖A‖²_HS ≤ 9‖B‖²_HS`; taking the imaginary part does not increase the
  Hilbert–Schmidt norm.
* `isLocalRegion_cube`: a cube of side `l ≥ 5` inside a cube of side `n ≥ l`, containing every site of the big cube within two
  nearest-neighbour steps of `x` ("shifting the cube inwards at a face", proof of Lemma 10.11), is a local region for `x`.
* `sum_inv_supDist_le`: `∑_{y ∈ T} (1 + |x - y|_∞)⁻¹ ≤ (2R + 1)³ + |T|/(R + 1)`.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace QD.Lib.DiagonalCount

section Eigen

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The number of eigenvalues `≥ t` over the index type is at most `eigCountAtLeast`. -/
lemma card_filter_le_eigCountAtLeast {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (t : ℝ) :
    (Finset.univ.filter fun i => t ≤ hA.eigenvalues i).card ≤ eigCountAtLeast A t := by
  classical
  unfold eigCountAtLeast
  set e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)) with he
  refine Finset.card_le_card_of_injOn (fun i => (e.symm i).1) ?_ ?_
  · intro i hi
    rw [Finset.mem_coe, Finset.mem_filter] at hi
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    refine ⟨(e.symm i).2, ?_⟩
    rw [eigDesc, dite_eq_left ⟨hA, Nat.le_add_left 1 _, (e.symm i).2⟩]
    exact hi.2
  · intro i _ j _ hij
    exact e.symm.injective (Fin.ext hij)

/-- If at least `q ≥ 1` eigenvalues are `≥ t`, then the `q`-th largest is. -/
lemma le_eigDesc_of_count {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {t : ℝ} {q : ℕ}
    (hq : 1 ≤ q) (h : q ≤ eigCountAtLeast A t) : q ≤ Fintype.card ι ∧ t ≤ eigDesc A q := by
  classical
  unfold eigCountAtLeast at h
  have hqn : q ≤ Fintype.card ι := h.trans ((Finset.card_filter_le _ _).trans (Finset.card_range _).le)
  have hval : ∀ j (hj : j < Fintype.card ι), eigDesc A (j + 1) = hA.eigenvalues₀ ⟨j, hj⟩ := fun j hj => by
    rw [eigDesc, dite_eq_left ⟨hA, by omega, by omega⟩]
    rfl
  have hlast := hval (q - 1) (by omega)
  rw [Nat.sub_add_cancel hq] at hlast
  refine ⟨hqn, le_of_not_gt fun hlt => ?_⟩
  have hsub : (Finset.range (Fintype.card ι)).filter (fun j => t ≤ eigDesc A (j + 1)) ⊆ Finset.range (q - 1) := by
    intro j hj
    rw [Finset.mem_filter, Finset.mem_range] at hj
    refine Finset.mem_range.2 (lt_of_not_ge fun hqj => ?_)
    have hmono : hA.eigenvalues₀ ⟨j, hj.1⟩ ≤ hA.eigenvalues₀ ⟨q - 1, by omega⟩ :=
      hA.eigenvalues₀_antitone (Fin.mk_le_mk.2 hqj)
    rw [← hval j hj.1, ← hlast] at hmono
    exact absurd (hj.2.trans hmono) (not_le_of_gt hlt)
  have := h.trans ((Finset.card_le_card hsub).trans (Finset.card_range _).le)
  omega

/-- `∑ λᵢ² = ∑ |A_{pq}|²` for Hermitian `A`. -/
lemma sum_sq_eigenvalues {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    ∑ i, hA.eigenvalues i ^ 2 = ∑ p, ∑ q, ‖A p q‖ ^ 2 := by
  set U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ) with hU
  set D : Matrix ι ι ℂ := Matrix.diagonal fun i => (hA.eigenvalues i : ℂ) with hD
  have hA' : A = U * D * Uᴴ := QD.Lib.SchattenNorm.eq_eigenvectorUnitary_mul hA
  have hUU : Uᴴ * U = 1 := QD.Lib.SchattenNorm.eigenvectorUnitary_star_mul_self hA
  have h1 : (A * A).trace = (D * D).trace := by
    conv_lhs => rw [hA']
    rw [show U * D * Uᴴ * (U * D * Uᴴ) = U * (D * D * Uᴴ) by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ U, hUU, Matrix.one_mul]]
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc, hUU, Matrix.mul_one]
  have h2 : (D * D).trace = ((∑ i, hA.eigenvalues i ^ 2 : ℝ) : ℂ) := by
    rw [hD, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    push_cast
    simp [sq]
  have h3 : (A * A).trace = ((∑ p, ∑ q, ‖A p q‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.trace]
    push_cast
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hqp : A q p = star (A p q) := by
      conv_lhs => rw [← hA.eq]
      rfl
    rw [hqp, Complex.star_def, Complex.mul_conj']
  exact_mod_cast h2.symm.trans (h1.symm.trans h3)

/-- **The count** (proof of Lemma 10.11): for `A ⪰ 0` with `Tr A ≥ T > 0`, `∑ |A_{pq}|² ≤ Q` and `0 ≤ δ`,
`δ · card ≤ T/2`, the
number `N` of eigenvalues `≥ δ` satisfies `T² ≤ 4 Q N`. -/
lemma count_of_trace {A : Matrix ι ι ℂ} (hA : A.PosSemidef) {δ T Q : ℝ} (hδ0 : 0 ≤ δ) (hT : T ≤ A.trace.re)
    (hQ : ∑ p, ∑ q, ‖A p q‖ ^ 2 ≤ Q) (hδ : δ * Fintype.card ι ≤ T / 2) : T ^ 2 ≤ 4 * Q * eigCountAtLeast A δ := by
  classical
  set l := hA.1.eigenvalues with hl
  have hl0 : ∀ i, 0 ≤ l i := hA.eigenvalues_nonneg
  have htr : A.trace.re = ∑ i, l i := by
    rw [hA.1.trace_eq_sum_eigenvalues, Complex.re_sum]
    rfl
  set B := Finset.univ.filter fun i => δ ≤ l i with hB
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => δ ≤ l i) l
  have hsmall : ∑ i ∈ Finset.univ.filter (fun i => ¬ δ ≤ l i), l i ≤ T / 2 := by
    refine le_trans ?_ hδ
    calc ∑ i ∈ Finset.univ.filter (fun i => ¬ δ ≤ l i), l i ≤ ∑ i ∈ Finset.univ.filter (fun i => ¬ δ ≤ l i), δ :=
          Finset.sum_le_sum fun i hi => (not_le.1 (Finset.mem_filter.1 hi).2).le
      _ = δ * (Finset.univ.filter (fun i => ¬ δ ≤ l i)).card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ δ * Fintype.card ι := by
          refine mul_le_mul_of_nonneg_left ?_ hδ0
          exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_univ).le
  have hbig : T / 2 ≤ ∑ i ∈ B, l i := by linarith
  have hcs : (∑ i ∈ B, l i) ^ 2 ≤ B.card * ∑ i ∈ B, l i ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq B (fun _ => (1 : ℝ)) l
    simpa using this
  have hsq : ∑ i ∈ B, l i ^ 2 ≤ Q := by
    refine le_trans ?_ ((sum_sq_eigenvalues hA.1).le.trans hQ)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ => sq_nonneg _
  have hcard : (B.card : ℝ) ≤ eigCountAtLeast A δ := by exact_mod_cast card_filter_le_eigCountAtLeast hA.1 δ
  have hT0 : 0 ≤ T / 2 := le_trans (mul_nonneg hδ0 (Nat.cast_nonneg _)) hδ
  have hQ0 : 0 ≤ Q := le_trans (Finset.sum_nonneg fun i _ => sq_nonneg _) hsq
  have h1 : (T / 2) ^ 2 ≤ (∑ i ∈ B, l i) ^ 2 := pow_le_pow_left₀ hT0 hbig 2
  have h2 : (B.card : ℝ) * ∑ i ∈ B, l i ^ 2 ≤ eigCountAtLeast A δ * Q :=
    mul_le_mul hcard hsq (Finset.sum_nonneg fun i _ => sq_nonneg _) (Nat.cast_nonneg _)
  nlinarith

end Eigen

section HS

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- Taking the imaginary part does not increase the Hilbert–Schmidt norm. -/
lemma hs_imPart_le (Y : Matrix ι ι ℂ) : ∑ p, ∑ q, ‖matImPart Y p q‖ ^ 2 ≤ ∑ p, ∑ q, ‖Y p q‖ ^ 2 := by
  have h : ∀ p q, ‖matImPart Y p q‖ ^ 2 ≤ (‖Y p q‖ ^ 2 + ‖Y q p‖ ^ 2) / 2 := by
    intro p q
    have e : matImPart Y p q = (2 * Complex.I)⁻¹ * (Y p q - star (Y q p)) := by
      simp [matImPart, Matrix.conjTranspose_apply]
    rw [e, norm_mul, norm_inv, norm_mul, Complex.norm_I, Complex.norm_two, mul_one]
    have h1 : ‖Y p q - star (Y q p)‖ ≤ ‖Y p q‖ + ‖Y q p‖ :=
      (norm_sub_le _ _).trans (by rw [norm_star])
    have h0 := norm_nonneg (Y p q - star (Y q p))
    have h1' := pow_le_pow_left₀ h0 h1 2
    rw [mul_pow]
    nlinarith [sq_nonneg (‖Y p q‖ - ‖Y q p‖)]
  calc ∑ p, ∑ q, ‖matImPart Y p q‖ ^ 2 ≤ ∑ p, ∑ q, (‖Y p q‖ ^ 2 + ‖Y q p‖ ^ 2) / 2 :=
        Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => h p q
    _ = ∑ p, ∑ q, ‖Y p q‖ ^ 2 := by
        simp only [add_div, Finset.sum_add_distrib]
        rw [Finset.sum_comm (f := fun p q => ‖Y q p‖ ^ 2 / 2)]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun q _ => by ring

/-- `0 ⪯ A ⪯ 3B` gives `‖A‖²_HS ≤ 9 ‖B‖²_HS`. -/
lemma hs_le_of_loewner {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (h : ((3 : ℂ) • B - A).PosSemidef) :
    ∑ p, ∑ q, ‖A p q‖ ^ 2 ≤ 9 * ∑ p, ∑ q, ‖B p q‖ ^ 2 := by
  have hs := QD.Lib.SchattenNorm.schattenNorm_le_of_posSemidef_sub two_pos hA h
  rw [QD.Lib.SchattenNorm.schattenNorm_two_eq_hsNorm, QD.Lib.SchattenNorm.schattenNorm_two_eq_hsNorm] at hs
  unfold hsNorm at hs
  have e : ∑ p, ∑ q, ‖((3 : ℂ) • B) p q‖ ^ 2 = 9 * ∑ p, ∑ q, ‖B p q‖ ^ 2 := by
    simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]
    norm_num
  rw [e] at hs
  have h0 : 0 ≤ ∑ p, ∑ q, ‖A p q‖ ^ 2 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact (Real.sqrt_le_sqrt_iff (by positivity)).1 hs

end HS

section Geometry


/-- A cube of side `l ≥ 5` in the cube of side `n ≥ l`, shifted inwards at the faces, is a local region for `x`
(proof of Lemma 10.11). -/
lemma isLocalRegion_cube {o x : Fin 3 → ℤ} {n l : ℕ} (hl : 5 ≤ l) (hln : l ≤ n) (hx : x ∈ cube o n) :
    ∃ a : Fin 3 → ℤ, M5.IsLocalRegion (cube o n) x (cube a l) := by
  set a : Fin 3 → ℤ := fun i => max (o i) (min (x i - 3) (o i + n - l)) with ha
  have hxi := (QD.Lib.Smooth.mem_cube_iff).1 hx
  have hsub : cube a l ⊆ cube o n := by
    intro y hy
    rw [QD.Lib.Smooth.mem_cube_iff] at hy ⊢
    intro i
    have h1 := hy i
    have h2 : o i ≤ a i := le_max_left _ _
    have h3 : a i ≤ o i + n - l := max_le (by omega) (min_le_right _ _)
    omega
  refine ⟨a, hx, hsub, ?_, 0, fun _ => a, fun _ => l, fun _ => ⟨(by omega : 4 ≤ l), hsub⟩, ?_, fun i => i.elim0⟩
  · intro y hy hxy
    have hc : ∀ i, |x i - y i| ≤ 2 := by
      intro i
      have h := Finset.single_le_sum (f := fun j => |(x - y) j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
      unfold Site.norm1 at hxy
      exact h.trans hxy
    have hyi := (QD.Lib.Smooth.mem_cube_iff).1 hy
    rw [QD.Lib.Smooth.mem_cube_iff]
    intro i
    have h1 := abs_le.1 (hc i)
    have h2 := hyi i
    have h3 := hxi i
    simp only [ha]
    constructor
    · rcases le_total (x i - 3) (o i + n - l) with h | h
      · rw [min_eq_left h]
        rcases le_total (o i) (x i - 3) with h' | h'
        · rw [max_eq_right h']; omega
        · rw [max_eq_left h']; omega
      · rw [min_eq_right h]
        rcases le_total (o i) (o i + n - l) with h' | h'
        · rw [max_eq_right h']; omega
        · rw [max_eq_left h']; omega
    · rcases le_total (x i - 3) (o i + n - l) with h | h
      · rw [min_eq_left h]
        rcases le_total (o i) (x i - 3) with h' | h'
        · rw [max_eq_right h']; omega
        · rw [max_eq_left h']; omega
      · rw [min_eq_right h]
        rcases le_total (o i) (o i + n - l) with h' | h'
        · rw [max_eq_right h']; omega
        · rw [max_eq_left h']; omega
  · ext y
    simp

/-- `∑_{y ∈ T} (1 + |x - y|_∞)⁻¹ ≤ (2R + 1)³ + |T|/(R + 1)`. -/
lemma sum_inv_supDist_le (T : Finset (Fin 3 → ℤ)) (x : Fin 3 → ℤ) (R : ℕ) :
    ∑ y ∈ T, (1 + (supDist x y : ℝ))⁻¹ ≤ (2 * R + 1) ^ 3 + T.card / (R + 1) := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not T (fun y : Fin 3 → ℤ => supDist y x ≤ R)]
  refine add_le_add ?_ ?_
  · calc ∑ y ∈ T.filter (fun y => supDist y x ≤ R), (1 + (supDist x y : ℝ))⁻¹
          ≤ ∑ y ∈ T.filter (fun y => supDist y x ≤ R), (1 : ℝ) :=
            Finset.sum_le_sum fun y _ => inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg (supDist x y) : (0:ℝ) ≤ _)])
      _ = (T.filter (fun y => supDist y x ≤ R)).card := by rw [Finset.sum_const, nsmul_one]
      _ ≤ (2 * R + 1) ^ 3 := by
          have hs : T.filter (fun y => supDist y x ≤ R) ⊆ box (x - fun _ => (R : ℤ)) (x + fun _ => (R : ℤ)) :=
            fun y hy => (QD.Lib.Shells.mem_box_radius y x R).2 (Finset.mem_filter.1 hy).2
          have := (Finset.card_le_card hs).trans_eq (QD.Lib.Shells.card_box_radius x R)
          exact_mod_cast this
  · have hsym : ∀ y, supDist x y = supDist y x := fun y => by
      unfold supDist
      congr 1
      ext i
      rw [← Int.natAbs_neg, neg_sub]
    calc ∑ y ∈ T.filter (fun y => ¬ supDist y x ≤ R), (1 + (supDist x y : ℝ))⁻¹
          ≤ ∑ y ∈ T.filter (fun y => ¬ supDist y x ≤ R), ((R : ℝ) + 1)⁻¹ := by
            refine Finset.sum_le_sum fun y hy => ?_
            have h := not_le.1 (Finset.mem_filter.1 hy).2
            rw [hsym]
            have : (R : ℝ) + 1 ≤ 1 + supDist y x := by
              have : (R : ℝ) + 1 ≤ supDist y x := by exact_mod_cast h
              linarith
            exact inv_anti₀ (by positivity) this
      _ = (T.filter (fun y => ¬ supDist y x ≤ R)).card / ((R : ℝ) + 1) := by
            rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
      _ ≤ T.card / (R + 1) := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            exact_mod_cast Finset.card_filter_le T (fun y : Fin 3 → ℤ => ¬ supDist y x ≤ R)

end Geometry

end QD.Lib.DiagonalCount
