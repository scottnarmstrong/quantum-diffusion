module

public import QD.Proofs.M9CountstepClaim.MinMax
public import QD.Proofs.M9CountstepClaim.Average
public import QD.Defs.M8.Setup
public import QD.Lib.ImaginaryTools
public import Mathlib.Analysis.Matrix.Normed

/-!
# `M9CountstepClaim`, second case `M > Θ^{10^{-25}}` (proof of Proposition 14.1): the deterministic step

From the matrix `Y` of Lemma 14.8: a fixed fraction of the sites of the observation cube have `Tr Y_xx ≥ cM/2`
(Cauchy–Schwarz and the second estimate of (13.3)); some `N` of them have compression with off-diagonal Hilbert–Schmidt mass
`≤ M` (the random choice, `QD.M9CountstepClaim.exists_subset_offSum_le`); its trace is `≥ N cM/2` and the trace of its square is
`≤ (C_diag² + 1) N M`, so Cauchy–Schwarz (`QD.Lib.DiagonalCount.count_of_trace`) gives at least `k_* M` eigenvalues `≥ c/4`, and
the comparison `Y ⪯ L [Im G]_{QQ} + ε` carries them to the imaginary compression.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace QD.M9CountstepClaim

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A count carried along a comparison of forms on frames. -/
lemma count_transfer {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) {q : ℕ} (hq1 : 1 ≤ q) {θ t : ℝ}
    (hq : q ≤ eigCountAtLeast B θ)
    (h : ∀ V : Matrix ι (Fin q) ℂ, Vᴴ * V = 1 → (Vᴴ * B * V - (θ : ℂ) • 1).PosSemidef →
      (Vᴴ * A * V - (t : ℂ) • 1).PosSemidef) :
    q ≤ eigCountAtLeast A t := by
  obtain ⟨V, hV, hpos⟩ := isometry_of_count hB hq1 hq
  exact count_of_isometry hA V hV (h V hV hpos)

/-- `B ⪯ L A + ε` and `V^* B V ⪰ θ` give `V^* A V ⪰ t` when `tL ≤ θ - ε`. -/
lemma posSemidef_compare {q : ℕ} {A B : Matrix ι ι ℂ} (V : Matrix ι (Fin q) ℂ) (hV : Vᴴ * V = 1) {L ε θ t : ℝ}
    (hL : 0 < L) (h1 : ((L : ℂ) • A + (ε : ℂ) • 1 - B).PosSemidef) (h2 : (Vᴴ * B * V - (θ : ℂ) • 1).PosSemidef)
    (ht : t * L ≤ θ - ε) : (Vᴴ * A * V - (t : ℂ) • 1).PosSemidef := by
  have h3 := h1.conjTranspose_mul_mul_same V
  have h4 : (((θ - ε - t * L : ℝ) : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (Complex.zero_le_real.2 (by linarith))
  have h6 := ((h3.add h2).add h4).smul (a := ((L⁻¹ : ℝ) : ℂ)) (Complex.zero_le_real.2 (inv_nonneg.2 hL.le))
  convert h6 using 1
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hV]
  have hL0 : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hL.ne'
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  field_simp
  ring

/-- The squares of a column are bounded by the square of the operator norm. -/
lemma sum_sq_col_le (B : Matrix ι ι ℂ) (b : ι) : ∑ a, ‖B a b‖ ^ 2 ≤ matOpNorm B ^ 2 := by
  have h := (Matrix.toEuclideanCLM (𝕜 := ℂ) B).le_opNorm (WithLp.toLp 2 (Pi.single b 1))
  rw [Matrix.toEuclideanCLM_toLp, PiLp.toLp_single, PiLp.norm_single, norm_one, mul_one] at h
  have h2 : ‖WithLp.toLp 2 (B *ᵥ Pi.single b 1)‖ ^ 2 = ∑ a, ‖B a b‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [Matrix.mulVec_single]
  rw [← h2]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

end General

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The squared Hilbert–Schmidt norm of the block `(x, y)`. -/
noncomputable def blockHS (Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) : ℝ :=
  ∑ a, ∑ b, ‖Y (x, a) (y, b)‖ ^ 2

lemma blockHS_nonneg (Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) : 0 ≤ blockHS Y x y :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma blockHS_self_le {Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {x : Λ} {Cd : ℝ} (h : matOpNorm (block Y x x) ≤ Cd) :
    blockHS Y x x ≤ M * Cd ^ 2 := by
  have h0 : 0 ≤ matOpNorm (block Y x x) := norm_nonneg _
  unfold blockHS
  rw [Finset.sum_comm]
  calc ∑ b, ∑ a, ‖Y (x, a) (x, b)‖ ^ 2 ≤ ∑ _b : Fin M, Cd ^ 2 := Finset.sum_le_sum fun b _ =>
        (sum_sq_col_le (block Y x x) b).trans (pow_le_pow_left₀ h0 h 2)
    _ = M * Cd ^ 2 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma entry_eq_zero_left {Q : Finset (Fin 3 → ℤ)} {Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hY : orbProjSet M Q * Y * orbProjSet M Q = Y) {p q : Λ × Fin M} (hp : p.1.1 ∉ Q) : Y p q = 0 := by
  rw [← hY, orbProjSet, Matrix.mul_diagonal, Matrix.diagonal_mul, ite_eq_right_iff.2 (fun h => absurd h hp), zero_mul,
    zero_mul]

lemma trace_re_eq_sum_block (Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    Y.trace.re = ∑ x : Λ, (block Y x x).trace.re := by
  rw [Matrix.trace, Fintype.sum_prod_type, Complex.re_sum]
  rfl

lemma trace_compress_re (Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (A : Finset Λ) :
    (compress Y (orbitalsOf M A)).trace.re = ∑ x ∈ A, (block Y x x).trace.re := by
  rw [Matrix.trace, Complex.re_sum]
  change ∑ p : (orbitalsOf M A : Finset (Λ × Fin M)), (Y p.1 p.1).re = _
  rw [Finset.sum_coe_sort (orbitalsOf M A) (fun p => (Y p p).re), orbitalsOf, Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.trace, Complex.re_sum]
  rfl

lemma hs_compress (Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (A : Finset Λ) :
    ∑ p, ∑ q, ‖compress Y (orbitalsOf M A) p q‖ ^ 2 = ∑ x ∈ A, ∑ y ∈ A, blockHS Y x y := by
  change ∑ p : (orbitalsOf M A : Finset (Λ × Fin M)), ∑ q : (orbitalsOf M A : Finset (Λ × Fin M)),
    ‖Y p.1 q.1‖ ^ 2 = _
  rw [Finset.sum_coe_sort (orbitalsOf M A) (fun p => ∑ q : (orbitalsOf M A : Finset (Λ × Fin M)), ‖Y p q.1‖ ^ 2)]
  have h : ∀ p, ∑ q : (orbitalsOf M A : Finset (Λ × Fin M)), ‖Y p q.1‖ ^ 2 = ∑ q ∈ orbitalsOf M A, ‖Y p q‖ ^ 2 :=
    fun p => Finset.sum_coe_sort (orbitalsOf M A) (fun q => ‖Y p q‖ ^ 2)
  simp only [h]
  rw [orbitalsOf, Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Finset.sum_product]
  rw [Finset.sum_comm]
  rfl

lemma trace_mul_self_re_eq {ι : Type*} [Fintype ι] {Y : Matrix ι ι ℂ} (hY : Y.IsHermitian) :
    (Y * Y).trace.re = ∑ p, ∑ q, ‖Y p q‖ ^ 2 := by
  rw [Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hqp : Y q p = star (Y p q) := by
    conv_lhs => rw [← hY.eq]
    rfl
  rw [hqp, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

lemma trace_mul_self_re {Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hY : Y.IsHermitian) :
    (Y * Y).trace.re = ∑ x, ∑ y, blockHS Y x y := by
  rw [trace_mul_self_re_eq hY, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  rfl

lemma compress_orbProj_mul {Q : Finset (Fin 3 → ℤ)} {A : Finset Λ} (hA : ∀ x ∈ A, x.1 ∈ Q)
    (X : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    compress (orbProjSet M Q * X * orbProjSet M Q) (orbitalsOf M A) = compress X (orbitalsOf M A) := by
  ext p q
  have hp : p.1.1.1 ∈ Q := hA _ (Finset.mem_product.1 p.2).1
  have hq : q.1.1.1 ∈ Q := hA _ (Finset.mem_product.1 q.2).1
  simp [compress, rectBlock, orbProjSet, Matrix.diagonal_mul, Matrix.mul_diagonal, hp, hq]

lemma compress_orbProj {Q : Finset (Fin 3 → ℤ)} {A : Finset Λ} (hA : ∀ x ∈ A, x.1 ∈ Q) :
    compress (orbProjSet M Q) (orbitalsOf M A) = 1 := by
  ext p q
  have hp : p.1.1.1 ∈ Q := hA _ (Finset.mem_product.1 p.2).1
  simp only [compress, rectBlock, orbProjSet, Matrix.submatrix_apply, Matrix.diagonal_apply, Matrix.one_apply,
    Subtype.ext_iff, hp, ite_true]

/-- Many sites of the observation cube carry a trace `≥ aM/2` (Cauchy–Schwarz and the second estimate of (13.3)). -/
lemma exists_goodSites {Q : Finset (Fin 3 → ℤ)} {nb : ℕ} {Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {a C : ℝ}
    (hM : 1 ≤ M) (ha : 0 < a) (hC : 0 < C) (hs2 : 2 ≤ a ^ 2 * nb ^ 3 / (4 * C))
    (hQc : ((Finset.univ : Finset Λ).filter fun x => x.1 ∈ Q).card ≤ nb ^ 3)
    (hY : orbProjSet M Q * Y * orbProjSet M Q = Y) (hpsd : Y.PosSemidef)
    (htr : a * M * (nb : ℝ) ^ 3 ≤ Y.trace.re)
    (hsq : ∑ x ∈ Finset.univ.filter (fun x : Λ => x.1 ∈ Q), ((block Y x x).trace.re) ^ 2 ≤ C * (M : ℝ) ^ 2 * (nb : ℝ) ^ 3) :
    ∃ S : Finset Λ, (∀ x ∈ S, x.1 ∈ Q ∧ a * M / 2 ≤ (block Y x x).trace.re) ∧
      a ^ 2 * nb ^ 3 / (4 * C) ≤ S.card := by
  classical
  set Qs := (Finset.univ : Finset Λ).filter fun x => x.1 ∈ Q with hQs
  set T : Λ → ℝ := fun x => (block Y x x).trace.re with hT
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hT0 : ∀ x, 0 ≤ T x := by
    intro x
    change 0 ≤ (block Y x x).trace.re
    unfold Matrix.trace
    rw [Complex.re_sum]
    exact Finset.sum_nonneg fun i _ => (Complex.le_def.1 (hpsd.diag_nonneg (i := (x, i)))).1
  have hTQ : ∑ x ∈ Qs, T x = Y.trace.re := by
    rw [trace_re_eq_sum_block, hQs, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs with hx
    · rfl
    · symm
      change (block Y x x).trace.re = 0
      unfold Matrix.trace
      rw [Complex.re_sum]
      exact Finset.sum_eq_zero fun i _ => by
        change (Y (x, i) (x, i)).re = 0
        rw [entry_eq_zero_left hY (p := (x, i)) hx, Complex.zero_re]
  set S := Qs.filter fun x => a * M / 2 ≤ T x with hS
  have hSQ : S ⊆ Qs := Finset.filter_subset _ _
  have hbig : a * M * (nb : ℝ) ^ 3 / 2 ≤ ∑ x ∈ S, T x := by
    have hsplit := Finset.sum_filter_add_sum_filter_not Qs (fun x => a * M / 2 ≤ T x) T
    have hsmall : ∑ x ∈ Qs.filter (fun x => ¬ a * M / 2 ≤ T x), T x ≤ a * M / 2 * (nb : ℝ) ^ 3 := by
      calc ∑ x ∈ Qs.filter (fun x => ¬ a * M / 2 ≤ T x), T x
          ≤ ∑ _x ∈ Qs.filter (fun x => ¬ a * M / 2 ≤ T x), a * M / 2 :=
            Finset.sum_le_sum fun x hx => (not_le.1 (Finset.mem_filter.1 hx).2).le
        _ = a * M / 2 * (Qs.filter (fun x => ¬ a * M / 2 ≤ T x)).card := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ a * M / 2 * (nb : ℝ) ^ 3 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact_mod_cast (Finset.card_filter_le _ _).trans hQc
    rw [← hS] at hsplit
    linarith
  have hcs : (∑ x ∈ S, T x) ^ 2 ≤ S.card * ∑ x ∈ S, T x ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) T
    simpa using this
  have hsqS : ∑ x ∈ S, T x ^ 2 ≤ C * (M : ℝ) ^ 2 * (nb : ℝ) ^ 3 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hSQ fun x _ _ => sq_nonneg _).trans hsq
  set s₀ : ℝ := a ^ 2 * nb ^ 3 / (4 * C) with hs₀
  have hnb : (0 : ℝ) < (nb : ℝ) ^ 3 := by
    rcases Nat.eq_zero_or_pos nb with h | h
    · exfalso
      rw [hs₀, h] at hs2
      norm_num at hs2
    · positivity
  have hScard : s₀ ≤ S.card := by
    have h1 : (a * M * (nb : ℝ) ^ 3 / 2) ^ 2 ≤ S.card * (C * (M : ℝ) ^ 2 * (nb : ℝ) ^ 3) :=
      (pow_le_pow_left₀ (by positivity) hbig 2).trans (hcs.trans (mul_le_mul_of_nonneg_left hsqS (Nat.cast_nonneg _)))
    rw [hs₀, div_le_iff₀ (by positivity)]
    have h2 : (a ^ 2 * (nb : ℝ) ^ 3) * (C * (M : ℝ) ^ 2 * (nb : ℝ) ^ 3) ≤ (S.card * (4 * C)) * (C * (M : ℝ) ^ 2 * (nb : ℝ) ^ 3) := by
      nlinarith
    exact le_of_mul_le_mul_right h2 (by positivity)
  exact ⟨S, fun x hx => ⟨(Finset.mem_filter.1 (hSQ hx)).2, (Finset.mem_filter.1 hx).2⟩, hScard⟩

/-- Some `N` of the good sites have off-diagonal mass at most `M` (the random choice of the proof of
Proposition 14.1). -/
lemma exists_choice {S : Finset Λ} {N : ℕ} {Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {s₀ R : ℝ}
    (hN2 : 2 ≤ N) (hs0 : N ≤ s₀) (hs2 : 2 ≤ s₀) (hScard : s₀ ≤ S.card) (hR : 2 * N ^ 2 * R ≤ s₀ ^ 2 * M)
    (hYh : Y.IsHermitian) (hY2 : (Y * Y).trace.re ≤ R) :
    ∃ A ⊆ S, A.card = N ∧ ∑ x ∈ A, ∑ y ∈ A, blockHS Y x y ≤ ∑ x ∈ A, blockHS Y x x + M := by
  classical
  have hNS : N ≤ S.card := by exact_mod_cast (hs0.trans hScard)
  obtain ⟨A, hAS, hAN, hoff⟩ := exists_subset_offSum_le S (by omega) hNS (blockHS Y) (blockHS_nonneg Y)
  have hoffS : offSum S S (blockHS Y) ≤ R := by
    refine le_trans ?_ ((trace_mul_self_re hYh).symm.le.trans hY2)
    unfold offSum
    calc ∑ x ∈ S, ∑ y ∈ S, (if x ∈ S ∧ y ∈ S ∧ x ≠ y then blockHS Y x y else 0)
        ≤ ∑ x ∈ S, ∑ y ∈ S, blockHS Y x y := Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => by
          split_ifs
          · exact le_rfl
          · exact blockHS_nonneg Y x y
      _ ≤ ∑ x ∈ S, ∑ y, blockHS Y x y := Finset.sum_le_sum fun x _ =>
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun y _ _ => blockHS_nonneg Y x y
      _ ≤ ∑ x, ∑ y, blockHS Y x y := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun x _ _ =>
          Finset.sum_nonneg fun y _ => blockHS_nonneg Y x y
  have hs0pos : 0 < s₀ := by linarith
  have hoffA0 : 0 ≤ offSum S A (blockHS Y) := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => by
    split_ifs
    · exact blockHS_nonneg Y x y
    · exact le_rfl
  have hoffS0 : 0 ≤ offSum S S (blockHS Y) := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => by
    split_ifs
    · exact blockHS_nonneg Y x y
    · exact le_rfl
  have hoffA : offSum S A (blockHS Y) ≤ M := by
    have hSc : s₀ ≤ (S.card : ℝ) := hScard
    have hsS : s₀ ^ 2 / 2 ≤ (S.card : ℝ) * (S.card - 1) := by nlinarith
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    have h1 : (N : ℝ) * (N - 1) * offSum S S (blockHS Y) ≤ N ^ 2 * R := by
      have : (N : ℝ) * (N - 1) ≤ N ^ 2 := by nlinarith
      calc (N : ℝ) * (N - 1) * offSum S S (blockHS Y) ≤ N ^ 2 * offSum S S (blockHS Y) :=
            mul_le_mul_of_nonneg_right this hoffS0
        _ ≤ N ^ 2 * R := mul_le_mul_of_nonneg_left hoffS (sq_nonneg _)
    have h2 : s₀ ^ 2 / 2 * offSum S A (blockHS Y) ≤ s₀ ^ 2 / 2 * M := by
      calc s₀ ^ 2 / 2 * offSum S A (blockHS Y) ≤ (S.card : ℝ) * (S.card - 1) * offSum S A (blockHS Y) :=
            mul_le_mul_of_nonneg_right hsS hoffA0
        _ ≤ N * (N - 1) * offSum S S (blockHS Y) := hoff
        _ ≤ s₀ ^ 2 / 2 * M := by linarith
    exact le_of_mul_le_mul_left h2 (by positivity)
  have hoffEq : offSum S A (blockHS Y) = ∑ x ∈ A, ∑ y ∈ A, if x ≠ y then blockHS Y x y else 0 := by
    unfold offSum
    calc ∑ x ∈ S, ∑ y ∈ S, (if x ∈ A ∧ y ∈ A ∧ x ≠ y then blockHS Y x y else 0)
        = ∑ x ∈ A, ∑ y ∈ S, (if x ∈ A ∧ y ∈ A ∧ x ≠ y then blockHS Y x y else 0) :=
          (Finset.sum_subset hAS fun x _ hx => Finset.sum_eq_zero fun y _ =>
            ite_eq_right_iff.2 fun h => absurd h.1 hx).symm
      _ = ∑ x ∈ A, ∑ y ∈ A, (if x ∈ A ∧ y ∈ A ∧ x ≠ y then blockHS Y x y else 0) :=
          Finset.sum_congr rfl fun x _ => (Finset.sum_subset hAS fun y _ hy =>
            ite_eq_right_iff.2 fun h => absurd h.2.1 hy).symm
      _ = ∑ x ∈ A, ∑ y ∈ A, if x ≠ y then blockHS Y x y else 0 :=
          Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => by simp [hx, hy]
  have hsplit : ∑ x ∈ A, ∑ y ∈ A, blockHS Y x y = ∑ x ∈ A, blockHS Y x x + offSum S A (blockHS Y) := by
    rw [hoffEq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [← Finset.sum_filter, Finset.filter_ne, Finset.add_sum_erase A _ hx]
  refine ⟨A, hAS, hAN, ?_⟩
  rw [hsplit]
  linarith

/-- The count on the compression to `N` good sites (Cauchy–Schwarz, `QD.Lib.DiagonalCount.count_of_trace`). -/
lemma count_compress {A : Finset Λ} {N k : ℕ} {Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {a Cd : ℝ}
    (hM : 1 ≤ M) (ha : 0 < a) (hN1 : 1 ≤ N) (hNk : 16 * k * (Cd ^ 2 + 1) ≤ N * a ^ 2) (hpsd : Y.PosSemidef)
    (hAN : A.card = N) (hAT : ∀ x ∈ A, a * M / 2 ≤ (block Y x x).trace.re)
    (hdiag : ∀ x ∈ A, matOpNorm (block Y x x) ≤ Cd)
    (hhs : ∑ x ∈ A, ∑ y ∈ A, blockHS Y x y ≤ ∑ x ∈ A, blockHS Y x x + M) :
    k * M ≤ eigCountAtLeast (compress Y (orbitalsOf M A)) (a / 8) := by
  classical
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  set B := compress Y (orbitalsOf M A) with hB
  have hBpsd : B.PosSemidef := hpsd.submatrix _
  have htrB : N * a * M / 2 ≤ B.trace.re := by
    rw [hB, trace_compress_re]
    calc (N : ℝ) * a * M / 2 = ∑ _x ∈ A, a * M / 2 := by rw [Finset.sum_const, hAN, nsmul_eq_mul]; ring
      _ ≤ ∑ x ∈ A, (block Y x x).trace.re := Finset.sum_le_sum hAT
  have hhsB : ∑ p, ∑ q, ‖B p q‖ ^ 2 ≤ N * M * (Cd ^ 2 + 1) := by
    rw [hB, hs_compress]
    have hdiag' : ∑ x ∈ A, blockHS Y x x ≤ N * (M * Cd ^ 2) := by
      calc ∑ x ∈ A, blockHS Y x x ≤ ∑ _x ∈ A, (M : ℝ) * Cd ^ 2 :=
            Finset.sum_le_sum fun x hx => blockHS_self_le (hdiag x hx)
        _ = N * (M * Cd ^ 2) := by rw [Finset.sum_const, hAN, nsmul_eq_mul]
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    nlinarith
  have hcardB : Fintype.card (orbitalsOf M A : Finset (Λ × Fin M)) = N * M := by
    rw [Fintype.card_coe, orbitalsOf, Finset.card_product, hAN, Finset.card_univ, Fintype.card_fin]
  have hcnt := QD.Lib.DiagonalCount.count_of_trace hBpsd (δ := a / 8) (T := N * a * M / 2) (Q := N * M * (Cd ^ 2 + 1))
    (by positivity) htrB hhsB (by
      rw [hcardB]
      push_cast
      have hP : 0 < a * ((N : ℝ) * M) := mul_pos ha (mul_pos (by exact_mod_cast hN1) hM0)
      nlinarith)
  have hkM : ((k * M : ℕ) : ℝ) ≤ eigCountAtLeast B (a / 8) := by
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    have h1 : (16 * N * M * (Cd ^ 2 + 1)) * ((k : ℝ) * M) ≤ (16 * N * M * (Cd ^ 2 + 1)) * eigCountAtLeast B (a / 8) := by
      calc (16 * N * M * (Cd ^ 2 + 1)) * ((k : ℝ) * M) = (N * M) * (16 * k * (Cd ^ 2 + 1)) * M := by ring
        _ ≤ (N * M) * (N * a ^ 2) * M := by gcongr
        _ = 4 * (N * a * M / 2) ^ 2 := by ring
        _ ≤ 4 * (4 * (N * M * (Cd ^ 2 + 1)) * eigCountAtLeast B (a / 8)) := by linarith [hcnt]
        _ = (16 * N * M * (Cd ^ 2 + 1)) * eigCountAtLeast B (a / 8) := by ring
    push_cast
    exact le_of_mul_le_mul_left h1 (by positivity)
  exact_mod_cast hkM

/-- **The deterministic step of the second case** (proof of Proposition 14.1). -/
lemma large_core {Q : Finset (Fin 3 → ℤ)} {nb N k : ℕ} {Y G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {a C Cd L ε R : ℝ}
    (hM : 1 ≤ M) (ha : 0 < a) (hC : 0 < C) (hL : 0 < L) (hε : ε ≤ a / 16)
    (hN2 : 2 ≤ N) (hk : 1 ≤ k) (hNk : 16 * k * (Cd ^ 2 + 1) ≤ N * a ^ 2)
    (hs0 : N ≤ a ^ 2 * nb ^ 3 / (4 * C)) (hs2 : 2 ≤ a ^ 2 * nb ^ 3 / (4 * C))
    (hR : 2 * N ^ 2 * R ≤ (a ^ 2 * nb ^ 3 / (4 * C)) ^ 2 * M)
    (hQc : ((Finset.univ : Finset Λ).filter fun x => x.1 ∈ Q).card ≤ nb ^ 3)
    (hY : orbProjSet M Q * Y * orbProjSet M Q = Y) (hpsd : Y.PosSemidef)
    (hle : ((L : ℂ) • (orbProjSet M Q * matImPart G * orbProjSet M Q) + (ε : ℂ) • orbProjSet M Q - Y).PosSemidef)
    (htr : a * M * (nb : ℝ) ^ 3 ≤ Y.trace.re)
    (hsq : ∑ x ∈ Finset.univ.filter (fun x : Λ => x.1 ∈ Q), ((block Y x x).trace.re) ^ 2 ≤ C * (M : ℝ) ^ 2 * (nb : ℝ) ^ 3)
    (hY2 : (Y * Y).trace.re ≤ R) (hdiag : M8.BoxDiagBound Cd Q Y) :
    ∃ A : Finset Λ, A.card = N ∧ (∀ x ∈ A, x.1 ∈ Q) ∧
      k * M ≤ eigCountAtLeast (compress (matImPart G) (orbitalsOf M A)) (a / 16 / L) := by
  obtain ⟨S, hS, hScard⟩ := exists_goodSites hM ha hC hs2 hQc hY hpsd htr hsq
  obtain ⟨A, hAS, hAN, hhs⟩ := exists_choice hN2 hs0 hs2 hScard hR hpsd.1 hY2
  have hAQ : ∀ x ∈ A, x.1 ∈ Q := fun x hx => (hS x (hAS hx)).1
  have hkM := count_compress hM ha (by omega) hNk hpsd hAN (fun x hx => (hS x (hAS hx)).2)
    (fun x hx => hdiag x (hAQ x hx)) hhs
  have hq1 : 1 ≤ k * M := Nat.mul_pos (by omega) (by omega)
  have hcomp : ((L : ℂ) • compress (matImPart G) (orbitalsOf M A) + (ε : ℂ) • 1 - compress Y (orbitalsOf M A)).PosSemidef := by
    set I : Finset (Λ × Fin M) := orbitalsOf M A with hI
    have h := hle.submatrix (Subtype.val : I → Λ × Fin M)
    rw [Matrix.submatrix_sub, Matrix.submatrix_add, Matrix.submatrix_smul, Matrix.submatrix_smul] at h
    change ((L : ℂ) • compress (orbProjSet M Q * matImPart G * orbProjSet M Q) (orbitalsOf M A) +
      (ε : ℂ) • compress (orbProjSet M Q) (orbitalsOf M A) - compress Y (orbitalsOf M A)).PosSemidef at h
    rwa [compress_orbProj_mul hAQ, compress_orbProj hAQ] at h
  refine ⟨A, hAN, hAQ, count_transfer ((QD.Lib.ImaginaryTools.isHermitian_matImPart G).submatrix _) (hpsd.submatrix _).1 hq1
    (θ := a / 8) hkM fun V hV h2 => posSemidef_compare V hV hL hcomp h2 ?_⟩
  rw [div_mul_cancel₀ _ hL.ne']
  linarith

end QD.M9CountstepClaim
