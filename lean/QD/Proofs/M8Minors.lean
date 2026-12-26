module

public import QD.Statements.M8.M8Minors
public import QD.Statements.M5.Multiaffine
public import QD.Statements.M5.M5FreshClaim
public import QD.Statements.M8.M8MaxminorClaim
public import QD.Proofs.M8Minors.Block
public import QD.Proofs.M8Minors.Prob
public import QD.Proofs.M8Minors.Count

/-!
# Proof of Lemma 13.11 (minors of the resolvent on good pairs)

 .

Plan, following the paper.

* Step 1 (proof of Lemma 13.11), `Ĝ = (H - E - iη - i(k⁻² - η) P_{Ω₀})⁻¹` (`shiftMat`), `Ω₀` the orbitals of the enlarged regions.
  Jacobi's identity (`norm_det_compl`) writes the minors of `G`, `Ĝ` through complementary minors of the inverse matrices; the full
  determinant only increases under the shift (`norm_det_le_shift`, from the accretivity bound of Proposition 9.5); the
  complementary minor is multiaffine in the real diagonal entries on `Ω₀` (`M5FreshClaim`), which are independent Gaussians given
  all other noise variables; (9.12) with `a = 0.99` and Markov's inequality (`minor_tail`). Union bound over `m`, the
  cell pairs and the coordinate sets (`count_le`), with `|Ω₀| ≤ C m M k^{3.06}` (`moment_le`).
* Step 2 (proof of Lemma 13.11), deterministic (`exists_large_minor`): the compression of `Ĝ` to `Ω₀` has norm at most `k²`; on the
  rows of one region `Ĝ` differs from the isolated resolvent by at most `k⁻³⁸` (the row equation); each isolated block has
  `m_rows` singular values at least `ck`, and two applications of `M8MaxminorClaim` select an `m_rows × m_rows` submatrix bounded
  below by `k⁻⁴`; the assembled submatrix is bounded below by `k⁻⁴/2`.

The inputs `c_tr`, `C_tr` of the statement play no role; `c_dens⁰ = 1`, `C = 2`, `C_D = 2 (D + 10)`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ENNReal ComplexOrder
open QD.Lib.M6Path (input isHermitian_input)
open QD.Lib.CountCells (countCell_subset_countCube)

namespace QD.M8Minors

open QD.Lib (card_orientedBox_le)

/-- The orbitals of the enlarged regions of `m` pairs of cells: the shifted set `Ω₀`. -/
noncomputable def shiftSet {m n : ℕ} (Λ : Finset (Fin 3 → ℤ)) (M : ℕ) (corner ε : Fin 3 → ℤ) (Θ : ℝ)
    (pr : Fin m → (Fin 3 → Fin n) × (Fin 3 → Fin n)) : Finset (Λ × Fin M) :=
  open Classical in
  Finset.univ.filter fun p => ∃ j, p.1 ∈ M8.regionPlus (M8.pairRegion Λ
    (M8.countCell corner ε Θ fun i => ((pr j).1 i).val) (M8.countCell corner ε Θ fun i => ((pr j).2 i).val)
    (M8.cellSide Θ))

lemma card_shiftSet_le {m n : ℕ} (Λ : Finset (Fin 3 → ℤ)) (M : ℕ) {corner ε : Fin 3 → ℤ}
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (Θ : ℝ) (hk : 2 ≤ M8.cellSide Θ)
    (pr : Fin m → (Fin 3 → Fin n) × (Fin 3 → Fin n)) :
    ((shiftSet Λ M corner ε Θ pr).card : ℝ) ≤ 1024 * M * m * (M8.cellSide Θ : ℝ) ^ (3.06 : ℝ) := by
  classical
  set R : Fin m → Finset Λ := fun j => M8.regionPlus (M8.pairRegion Λ
    (M8.countCell corner ε Θ fun i => ((pr j).1 i).val) (M8.countCell corner ε Θ fun i => ((pr j).2 i).val)
    (M8.cellSide Θ)) with hR
  have h1 : shiftSet Λ M corner ε Θ pr ⊆ (Finset.univ.biUnion R) ×ˢ (Finset.univ : Finset (Fin M)) := by
    intro p hp
    obtain ⟨j, hj⟩ := (Finset.mem_filter.1 hp).2
    exact Finset.mem_product.2 ⟨Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hj⟩, Finset.mem_univ _⟩
  have h2 : (shiftSet Λ M corner ε Θ pr).card ≤ (∑ j, (R j).card) * M := by
    refine (Finset.card_le_card h1).trans ?_
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ Finset.card_biUnion_le
  have h3 : ∑ j, ((R j).card : ℝ) ≤ m * (1024 * (M8.cellSide Θ : ℝ) ^ (3.06 : ℝ)) := by
    refine (Finset.sum_le_sum fun j _ => card_regionPlus_le hε Θ _ _ hk).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc ((shiftSet Λ M corner ε Θ pr).card : ℝ) ≤ (∑ j, ((R j).card : ℝ)) * M := by exact_mod_cast h2
    _ ≤ m * (1024 * (M8.cellSide Θ : ℝ) ^ (3.06 : ℝ)) * M := mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg _)
    _ = _ := by ring

/-- **Lemma 13.11**. -/
theorem proof : QD.Multiaffine.Stmt → QD.M5FreshClaim.Stmt → QD.M8MaxminorClaim.Stmt → QD.M8Minors.Stmt := by
  intro hMA hF hMM cstar hc0 _ a b _ _ _ _ _ _ _
  obtain ⟨_, _, hmom, -, -⟩ := id hMA
  obtain ⟨Ca, hCa, hmom⟩ := hmom (99 / 100) (by norm_num) (by norm_num)
  refine ⟨1, one_pos, fun cdens _ _ cloc hcloc Cη _ => ⟨2, two_pos, fun D hD => ⟨2 * (D + 10), by linarith, 1, ?_⟩⟩⟩
  obtain ⟨Θ₀, hΘ₀⟩ := Filter.eventually_atTop.1 (eventually_large (Ca := Ca) hcloc)
  refine ⟨Θ₀, fun M hM Θ hΘ η hrange E _ n Λ _ corner ε hε hsubΛ c hc hdeg Ω mΩ P ℱ W hW => ?_⟩
  intro S H G k ncell cell IsCellIdx
  classical
  have hL := hΘ₀ Θ hΘ
  obtain ⟨hk2, -, hk2', hk4, hmC, hmR, hr1⟩ := sizes hL.ge
  have hM1 : 1 ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM1
  have h0Θ : (0 : ℝ) < Θ := by linarith [hL.ge]
  have h1Θ : (1 : ℝ) ≤ Θ := by linarith [hL.ge]
  have hη : 0 < η := lt_of_lt_of_le (Real.exp_pos _) hrange.2.1
  have hk1 : 1 ≤ k := le_trans one_le_two hk2
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hkΘ : (k : ℝ) ≤ Θ := by
    refine le_trans ?_ hk4
    exact le_self_pow₀ (by exact_mod_cast hk1) (by norm_num)
  have hkpow : (k : ℝ) ^ (-2 : ℝ) = ((k : ℝ) ^ 2)⁻¹ := by rw [Real.rpow_neg hk0.le, Real.rpow_two]
  have hηk : η ≤ (k : ℝ) ^ (-2 : ℝ) := by
    refine hrange.2.2.trans ?_
    rw [hkpow, Real.rpow_neg h0Θ.le, Real.rpow_two]
    exact inv_anti₀ (pow_pos hk0 2) (pow_le_pow_left₀ hk0.le hkΘ 2)
  set v := (k : ℝ) ^ (-2 : ℝ) - η with hv
  have hv0 : 0 ≤ v := sub_nonneg.2 hηk
  have hvk : v ≤ ((k : ℝ) ^ 2)⁻¹ := by
    rw [← hkpow, hv]
    linarith
  set z : ℂ := (E : ℂ) + Complex.I * (η : ℂ) with hz
  have hzim : 0 < z.im := by simpa [hz] using hη
  have hSdiag : ∀ x : Λ, 1 / 2 ≤ S x x :=
    QD.Lib.Walk.half_le_walkMatrix_diag (fun x j => hc0.le.trans (hc x j)) hdeg
  set r := M8.mRows Θ with hr
  set T : ℕ → ℝ := fun m => 2 * (D + 10) * (Θ + m * Θ ^ (0.28 : ℝ)) with hT
  -- the choices
  set O := {p : Λ × Fin M // p.1.1 ∈ M8.countCube corner ε Θ} with hO
  let I : ℕ → Type := fun m =>
    (Fin m → (Fin 3 → Fin ncell) × (Fin 3 → Fin ncell)) × (Fin m × Fin r ↪ O) × (Fin m × Fin r ↪ O)
  let emb : (m : ℕ) → (Fin m × Fin r ↪ O) → (Fin m × Fin r ↪ Λ × Fin M) := fun m f =>
    f.trans (Function.Embedding.subtype _)
  have hcompl : ∀ (m : ℕ) (f : Fin m × Fin r ↪ O),
      ∃ q : Fin (Fintype.card (Λ × Fin M) - Fintype.card (Fin m × Fin r)) ↪ Λ × Fin M,
        ∀ x j, emb m f x ≠ q j := fun m f => exists_compl_emb _ (emb m f).injective
  choose compl hcomp using hcompl
  set Tset : (m : ℕ) → I m → Set (CubeDirection Λ M → ℝ) := fun m d =>
    {g | Real.exp (T m) *
        ‖((input S g - z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)).submatrix (compl m d.2.2)
          (compl m d.2.1)).det‖ <
      ‖((input S g - z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) -
        (Complex.I * (v : ℂ)) • Matrix.diagonal fun p => if p ∈ shiftSet Λ M corner ε Θ d.1 then (1 : ℂ) else 0).submatrix
          (compl m d.2.2) (compl m d.2.1)).det‖} with hTset
  -- the probability of one choice
  have hone : ∀ m (d : I m), Measure.pi (fun _ : CubeDirection Λ M => gaussianReal 0 1) (Tset m d) ≤
      ENNReal.ofReal (Real.exp (-(99 / 100 * T m) + m * Θ ^ (0.28 : ℝ))) := by
    intro m d
    refine (minor_tail S hF hmom hM1 hSdiag _ _ _ hzim hv0 (T m)).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_left
      (moment_le hL hCa.le hM1 hrange.1 hv0 hvk (card_shiftSet_le Λ M hε Θ hk2 d.1)) (Real.exp_nonneg _)
  -- the number of choices
  have hncell : (ncell : ℝ) ≤ Θ ^ 2 := by
    have h1 : (ncell : ℝ) ≤ Θ ^ (1.05 : ℝ) / k := Nat.floor_le (div_nonneg (Real.rpow_nonneg h0Θ.le _) hk0.le)
    refine h1.trans ((div_le_self (Real.rpow_nonneg h0Θ.le _) (by exact_mod_cast hk1)).trans ?_)
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le h1Θ (by norm_num)
  have hOcard : (Fintype.card O : ℝ) ≤ Θ ^ 4 := by
    have h1 : Fintype.card O ≤ M * (k * ncell) ^ 3 :=
      (card_orbIn_le _).trans (Nat.mul_le_mul_left M (card_orientedBox_le _ _ _ _))
    have h2 : ((k * ncell : ℕ) : ℝ) ≤ Θ ^ (1.05 : ℝ) := by
      have h3 : (ncell : ℝ) ≤ Θ ^ (1.05 : ℝ) / k := Nat.floor_le (div_nonneg (Real.rpow_nonneg h0Θ.le _) hk0.le)
      rw [le_div_iff₀ hk0, mul_comm] at h3
      exact_mod_cast h3
    calc (Fintype.card O : ℝ) ≤ M * ((k * ncell : ℕ) : ℝ) ^ 3 := by exact_mod_cast h1
      _ ≤ Θ ^ (0.001 : ℝ) * (Θ ^ (1.05 : ℝ)) ^ 3 :=
        mul_le_mul hrange.1 (pow_le_pow_left₀ (Nat.cast_nonneg _) h2 3) (by positivity)
          (Real.rpow_nonneg h0Θ.le _)
      _ = Θ ^ (3.151 : ℝ) := by
        rw [← Real.rpow_mul_natCast h0Θ.le, ← Real.rpow_add h0Θ]
        norm_num
      _ ≤ Θ ^ ((4 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le h1Θ (by norm_num)
      _ = Θ ^ 4 := Real.rpow_natCast _ _
  have hIcard : ∀ m ≤ M8.mCells Θ, (Fintype.card (I m) : ℝ) ≤ Real.exp Θ := by
    intro m hm
    have h1 : Fintype.card (I m) ≤ (ncell ^ 3 * ncell ^ 3) ^ m *
        (Fintype.card O ^ (m * r) * Fintype.card O ^ (m * r)) := by
      have h2 : Fintype.card (Fin m × Fin r ↪ O) ≤ Fintype.card O ^ (m * r) := by
        refine (Fintype.card_le_of_injective (β := Fin m × Fin r → O) DFunLike.coe DFunLike.coe_injective).trans_eq ?_
        rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      simp only [I, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul h2 h2)
    exact le_trans (by exact_mod_cast h1) (count_le hL hm hncell hOcard)
  -- the union bound
  set X : Ω → CubeDirection Λ M → ℝ := fun ω ι => W ι.toLattice 1 ω with hX
  obtain ⟨hXm, hlaw⟩ := map_noise (Λ := Λ) hW
  have hunion : Measure.pi (fun _ : CubeDirection Λ M => gaussianReal 0 1)
      (⋃ m ∈ Finset.Icc 1 (M8.mCells Θ), ⋃ d : I m, Tset m d) ≤ ENNReal.ofReal (Real.exp (-((D + 5) * Θ))) := by
    have h1 : ∀ m ∈ Finset.Icc 1 (M8.mCells Θ),
        Measure.pi (fun _ : CubeDirection Λ M => gaussianReal 0 1) (⋃ d : I m, Tset m d) ≤
          ENNReal.ofReal (Real.exp (-((D + 6) * Θ))) := by
      intro m hm
      refine (measure_iUnion_fintype_le _ _).trans ?_
      refine (Finset.sum_le_sum fun d _ => hone m d).trans ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      refine (mul_le_mul_of_nonneg_right (hIcard m (Finset.mem_Icc.1 hm).2) (Real.exp_nonneg _)).trans ?_
      rw [← Real.exp_add, Real.exp_le_exp]
      have h2 : 0 ≤ (m : ℝ) * Θ ^ (0.28 : ℝ) := mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg h0Θ.le _)
      have h3 := mul_nonneg hD.le h0Θ.le
      have h4 := mul_nonneg hD.le h2
      simp only [hT]
      linarith
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum h1).trans ?_)
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : (M8.mCells Θ : ℝ) ≤ Real.exp Θ := by
      have h3 : Θ ^ (0.80 : ℝ) ≤ Θ := by
        conv_rhs => rw [← Real.rpow_one Θ]
        exact Real.rpow_le_rpow_of_exponent_le h1Θ (by norm_num)
      have h4 := Real.quadratic_le_exp_of_nonneg h0Θ.le
      have h5 := mul_le_mul_of_nonneg_right hL.ge h0Θ.le
      linarith
    refine (mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)).trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    ring
  refine (measure_mono (t := X ⁻¹' ⋃ m ∈ Finset.Icc 1 (M8.mCells Θ), ⋃ d : I m, Tset m d) ?_).trans
    ((Measure.le_map_apply hXm.aemeasurable _).trans (hlaw ▸ hunion))
  -- outside the exceptional event
  intro ω hω
  by_contra hgoodω
  refine hω fun m hm1 hm2 pr Q₁ Q₁' hpair hfar hQ => ?_
  set prF : Fin m → (Fin 3 → Fin ncell) × (Fin 3 → Fin ncell) := fun j =>
    (fun i => ⟨(pr j).1 i, (hpair j).1 i⟩, fun i => ⟨(pr j).2 i, (hpair j).2.1 i⟩) with hprF
  set S₀ := shiftSet Λ M corner ε Θ prF with hS₀
  have hH : (H ω).IsHermitian := isHermitian_input S (X ω)
  have hrank : (r : ℝ) ≤ cloc * M * k / 2 := by
    have h1 : Θ ^ (0.12 : ℝ) * Θ ^ (0.13 : ℝ) = Θ ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add h0Θ]
      norm_num
    have h2 := mul_le_mul_of_nonneg_right hL.rank (Real.rpow_nonneg h0Θ.le (0.13 : ℝ))
    rw [mul_assoc, h1] at h2
    have h3 := mul_le_mul_of_nonneg_left hk2' hcloc.le
    have h4 : cloc * k * 1 ≤ cloc * k * M :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hM1) (mul_nonneg hcloc.le hk0.le)
    linarith
  have hcut : (M : ℝ) * r ≤ √(cloc / 2) * (k : ℝ) ^ 2 := by
    have h1 : Θ ^ (1 / 2 : ℝ) ≤ 4 * (k : ℝ) ^ 2 := by
      have h2 := pow_le_pow_left₀ (Real.rpow_nonneg h0Θ.le _) hk2' 2
      rw [← Real.rpow_mul_natCast h0Θ.le] at h2
      have h3 : (1 / 4 : ℝ) * ((2 : ℕ) : ℝ) = 1 / 2 := by norm_num
      rw [h3] at h2
      exact h2.trans_eq (by ring)
    have h2 : (M : ℝ) * r ≤ 2 * Θ ^ (0.131 : ℝ) := by
      refine (mul_le_mul hrange.1 hmR (Nat.cast_nonneg _) (Real.rpow_nonneg h0Θ.le _)).trans_eq ?_
      rw [show (0.131 : ℝ) = 0.001 + 0.13 by norm_num, Real.rpow_add h0Θ]
      ring
    have h3 : Θ ^ (0.369 : ℝ) * Θ ^ (0.131 : ℝ) = Θ ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add h0Θ]
      norm_num
    have h4 := mul_le_mul_of_nonneg_right hL.cut (Real.rpow_nonneg h0Θ.le (0.131 : ℝ))
    rw [mul_assoc, h3] at h4
    have h5 := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg (cloc / 2))
    linarith
  have hsmall : √m * ((k : ℝ)⁻¹) ^ 38 ≤ ((k : ℝ)⁻¹) ^ 4 / 2 := by
    have h1 : √(m : ℝ) ≤ m := by
      have h2 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      rw [Real.sqrt_le_left (by linarith), sq]
      exact le_mul_of_one_le_left (by linarith) h2
    have h2 : (m : ℝ) ≤ 32 * (k : ℝ) ^ 4 := by
      have h3 : (m : ℝ) ≤ 2 * Θ ^ (0.80 : ℝ) := le_trans (by exact_mod_cast hm2) hmC
      have h4 : Θ ^ (0.80 : ℝ) ≤ Θ := by
        conv_rhs => rw [← Real.rpow_one Θ]
        exact Real.rpow_le_rpow_of_exponent_le h1Θ (by norm_num)
      have h5 := pow_le_pow_left₀ (Real.rpow_nonneg h0Θ.le _) hk2' 4
      rw [← Real.rpow_mul_natCast h0Θ.le] at h5
      have h6 : (1 / 4 : ℝ) * ((4 : ℕ) : ℝ) = 1 := by norm_num
      rw [h6, Real.rpow_one, mul_pow] at h5
      linarith
    have h3 : (64 : ℝ) ≤ (k : ℝ) ^ 30 := by
      refine le_trans ?_ (pow_le_pow_left₀ zero_le_two (show (2 : ℝ) ≤ k by exact_mod_cast hk2) 30)
      norm_num
    have h4 : 2 * √(m : ℝ) ≤ (k : ℝ) ^ 34 := by
      have h5 := mul_le_mul_of_nonneg_right h3 (pow_nonneg hk0.le 4)
      rw [← pow_add, show 30 + 4 = 34 by norm_num] at h5
      linarith
    have h5 : ((k : ℝ)⁻¹) ^ 4 = (k : ℝ) ^ 34 * ((k : ℝ)⁻¹) ^ 38 := by
      rw [show (38 : ℕ) = 34 + 4 by norm_num, pow_add ((k : ℝ)⁻¹), ← mul_assoc, ← mul_pow,
        mul_inv_cancel₀ hk0.ne', one_pow, one_mul]
    have h6 := mul_le_mul_of_nonneg_right h4 (pow_nonneg (inv_nonneg.2 hk0.le) 38)
    rw [← h5] at h6
    linarith
  have hcellcard : ∀ q : Fin 3 → ℕ, (cell q).card ≤ k ^ 3 := fun q => card_orientedBox_le _ _ _ _
  obtain ⟨e, e', he, he', hmem, hdet⟩ := exists_large_minor hMM hH (input_rangeOne S (X ω)) hη hcloc hk1 hηk hM1
    (fun j => cell (pr j).1) (fun j => cell (pr j).2) Q₁ Q₁' (fun j => (hpair j).2.2.2) S₀
    (fun j p hp => Finset.mem_filter.2 ⟨Finset.mem_univ _, j, hp⟩)
    (fun j j' hjj x hx hx' => (hfar j j' hjj x hx x hx').1 rfl) (fun j => ⟨(hQ j).1, (hQ j).2.1⟩)
    (fun j => (hQ j).2.2) (fun j => ⟨hcellcard _, hcellcard _⟩) hrank hcut hsmall
  refine ⟨e, e', he, he', hmem, ?_⟩
  -- the comparison of the two minors
  have hin : ∀ x : Fin m × Fin r, (e x).1.1 ∈ M8.countCube corner ε Θ ∧ (e' x).1.1 ∈ M8.countCube corner ε Θ := by
    rintro ⟨j, t⟩
    exact ⟨countCell_subset_countCube corner ε Θ _ (hpair j).1 ((hQ j).1 (hmem j t).1),
      countCell_subset_countCube corner ε Θ _ (hpair j).2.1 ((hQ j).2.1 (hmem j t).2)⟩
  set f : Fin m × Fin r ↪ O := ⟨fun x => ⟨e x, (hin x).1⟩, fun x y h => he (Subtype.ext_iff.1 h)⟩ with hf
  set f' : Fin m × Fin r ↪ O := ⟨fun x => ⟨e' x, (hin x).2⟩, fun x y h => he' (Subtype.ext_iff.1 h)⟩ with hf'
  have hnot : ω ∉ X ⁻¹' Tset m (prF, f, f') := fun h =>
    hgoodω (Set.mem_iUnion₂.2 ⟨m, Finset.mem_Icc.2 ⟨hm1, hm2⟩, Set.mem_iUnion.2 ⟨(prF, f, f'), h⟩⟩)
  simp only [hTset, Set.mem_preimage, Set.mem_ofPred_eq, not_lt] at hnot
  have hle := hnot
  rw [← shiftMat_eq (H := input S (X ω))] at hle
  set A := H ω - z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) with hA
  set Ah := shiftMat (H ω) E η k S₀ with hAh
  have hAu : IsUnit A.det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (QD.Lib.SchurComplement.isUnit_sub_smul hH hzim)
  have hAhu : IsUnit Ah.det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (isUnit_shiftMat hH hη hηk)
  have hN : ‖(A.submatrix (compl m f') (compl m f)).det‖ = ‖((G ω).submatrix e e').det‖ * ‖A.det‖ :=
    norm_det_compl A A⁻¹ (Matrix.mul_nonsing_inv _ hAu) e e' he he' _ _ (hcomp m f') (hcomp m f)
  have hNh : ‖(Ah.submatrix (compl m f') (compl m f)).det‖ = ‖(Ah⁻¹.submatrix e e').det‖ * ‖Ah.det‖ :=
    norm_det_compl Ah Ah⁻¹ (Matrix.mul_nonsing_inv _ hAhu) e e' he he' _ _ (hcomp m f') (hcomp m f)
  have hmono : ‖A.det‖ ≤ ‖Ah.det‖ := norm_det_le_shift hMA hH E hη hηk S₀
  change ‖(Ah.submatrix (compl m f') (compl m f)).det‖ ≤
    Real.exp (T m) * ‖(A.submatrix (compl m f') (compl m f)).det‖ at hle
  rw [hN, hNh] at hle
  have hAh0 : 0 < ‖Ah.det‖ := norm_pos_iff.2 hAhu.ne_zero
  have hcmp : ‖(Ah⁻¹.submatrix e e').det‖ ≤ Real.exp (T m) * ‖((G ω).submatrix e e').det‖ := by
    refine le_of_mul_le_mul_right (hle.trans ?_) hAh0
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left hmono (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
  have hlow : Real.exp (-(2 * m * r * Real.log Θ)) ≤ (((k : ℝ)⁻¹) ^ 4 / 2) ^ (m * r) := by
    have h1 : (Θ ^ 2)⁻¹ ≤ ((k : ℝ)⁻¹) ^ 4 / 2 := by
      rw [inv_pow, div_eq_mul_inv, ← mul_inv]
      refine inv_anti₀ (mul_pos (pow_pos hk0 4) two_pos) ?_
      rw [sq]
      exact mul_le_mul hk4 (by linarith [hL.ge]) zero_le_two h0Θ.le
    have h2 : Real.exp (-(2 * m * r * Real.log Θ)) = ((Θ ^ 2)⁻¹) ^ (m * r) := by
      rw [Real.exp_neg, inv_pow, ← pow_mul]
      congr 1
      conv_rhs => rw [← Real.exp_log h0Θ, ← Real.exp_nat_mul]
      push_cast
      ring_nf
    rw [h2]
    exact pow_le_pow_left₀ (inv_nonneg.2 (sq_nonneg _)) h1 _
  have hfin := (hlow.trans hdet).trans hcmp
  rw [show -(2 * (D + 10) * (Θ + m * Θ ^ (0.28 : ℝ))) - 2 * m * r * Real.log Θ =
      -(2 * m * r * Real.log Θ) - T m by simp only [hT]; ring, Real.exp_sub, div_le_iff₀ (Real.exp_pos _), mul_comm ‖_‖]
  exact hfin

end QD.M8Minors
