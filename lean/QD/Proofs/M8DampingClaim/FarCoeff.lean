module

public import QD.Lib.OrbSiteFacts
public import QD.Proofs.M8DampingClaim.Far
public import QD.Defs.M3.Drift
public import QD.Defs.M1.Transforms
public import QD.Lib.ModDirection
public import QD.Lib.Direction
public import QD.Lib.Approx
public import QD.Lib.ResidualBox.Frame
public import QD.Lib.BranchRegularity.Limit
public import QD.Lib.BulkHalf
public import QD.Lib.M8GoodSet.Bulk

/-!
# Helper (A) of (13.21): the coefficients and their far entries

`‖𝓘‖ ≤ 2` by the Neumann series (proof of Lemma 13.7), the norms of the modified directions, of the martingale
coefficients and of
the drift of `G` (all polynomial in one size `K`), and the far entries of `pairNoise` and `M3.residualDrift` at the pair
`(G, G^*)` from far blocks of `G` (proof of Lemma 13.8, "Step 1 absorbs even `n^{200}` and the sum over entries").

The data at one time are `FarCoeffData S s G K`: `1 ≤ M`; `S` with entries in `[0, 1]` and `‖S‖ ≤ 1`; `0 ≤ τ ≤ 1`; a size
`K ≥ 1` bounding `|Λ|`, the number of directions and `‖G‖`; and `‖𝓘‖ ≤ 2`. For a walk matrix the `S`-part is
`walk_facts`; `‖𝓘‖ ≤ 2` is `norm_traceSolve_le_two` with `tau_twoRes_le_half`.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M8DampingClaim

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-! ### The inverse `𝓘` (proof of Lemma 13.7) -/

/-! ### Elementary bounds -/

/-- An entry of `A w` against the entries of `w`. -/
lemma norm_mulVec_apply_le {A : Matrix Λ Λ ℂ} {c a : ℝ} (hc : ‖A‖ ≤ c) (ha : 0 ≤ a) {w : Λ → ℂ}
    (hw : ∀ y, ‖w y‖ ≤ a) (x : Λ) : ‖(A *ᵥ w) x‖ ≤ c * Λ.card * a := by
  have hc0 : 0 ≤ c := (norm_nonneg _).trans hc
  have h1 : ‖(A *ᵥ w) x‖ ^ 2 ≤ ∑ x', ‖(A *ᵥ w) x'‖ ^ 2 :=
    Finset.single_le_sum (f := fun x' => ‖(A *ᵥ w) x'‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ x)
  have h2 := QD.Lib.MatrixNorms.sum_norm_sq_mulVec_le A w
  have h3 : ∑ y, ‖w y‖ ^ 2 ≤ Λ.card * a ^ 2 := by
    calc _ ≤ ∑ _y : Λ, a ^ 2 := Finset.sum_le_sum fun y _ => pow_le_pow_left₀ (norm_nonneg _) (hw y) 2
      _ = _ := by simp
  have hN : (Λ.card : ℝ) ≤ (Λ.card : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos Λ.card with h | h
    · simp [h]
    · exact le_self_pow₀ (by exact_mod_cast h) two_ne_zero
  have h4 : ‖(A *ᵥ w) x‖ ^ 2 ≤ (c * Λ.card * a) ^ 2 := by
    calc _ ≤ ‖A‖ ^ 2 * ∑ y, ‖w y‖ ^ 2 := h1.trans h2
      _ ≤ c ^ 2 * (Λ.card * a ^ 2) := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hc 2) h3
          (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
      _ ≤ c ^ 2 * ((Λ.card : ℝ) ^ 2 * a ^ 2) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hN (sq_nonneg _)) (sq_nonneg _)
      _ = _ := by ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h4

/-- A normalized site trace against the norm. -/
lemma norm_siteTraces_le (hM : 1 ≤ M) (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x : Λ) : ‖siteTraces Z x‖ ≤ ‖Z‖ :=
  (QD.Lib.BranchRegularity.norm_siteTrace_le hM Z x).trans
    ((QD.Lib.ResidualBox.matOpNorm_eq _).trans_le (QD.Lib.norm_block_le Z x x))

/-- `‖V_ι‖ ≤ 1`. -/
lemma norm_direction_le (hM : 1 ≤ M) {S : Matrix Λ Λ ℝ} (hS0 : ∀ x y, 0 ≤ S x y) (hS1 : ∀ x y, S x y ≤ 1)
    (ι : CubeDirection Λ M) : ‖direction S ι‖ ≤ 1 := by
  have h1 := QD.Lib.MatrixNorms.norm_sq_le_sum (direction S ι)
  have h2 := QD.Lib.Direction.hsNorm_direction_sq S hS0 hS1 ι
  rw [hsNorm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h2
  have h3 : (M : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hM)
  exact (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (h1.trans (h2.trans h3))

lemma norm_sandwich_le {G V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {K a : ℝ} (hG : ‖G‖ ≤ K) (hV : ‖V‖ ≤ a) :
    ‖G * V * G‖ ≤ K ^ 2 * a := by
  have hK : 0 ≤ K := (norm_nonneg _).trans hG
  calc ‖G * V * G‖ ≤ ‖G‖ * ‖V‖ * ‖G‖ := (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
        (norm_nonneg _))
    _ ≤ K * a * K := mul_le_mul (mul_le_mul hG hV (norm_nonneg _) hK) hG (norm_nonneg _)
        (mul_nonneg hK ((norm_nonneg _).trans hV))
    _ = K ^ 2 * a := by ring

/-! ### The data at one time -/

/-- The data of the coefficient bounds at one time (see the module docstring). -/
structure FarCoeffData (S : Matrix Λ Λ ℝ) (s : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (K : ℝ) : Prop where
  one_le_M : 1 ≤ M
  nonneg : ∀ x y, 0 ≤ S x y
  le_one : ∀ x y, S x y ≤ 1
  norm_S : ‖cplx S‖ ≤ 1
  tau_nonneg : 0 ≤ 1 - s
  tau_le_one : 1 - s ≤ 1
  one_le_K : 1 ≤ K
  card_le : (Λ.card : ℝ) ≤ K
  card_dir_le : (Fintype.card (CubeDirection Λ M) : ℝ) ≤ K
  norm_G : ‖G‖ ≤ K
  solve : ‖traceSolve S s G‖ ≤ 2

namespace FarCoeffData

variable {S : Matrix Λ Λ ℝ} {s : ℝ} {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {K : ℝ}

/-- The data hold at `G^*`. -/
lemma conjTranspose (d : FarCoeffData S s G K) : FarCoeffData S s Gᴴ K where
  one_le_M := d.one_le_M
  nonneg := d.nonneg
  le_one := d.le_one
  norm_S := d.norm_S
  tau_nonneg := d.tau_nonneg
  tau_le_one := d.tau_le_one
  one_le_K := d.one_le_K
  card_le := d.card_le
  card_dir_le := d.card_dir_le
  norm_G := by rw [Matrix.l2_opNorm_conjTranspose]; exact d.norm_G
  solve := by
    rw [QD.Lib.traceSolve_conjTranspose]
    exact (QD.Lib.FamilyVariance.norm_map_conj_le _).trans d.solve

lemma K_nonneg (d : FarCoeffData S s G K) : 0 ≤ K := zero_le_one.trans d.one_le_K

/-- The entries of `S f_V`, `f_V = -𝓘 ⟨G V G⟩`. -/
lemma traceCoeff_le (d : FarCoeffData S s G K) {V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {a : ℝ} (ha : 0 ≤ a)
    (hV : ‖V‖ ≤ a) (x : Λ) : ‖(cplx S *ᵥ traceCoeff S s G V) x‖ ≤ 2 * K ^ 4 * a := by
  have hK := d.K_nonneg
  have h1 : ∀ y, ‖siteTraces (G * V * G) y‖ ≤ K ^ 2 * a := fun y =>
    (norm_siteTraces_le d.one_le_M _ y).trans (norm_sandwich_le d.norm_G hV)
  have h2 : ∀ y, ‖traceCoeff S s G V y‖ ≤ 2 * K ^ 3 * a := fun y => by
    rw [traceCoeff, Pi.neg_apply, norm_neg]
    refine (norm_mulVec_apply_le d.solve (by positivity) h1 y).trans ?_
    calc 2 * (Λ.card : ℝ) * (K ^ 2 * a) ≤ 2 * K * (K ^ 2 * a) :=
          mul_le_mul_of_nonneg_right (by linarith [d.card_le]) (by positivity)
      _ = _ := by ring
  refine (norm_mulVec_apply_le d.norm_S (by positivity) h2 x).trans ?_
  calc 1 * (Λ.card : ℝ) * (2 * K ^ 3 * a) ≤ 1 * K * (2 * K ^ 3 * a) :=
        mul_le_mul_of_nonneg_right (by linarith [d.card_le]) (by positivity)
    _ = _ := by ring

/-- `‖V'‖ ≤ 3K⁴ ‖V‖`-type bound for the modified direction. -/
lemma modDirection_le (d : FarCoeffData S s G K) {V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {a : ℝ} (ha : 0 ≤ a)
    (hV : ‖V‖ ≤ a) : ‖modDirection S s G V‖ ≤ 3 * K ^ 4 * a := by
  have hK := d.K_nonneg
  have h1 := QD.Lib.OrbSiteFacts.norm_orbDiag_le (M := M) (by positivity) (d.traceCoeff_le ha hV)
  have hτ : ‖((1 - s : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg d.tau_nonneg]
    exact d.tau_le_one
  have hK4 : 1 ≤ K ^ 4 := one_le_pow₀ d.one_le_K
  rw [modDirection]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul]
  have h2 := mul_le_mul hτ h1 (norm_nonneg _) zero_le_one
  nlinarith

lemma direction_le (d : FarCoeffData S s G K) (ι : CubeDirection Λ M) : ‖direction S ι‖ ≤ 1 :=
  norm_direction_le d.one_le_M d.nonneg d.le_one ι

lemma modDir_le (d : FarCoeffData S s G K) (ι : CubeDirection Λ M) :
    ‖modDirection S s G (direction S ι)‖ ≤ 3 * K ^ 4 := by
  simpa using d.modDirection_le zero_le_one (d.direction_le ι)

/-- `‖G'_ι‖ ≤ 3K⁶`. -/
lemma noise_le (d : FarCoeffData S s G K) (ι : CubeDirection Λ M) : ‖resolventNoise S s G ι‖ ≤ 3 * K ^ 6 := by
  rw [resolventNoise, norm_neg]
  refine (norm_sandwich_le d.norm_G (d.modDir_le ι)).trans_eq ?_
  ring

/-- A sum over the directions grouped by roots. -/
lemma sum_roots_dirs (c : ℝ) :
    ∑ b : Root Λ, ∑ _ι ∈ Finset.univ.filter (fun ι : CubeDirection Λ M => ι.root = b), c =
      Fintype.card (CubeDirection Λ M) * c := by
  rw [Finset.sum_fiberwise (s := Finset.univ) (g := fun ι : CubeDirection Λ M => ι.root) (f := fun _ => c)]
  simp

lemma sum_roots_dirs_le (d : FarCoeffData S s G K) {c : ℝ} (hc : 0 ≤ c) :
    ∑ b : Root Λ, ∑ _ι ∈ Finset.univ.filter (fun ι : CubeDirection Λ M => ι.root = b), c ≤ K * c := by
  rw [sum_roots_dirs]
  exact mul_le_mul_of_nonneg_right d.card_dir_le hc

/-- `‖Υ⁰‖ ≤ 10 K^{10}`. -/
lemma upsilonZero_le (d : FarCoeffData S s G K) : ‖M3.upsilonZeroOn S s G Finset.univ‖ ≤ 10 * K ^ 10 := by
  have hK := d.K_nonneg
  have hK1 := d.one_le_K
  have hterm : ∀ ι : CubeDirection Λ M,
      ‖modDirection S s G (direction S ι) * G * modDirection S s G (direction S ι) -
        direction S ι * G * direction S ι‖ ≤ 10 * K ^ 9 := by
    intro ι
    have h1 : ‖modDirection S s G (direction S ι) * G * modDirection S s G (direction S ι)‖ ≤ 9 * K ^ 9 := by
      refine ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))).trans ?_
      have := mul_le_mul (mul_le_mul (d.modDir_le ι) d.norm_G (norm_nonneg _) (by positivity)) (d.modDir_le ι)
        (norm_nonneg _) (by positivity)
      exact this.trans_eq (by ring)
    have h2 : ‖direction S ι * G * direction S ι‖ ≤ K := by
      refine ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))).trans ?_
      have := mul_le_mul (mul_le_mul (d.direction_le ι) d.norm_G (norm_nonneg _) zero_le_one) (d.direction_le ι)
        (norm_nonneg _) (by positivity)
      exact this.trans_eq (by ring)
    have h3 : K ≤ K ^ 9 := le_self_pow₀ hK1 (by norm_num)
    exact (norm_sub_le _ _).trans (by linarith)
  unfold M3.upsilonZeroOn upsilonZero
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun ι _ => hterm ι))).trans ?_
  refine (d.sum_roots_dirs_le (by positivity)).trans_eq ?_
  ring

/-- `‖Υ‖ ≤ 30 K^{14}`. -/
lemma upsilon_le (d : FarCoeffData S s G K) : ‖M3.upsilonOn S s G Finset.univ‖ ≤ 30 * K ^ 14 := by
  have hK := d.K_nonneg
  have hK1 := d.one_le_K
  have h0 := d.upsilonZero_le
  have hS : ∀ x, ‖(cplx S *ᵥ M3.traceDriftOn S s G Finset.univ) x‖ ≤ 20 * K ^ 14 := by
    intro x
    have h1 : ∀ y, ‖siteTraces (G * M3.upsilonZeroOn S s G Finset.univ * G) y‖ ≤ K ^ 2 * (10 * K ^ 10) := fun y =>
      (norm_siteTraces_le d.one_le_M _ y).trans (norm_sandwich_le d.norm_G h0)
    have h2 : ∀ y, ‖M3.traceDriftOn S s G Finset.univ y‖ ≤ 20 * K ^ 13 := fun y => by
      refine (norm_mulVec_apply_le d.solve (by positivity) h1 y).trans ?_
      calc 2 * (Λ.card : ℝ) * (K ^ 2 * (10 * K ^ 10)) ≤ 2 * K * (K ^ 2 * (10 * K ^ 10)) :=
            mul_le_mul_of_nonneg_right (by linarith [d.card_le]) (by positivity)
        _ = _ := by ring
    refine (norm_mulVec_apply_le d.norm_S (by positivity) h2 x).trans ?_
    calc 1 * (Λ.card : ℝ) * (20 * K ^ 13) ≤ 1 * K * (20 * K ^ 13) :=
          mul_le_mul_of_nonneg_right (by linarith [d.card_le]) (by positivity)
      _ = _ := by ring
  have hD := QD.Lib.OrbSiteFacts.norm_orbDiag_le (M := M) (by positivity) hS
  have hτ : ‖((1 - s : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg d.tau_nonneg]
    exact d.tau_le_one
  have h4 : K ^ 10 ≤ K ^ 14 := pow_le_pow_right₀ hK1 (by norm_num)
  rw [M3.upsilonOn]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul]
  have h2 := mul_le_mul hτ hD (norm_nonneg _) zero_le_one
  have h0' : ‖M3.upsilonZeroOn S s G Finset.univ‖ ≤ 10 * K ^ 10 := h0
  linarith

/-- `‖𝒲‖ ≤ 30 K^{16}`. -/
lemma drift_le (d : FarCoeffData S s G K) : ‖M3.resolventDriftOn S s G Finset.univ‖ ≤ 30 * K ^ 16 := by
  rw [M3.resolventDriftOn]
  refine (norm_sandwich_le d.norm_G d.upsilon_le).trans_eq ?_
  ring

end FarCoeffData

end QD.M8DampingClaim
