module

public import QD.Proofs.M8DampingClaim.FarCoeff

/-!
# Helper (A) of (13.21): far entries of the noise and of the residual drift

From far blocks of `G` (`FarBlocks d F G`, at distance `≥ d`) and the data `FarCoeffData S s G K`:
the far entries of `pairNoise S s G G^* ι` (distance `≥ d`) are at most `6K⁶F`, and those of
`M3.residualDrift S s G G^* univ` (distance `≥ 2d + 1`) at most `86K^{16}F` (proof of Lemma 13.8: every term of
both is
`𝒳(A, B)` with a far block of `G`, of `G^*`, of `G V' G` or of `𝒳(G, G^*)`; `V'` and `S_b` have range one).
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M8DampingClaim

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-! ### Rules -/

lemma FarBlocks.neg {d F : ℝ} {A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (h : FarBlocks d F A) : FarBlocks d F (-A) :=
  fun x y hxy => by
    have e : block (-A) x y = -block A x y := by
      ext a b
      simp [block]
    rw [e, norm_neg]
    exact h x y hxy

lemma FarEntries.mono {d d' F F' : ℝ} {Z : Matrix Λ Λ ℂ} (h : FarEntries d F Z) (hd : d ≤ d') (hF : F ≤ F') :
    FarEntries d' F' Z :=
  fun x y hxy => (h x y (hd.trans hxy)).trans hF

lemma localOrb_of_entries {V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (h : ∀ p q : Λ × Fin M, V p q ≠ 0 → supDist p.1.1 q.1.1 ≤ 1) : LocalOrb V := by
  intro x y hxy
  by_contra hc
  apply hxy
  ext a b
  by_contra hab
  exact hc (h (x, a) (y, b) (by simpa [block] using hab))

/-- The nonzero entries of a direction connect sites at distance at most one. -/
lemma supDist_le_of_direction {S : Matrix Λ Λ ℝ} {ι : CubeDirection Λ M} {p q : Λ × Fin M}
    (h : direction S ι p q ≠ 0) : supDist p.1.1 q.1.1 ≤ 1 := by
  have h1 := QD.Lib.MatrixNorms.direction_support S ι p q h
  rcases hr : ι.root with x | b
  · simp only [hr] at h1
    rw [h1.1, h1.2, QD.Lib.Walk.supDist_self]
    exact zero_le_one
  · simp only [hr] at h1
    rcases h1 with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · rw [h2, h3, QD.Lib.SupDist.supDist_comm]
      exact QD.Lib.Approx.supDist_upper_le_one b
    · rw [h2, h3]
      exact QD.Lib.Approx.supDist_upper_le_one b

/-- The modified direction has range one. -/
lemma localOrb_modDirection (S : Matrix Λ Λ ℝ) (s : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (ι : CubeDirection Λ M) : LocalOrb (modDirection S s G (direction S ι)) := by
  refine localOrb_of_entries fun p q hpq => ?_
  by_cases hd : direction S ι p q = 0
  · have hpq' : p = q := by
      by_contra hne
      apply hpq
      simp [modDirection, hd, orbDiag, Matrix.diagonal_apply_ne _ hne]
    rw [hpq', QD.Lib.Walk.supDist_self]
    exact zero_le_one
  · exact supDist_le_of_direction hd

/-- `S_b` has range one. -/
lemma localSite_rootMatrix (S : Matrix Λ Λ ℝ) (b : Root Λ) : LocalSite (cplx (rootMatrix S b)) := by
  intro x y hxy
  have h : rootMatrix S b x y ≠ 0 := by
    intro h0
    apply hxy
    simp [cplx, h0]
  cases b with
  | inl z =>
    simp only [rootMatrix] at h
    split_ifs at h with h1
    · rw [h1.1, h1.2, QD.Lib.Walk.supDist_self]
      exact zero_le_one
    · exact absurd rfl h
  | inr β =>
    simp only [rootMatrix] at h
    split_ifs at h with h1
    · rcases h1 with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · rw [h2, h3, QD.Lib.SupDist.supDist_comm]
        exact QD.Lib.Approx.supDist_upper_le_one β
      · rw [h2, h3]
        exact QD.Lib.Approx.supDist_upper_le_one β
    · exact absurd rfl h

/-- At most `4|Λ|` roots. -/
lemma card_root_le : (Fintype.card (Root Λ) : ℝ) ≤ 4 * Λ.card := by
  have h1 : Fintype.card (BondIndex Λ) ≤ Fintype.card (Λ × Fin 3) := Fintype.card_subtype_le _
  have h2 : Fintype.card (Root Λ) = Fintype.card Λ + Fintype.card (BondIndex Λ) := Fintype.card_sum
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] at h1
  rw [Fintype.card_coe] at h2
  have h3 : Fintype.card (Root Λ) ≤ 4 * Λ.card := by omega
  exact_mod_cast h3

namespace FarCoeffData

variable {S : Matrix Λ Λ ℝ} {s : ℝ} {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {K : ℝ}

/-- `‖S_b‖ ≤ K`. -/
lemma rootMatrix_le (d : FarCoeffData S s G K) (b : Root Λ) : ‖cplx (rootMatrix S b)‖ ≤ K := by
  refine (norm_le_card_mul_of_entries zero_le_one fun x y => ?_).trans (by linarith [d.card_le])
  have h0 := QD.Lib.ResidualBox.rootMatrix_nonneg S d.nonneg b x y
  have h1 := (QD.Lib.ResidualBox.rootMatrix_le S d.nonneg b x y).trans (d.le_one x y)
  simp only [cplx, Matrix.map_apply, Complex.norm_real, Real.norm_of_nonneg h0]
  exact h1

/-- The far entries of the noise `N_ι` of `X = 𝒳(G, G^*)`. -/
lemma pairNoise_far (d : FarCoeffData S s G K) {d₀ F : ℝ} (hF : 0 ≤ F) (hfar : FarBlocks d₀ F G)
    (ι : CubeDirection Λ M) : FarEntries d₀ (6 * K ^ 6 * F) (pairNoise S s G Gᴴ ι) := by
  have h1 := hfar.conjTranspose.twoRes_right d.one_le_M (resolventNoise S s G ι)
  have h2 := hfar.twoRes_left d.one_le_M (resolventNoise S s Gᴴ ι)
  have n1 := d.noise_le ι
  have n2 := d.conjTranspose.noise_le ι
  refine (h1.add h2).mono le_rfl ?_
  nlinarith [mul_le_mul_of_nonneg_right n1 hF, mul_le_mul_of_nonneg_left n2 hF]

/-- The far blocks of `G'_ι = -G V'_ι G`. -/
lemma noise_farBlocks (d : FarCoeffData S s G K) {d₀ F : ℝ} (hF : 0 ≤ F) (hfar : FarBlocks d₀ F G)
    (ι : CubeDirection Λ M) : FarBlocks (2 * d₀ + 1) (6 * K ^ 7 * F) (resolventNoise S s G ι) := by
  have hK := d.K_nonneg
  have h := (FarBlocks.sandwich hF hfar hfar (localOrb_modDirection S s G ι)).neg
  refine h.mono le_rfl ?_
  have hN : (Λ.card : ℝ) ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) d.card_le 2
  have hV := d.modDir_le ι
  have hG := d.norm_G
  calc (Λ.card : ℝ) ^ 2 * (F * ‖modDirection S s G (direction S ι)‖ * (‖G‖ + ‖G‖))
      ≤ K ^ 2 * (F * (3 * K ^ 4) * (K + K)) := mul_le_mul hN (mul_le_mul (mul_le_mul_of_nonneg_left hV hF)
        (add_le_add hG hG) (by positivity) (by positivity)) (by positivity) (by positivity)
    _ = 6 * K ^ 7 * F := by ring

/-- The far entries of `𝒳(G, G^*) S_b 𝒳(G, G^*)`. -/
lemma rootTerm_far (d : FarCoeffData S s G K) {d₀ F : ℝ} (hF : 0 ≤ F) (hfar : FarBlocks d₀ F G) (b : Root Λ) :
    FarEntries (2 * d₀ + 1) (2 * K ^ 6 * F) (twoRes G Gᴴ * cplx (rootMatrix S b) * twoRes G Gᴴ) := by
  have hK := d.K_nonneg
  have hGc : ‖Gᴴ‖ ≤ K := d.conjTranspose.norm_G
  have hX : FarEntries d₀ (F * K) (twoRes G Gᴴ) :=
    (hfar.twoRes_left d.one_le_M Gᴴ).mono le_rfl (mul_le_mul_of_nonneg_left hGc hF)
  have hXn : ‖twoRes G Gᴴ‖ ≤ K ^ 2 := (QD.Lib.Approx.norm_twoRes_le_mul d.one_le_M G Gᴴ).trans
    ((mul_le_mul d.norm_G hGc (norm_nonneg _) hK).trans_eq (by ring))
  refine (FarEntries.sandwich (by positivity) hX hX (localSite_rootMatrix S b)).mono le_rfl ?_
  have hN : (Λ.card : ℝ) ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) d.card_le 2
  calc (Λ.card : ℝ) ^ 2 * (F * K * ‖cplx (rootMatrix S b)‖ * (‖twoRes G Gᴴ‖ + ‖twoRes G Gᴴ‖))
      ≤ K ^ 2 * (F * K * K * (K ^ 2 + K ^ 2)) := mul_le_mul hN (mul_le_mul
        (mul_le_mul_of_nonneg_left (d.rootMatrix_le b) (by positivity)) (add_le_add hXn hXn) (by positivity)
        (by positivity)) (by positivity) (by positivity)
    _ = 2 * K ^ 6 * F := by ring

/-- The far entries of the residual drift `X_res` of `X = 𝒳(G, G^*)`, all roots. -/
lemma residualDrift_far (d : FarCoeffData S s G K) {d₀ F : ℝ} (hF : 0 ≤ F) (hd₀ : 0 ≤ d₀)
    (hfar : FarBlocks d₀ F G) :
    FarEntries (2 * d₀ + 1) (86 * K ^ 16 * F) (M3.residualDrift S s G Gᴴ Finset.univ) := by
  have hK := d.K_nonneg
  have hK1 := d.one_le_K
  have hd : d₀ ≤ 2 * d₀ + 1 := by linarith
  have t1 := (hfar.conjTranspose.twoRes_right d.one_le_M (M3.resolventDriftOn S s G Finset.univ)).mono hd
    (mul_le_mul_of_nonneg_right d.drift_le hF)
  have t2 := (hfar.twoRes_left d.one_le_M (M3.resolventDriftOn S s Gᴴ Finset.univ)).mono hd
    (mul_le_mul_of_nonneg_left d.conjTranspose.drift_le hF)
  have t3 : FarEntries (2 * d₀ + 1) (K * (18 * K ^ 13 * F))
      (∑ b ∈ (Finset.univ : Finset (Root Λ)), ∑ ι ∈ Finset.univ.filter (fun ι : CubeDirection Λ M => ι.root = b),
        twoRes (resolventNoise S s G ι) (resolventNoise S s Gᴴ ι)) := by
    refine (FarEntries.sum _ fun b _ => FarEntries.sum _ fun ι _ =>
      ((d.noise_farBlocks hF hfar ι).twoRes_left d.one_le_M (resolventNoise S s Gᴴ ι)).mono le_rfl
        ((mul_le_mul_of_nonneg_left (d.conjTranspose.noise_le ι) (by positivity)).trans_eq
          (show 6 * K ^ 7 * F * (3 * K ^ 6) = 18 * K ^ 13 * F by ring))).mono le_rfl ?_
    exact d.sum_roots_dirs_le (by positivity)
  have t4 : FarEntries (2 * d₀ + 1) (4 * K * (2 * K ^ 6 * F))
      (∑ b ∈ (Finset.univ : Finset (Root Λ)), twoRes G Gᴴ * cplx (rootMatrix S b) * twoRes G Gᴴ) := by
    refine (FarEntries.sum _ fun b _ => d.rootTerm_far hF hfar b).mono le_rfl ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (card_root_le.trans (by linarith [d.card_le])) (by positivity)
  unfold M3.residualDrift M3.pairDriftOn
  refine (((t1.add t2).add t3).sub t4).mono le_rfl ?_
  have e1 : K ^ 13 ≤ K ^ 15 := pow_le_pow_right₀ hK1 (by norm_num)
  have e2 : K ^ 7 ≤ K ^ 16 := pow_le_pow_right₀ hK1 (by norm_num)
  have e3 : K ^ 14 ≤ K ^ 16 := pow_le_pow_right₀ hK1 (by norm_num)
  have e4 : K * K ^ 13 = K ^ 14 := by ring
  have e5 : K * K ^ 6 = K ^ 7 := by ring
  nlinarith [mul_le_mul_of_nonneg_right e2 hF, mul_le_mul_of_nonneg_right e3 hF]

end FarCoeffData

end QD.M8DampingClaim
