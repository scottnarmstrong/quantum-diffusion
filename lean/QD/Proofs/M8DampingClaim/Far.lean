module

public import QD.Lib.Resolvent
public import QD.Lib.Displacement
public import QD.Lib.NoiseCore
public import QD.Lib.BlockNorm
public import QD.Lib.BlockSum
public import QD.Lib.SupDist
public import QD.Lib.Walk
public import QD.Lib.FamilyVariance
public import QD.Lib.ResidualBox.Basic

/-!
# Helper (A) of (13.21): far blocks and far entries (deterministic algebra)

Part (A) of the plan in `QD.Proofs.M8DampingClaim` (proof of Lemma 13.8, (13.19) ): the far entries
(`|x - y|_∞` large) of the noise and the residual drift are bounded through a far block of `G` or `G^*`.
This file has the generic algebra; `FarCoeff` bounds the coefficients and `FarCut` the cut coefficients of Lemma 7.13.

**Names provided by the files `Far*`** (all in the namespace `QD.M8DampingClaim`):
* `Far` (generic algebra): `FarBlocks`, `FarEntries`, `LocalOrb`, `LocalSite`, `norm_twoRes_le_blocks`,
  `norm_block_conjTranspose`, `multiIndexAbs_single`, `exists_coord_supDist`,
  `farBlocks_of_test`, `FarBlocks.mono`, `FarBlocks.conjTranspose`, `FarBlocks.twoRes_left`, `FarBlocks.twoRes_right`,
  `FarEntries.add`, `FarEntries.neg`, `FarEntries.sub`, `FarEntries.sum`, `far_leg`, `sandwich_term_le`,
  `FarBlocks.sandwich`, `FarEntries.sandwich`, `norm_le_card_mul_of_entries`, `familyVariance_le_sum_sq`.
* `FarCoeff` (coefficients): `norm_traceSolve_le_two` (`‖𝓘‖ ≤ 2`, Neumann series, proof of Lemma 13.7),
  `tau_twoRes_le_half`
  (`‖τX⁺⁺S‖ ≤ 1/2` from `distSame ≤ μ ≤ 1/4` and `τ‖K⁺⁺‖ ≤ 1/4`), `norm_mulVec_apply_le`, `norm_siteTraces_le`,
  `norm_direction_le`, `norm_sandwich_le`, the structure `FarCoeffData` (fields `one_le_M`, `nonneg`,
  `le_one`, `norm_S`, `tau_nonneg`, `tau_le_one`, `one_le_K`, `card_le`, `card_dir_le`, `norm_G`, `solve`), `walk_facts`,
  `FarCoeffData.conjTranspose`, `.K_nonneg`, `.traceCoeff_le`, `.modDirection_le`, `.direction_le`, `.modDir_le`,
  `.noise_le` (`‖G'_ι‖ ≤ 3K⁶`), `.sum_roots_dirs`, `.sum_roots_dirs_le`, `.upsilonZero_le`, `.upsilon_le`, `.drift_le`
  (`‖𝒲‖ ≤ 30K^{16}`).
* `FarTerms` (far entries): `FarBlocks.neg`, `FarEntries.mono`, `localOrb_of_entries`, `supDist_le_of_direction`,
  `localOrb_modDirection`, `localSite_rootMatrix`, `card_root_le`, `FarCoeffData.rootMatrix_le`,
  `FarCoeffData.pairNoise_far` (`6K⁶F` at distance `≥ d`), `FarCoeffData.noise_farBlocks`, `FarCoeffData.rootTerm_far`,
  `FarCoeffData.residualDrift_far` (`86K^{16}F` at distance `≥ 2d + 1`).
* `FarCut` (the cut coefficients of Lemma 7.13): `cutCoeff` (the statement's `cut`, definitionally),
  `exists_bound_one_sub_cutoff`, `cutCoeff_entry_le`, `farBlocks_of_jumpTests` (clause (iii) at
  `q_* eᵢ` gives `FarBlocks d (𝖻 γ_{q_*}/d^{q_*}) G`), `far_cut_familyVariance_le` (`𝒱 ≤ 36K^{417}F²`), `far_cut_drift_le`
  (`‖cut X_res‖ ≤ 86K^{218}F`).
The numbers are absorbed by `NumericSizes.far_poly_le` (`≤ b_tail`) with `F ≤ ℓ_in^{-10^{-8}q_*}` from `far_value_le`.

**Hypotheses, and which helper provides them** (at a live time `t` of the interval `[s_a, s_b)`, `G = G_t(z_j)`,
`K = ℓ_in^{3C_vol}`, `d = h̃(s_a)ℓ_in^{4·10⁻⁸}/4`, `n' = 4d`):
* `FarCoeffData S t G K`: `walk_facts` (C3); `0 ≤ 1 - t ≤ 1`; `NumericSizes.size_facts` (counts, (13.10));
  `‖G‖ ≤ K` from `QD.Lib.BlockDecay.norm_shifted_le` (`‖G‖ ≤ η_j⁻¹ ≤ ℓ²`, `Im g > 0` by Proposition 5.1), (D);
  `‖𝓘‖ ≤ 2` from `norm_traceSolve_le_two` and `tau_twoRes_le_half` with clause (i) (`distSame < μ`) and the bulk
  bound `τ‖K⁺⁺_t‖ ≤ 1/4` (proof of Lemma 13.7, "`‖K⁺⁺‖ ≤ C`" on the bulk interval, with `τ ≤ ℓ_in^{-2}`): this bulk bound
  is an
  input not proved in these files.
* `FarBlocks d F G`: `farBlocks_of_jumpTests` (clause (iii) of `M8.StopClausesAt` at `t`, `q_* ≤ q_max`) and
  `far_value_le` (`h̃(t) ≤ 2h̃(s_a)` on the interval, `ℓ_in^{10⁻⁸} ≥ 8`).
* `2d + 1 ≤ n'` (`two_mul_quarter_add_one_le`, `n' ≥ 2`); `1 ≤ h_j(t)`; `|1 - χ| ≤ K` (`exists_bound_one_sub_cutoff`,
  large `ℓ_in`); the diameter of `Λ` at most `K` (`size_facts`).
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M8DampingClaim

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-! ### Far blocks, far entries, locality -/

/-- The blocks of `A` at sites at distance at least `d` have norm at most `F`. -/
@[expose] def FarBlocks (d F : ℝ) (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  ∀ x y : Λ, d ≤ (supDist x.1 y.1 : ℝ) → ‖block A x y‖ ≤ F

/-- The entries of `Z` at sites at distance at least `d` have modulus at most `F`. -/
@[expose] def FarEntries (d F : ℝ) (Z : Matrix Λ Λ ℂ) : Prop :=
  ∀ x y : Λ, d ≤ (supDist x.1 y.1 : ℝ) → ‖Z x y‖ ≤ F

/-- The nonzero blocks of `V` connect sites at distance at most one. -/
@[expose] def LocalOrb (V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  ∀ x y : Λ, block V x y ≠ 0 → supDist x.1 y.1 ≤ 1

/-- The nonzero entries of `Z` connect sites at distance at most one. -/
@[expose] def LocalSite (Z : Matrix Λ Λ ℂ) : Prop :=
  ∀ x y : Λ, Z x y ≠ 0 → supDist x.1 y.1 ≤ 1

/-! ### Two-resolvent entries from blocks -/

/-- `|𝒳(A, B)_{xy}| ≤ ‖A_{xy}‖ ‖B_{yx}‖`. -/
lemma norm_twoRes_le_blocks (hM : 1 ≤ M) (A B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) :
    ‖twoRes A B x y‖ ≤ ‖block A x y‖ * ‖block B y x‖ := by
  have hA := QD.Lib.NoiseCore.blockSq_le_sq A x y hM (QD.Lib.ResidualBox.matOpNorm_eq (block A x y)).le
  have hB := QD.Lib.NoiseCore.blockSq_le_sq B y x hM (QD.Lib.ResidualBox.matOpNorm_eq (block B y x)).le
  refine (QD.Lib.Resolvent.norm_twoRes_le A B x y).trans (mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) (norm_nonneg _))
  · exact (Real.sqrt_le_sqrt hA).trans_eq (Real.sqrt_sq (norm_nonneg _))
  · exact (Real.sqrt_le_sqrt hB).trans_eq (Real.sqrt_sq (norm_nonneg _))

/-- The block of the adjoint. -/
lemma norm_block_conjTranspose (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) :
    ‖block Aᴴ x y‖ = ‖block A y x‖ := by
  have e : block Aᴴ x y = (block A y x)ᴴ := by
    ext a b
    simp [block, Matrix.conjTranspose_apply]
  rw [e, Matrix.l2_opNorm_conjTranspose]

/-! ### Far blocks from the block test at `q eᵢ` -/

lemma multiIndexAbs_single (i : Fin 3) (q : ℕ) : multiIndexAbs (Pi.single i q : Fin 3 → ℕ) = q := by
  simp [multiIndexAbs]

lemma exists_coord_supDist (u v : Fin 3 → ℤ) : ∃ i, ((supDist u v : ℕ) : ℝ) = |((u i - v i : ℤ) : ℝ)| := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 3)) Finset.univ_nonempty
    fun i => (u i - v i).natAbs
  refine ⟨i, ?_⟩
  rw [supDist, hi, Nat.cast_natAbs, Int.cast_abs]

/-- The strict block test at the orders `q eᵢ` (`i = 1, 2, 3`) gives `‖A_{xy}‖ ≤ b γ_q / d^q` at distance `≥ d`
(proof of Lemma 13.8, (13.19)). -/
lemma farBlocks_of_test {γ : ℕ → ℝ} {q : ℕ} {b d : ℝ} (hγ : 0 < γ q) (hd : 0 < d)
    (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (h : ∀ i : Fin 3, ∀ x y : Λ, matOpNorm (block (orbDisplaceNorm γ (Pi.single i q) A) x y) < b) :
    FarBlocks d (b * γ q / d ^ q) A := by
  intro x y hxy
  obtain ⟨i, hi⟩ := exists_coord_supDist x.1 y.1
  have e : block (orbDisplaceNorm γ (Pi.single i q) A) x y =
      (((γ q)⁻¹ * ((x.1 i - y.1 i : ℤ) : ℝ) ^ q : ℝ) : ℂ) • block A x y := by
    ext a c
    simp only [block, orbDisplaceNorm, orbDisplace, multiIndexAbs_single, QD.Lib.displacementMonomial_single,
      Matrix.smul_apply, smul_eq_mul, Pi.sub_apply]
    push_cast
    ring
  have h1 := h i x y
  rw [QD.Lib.ResidualBox.matOpNorm_eq, e, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_inv,
    abs_of_pos hγ, abs_pow, ← hi] at h1
  have hdq : d ^ q ≤ ((supDist x.1 y.1 : ℕ) : ℝ) ^ q := pow_le_pow_left₀ hd.le hxy q
  have hdq0 : 0 < d ^ q := pow_pos hd q
  rw [le_div_iff₀ hdq0]
  have h2 : ‖block A x y‖ * ((supDist x.1 y.1 : ℕ) : ℝ) ^ q < b * γ q := by
    have := (mul_lt_mul_iff_of_pos_left (inv_pos.2 hγ)).1 (by
      calc (γ q)⁻¹ * (‖block A x y‖ * ((supDist x.1 y.1 : ℕ) : ℝ) ^ q)
          = (γ q)⁻¹ * ((supDist x.1 y.1 : ℕ) : ℝ) ^ q * ‖block A x y‖ := by ring
        _ < b := h1
        _ = (γ q)⁻¹ * (b * γ q) := by field_simp)
    exact this
  calc ‖block A x y‖ * d ^ q ≤ ‖block A x y‖ * ((supDist x.1 y.1 : ℕ) : ℝ) ^ q :=
        mul_le_mul_of_nonneg_left hdq (norm_nonneg _)
    _ ≤ b * γ q := h2.le

/-! ### Rules -/

lemma FarBlocks.mono {d d' F F' : ℝ} {A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (h : FarBlocks d F A) (hd : d ≤ d')
    (hF : F ≤ F') : FarBlocks d' F' A :=
  fun x y hxy => (h x y (hd.trans hxy)).trans hF

lemma FarBlocks.conjTranspose {d F : ℝ} {A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (h : FarBlocks d F A) :
    FarBlocks d F Aᴴ := fun x y hxy => by
  rw [norm_block_conjTranspose]
  exact h y x (by rwa [QD.Lib.SupDist.supDist_comm])

/-- A far block of the left factor gives the far entries of `𝒳(A, B)`. -/
lemma FarBlocks.twoRes_left (hM : 1 ≤ M) {d F : ℝ} {A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (h : FarBlocks d F A)
    (B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : FarEntries d (F * ‖B‖) (twoRes A B) := fun x y hxy =>
  (norm_twoRes_le_blocks hM A B x y).trans
    (mul_le_mul (h x y hxy) (QD.Lib.norm_block_le B y x) (norm_nonneg _) ((norm_nonneg _).trans (h x y hxy)))

/-- A far block of the right factor gives the far entries of `𝒳(A, B)`. -/
lemma FarBlocks.twoRes_right (hM : 1 ≤ M) {d F : ℝ} {B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (h : FarBlocks d F B)
    (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : FarEntries d (‖A‖ * F) (twoRes A B) := fun x y hxy =>
  (norm_twoRes_le_blocks hM A B x y).trans
    (mul_le_mul (QD.Lib.norm_block_le A x y) (h y x (by rwa [QD.Lib.SupDist.supDist_comm])) (norm_nonneg _)
      (norm_nonneg _))

lemma FarEntries.add {d F F' : ℝ} {Z Z' : Matrix Λ Λ ℂ} (h : FarEntries d F Z) (h' : FarEntries d F' Z') :
    FarEntries d (F + F') (Z + Z') := fun x y hxy =>
  (norm_add_le _ _).trans (add_le_add (h x y hxy) (h' x y hxy))

lemma FarEntries.neg {d F : ℝ} {Z : Matrix Λ Λ ℂ} (h : FarEntries d F Z) : FarEntries d F (-Z) := fun x y hxy => by
  rw [Matrix.neg_apply, norm_neg]
  exact h x y hxy

lemma FarEntries.sub {d F F' : ℝ} {Z Z' : Matrix Λ Λ ℂ} (h : FarEntries d F Z) (h' : FarEntries d F' Z') :
    FarEntries d (F + F') (Z - Z') := by
  rw [sub_eq_add_neg]
  exact h.add h'.neg

lemma FarEntries.sum {β : Type*} (s : Finset β) {d : ℝ} {F : β → ℝ} {Z : β → Matrix Λ Λ ℂ}
    (h : ∀ i ∈ s, FarEntries d (F i) (Z i)) : FarEntries d (∑ i ∈ s, F i) (∑ i ∈ s, Z i) := fun x y hxy => by
  rw [Matrix.sum_apply]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => h i hi x y hxy)

/-! ### Products with a local middle factor -/

/-- The triangle inequality behind the sandwich rule: one outer leg of a path `x → u → v → y` with `|u - v|_∞ ≤ 1`
has length at least `d` if `|x - y|_∞ ≥ 2d + 1`. -/
lemma far_leg {d : ℝ} {x u v y : Λ} (huv : supDist u.1 v.1 ≤ 1) (hxy : 2 * d + 1 ≤ (supDist x.1 y.1 : ℝ)) :
    d ≤ (supDist x.1 u.1 : ℝ) ∨ d ≤ (supDist v.1 y.1 : ℝ) := by
  by_contra hc
  push Not at hc
  have t1 := QD.Lib.Walk.supDist_triangle x.1 u.1 y.1
  have t2 := QD.Lib.Walk.supDist_triangle u.1 v.1 y.1
  have t3 : (supDist x.1 y.1 : ℝ) ≤ supDist x.1 u.1 + supDist u.1 v.1 + supDist v.1 y.1 := by
    exact_mod_cast (t1.trans (Nat.add_le_add_left t2 _)).trans_eq (by ring)
  have t4 : (supDist u.1 v.1 : ℝ) ≤ 1 := by exact_mod_cast huv
  linarith

/-- The term bound of the sandwich rule. -/
lemma sandwich_term_le {d F : ℝ} (hF : 0 ≤ F) {A V C : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hA : FarBlocks d F A)
    (hC : FarBlocks d F C) (hV : LocalOrb V) {x y : Λ} (hxy : 2 * d + 1 ≤ (supDist x.1 y.1 : ℝ)) (u v : Λ) :
    ‖block A x u * block V u v * block C v y‖ ≤ F * ‖V‖ * (‖A‖ + ‖C‖) := by
  have hR : 0 ≤ F * ‖V‖ * (‖A‖ + ‖C‖) := by positivity
  by_cases h0 : block V u v = 0
  · rw [h0, mul_zero, zero_mul, norm_zero]
    exact hR
  have hn : ‖block A x u * block V u v * block C v y‖ ≤ ‖block A x u‖ * ‖block V u v‖ * ‖block C v y‖ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
  have hVn : ‖block V u v‖ ≤ ‖V‖ := QD.Lib.norm_block_le V u v
  rcases far_leg (hV u v h0) hxy with h | h
  · calc _ ≤ _ := hn
      _ ≤ F * ‖V‖ * ‖C‖ := mul_le_mul (mul_le_mul (hA x u h) hVn (norm_nonneg _) hF)
          (QD.Lib.norm_block_le C v y) (norm_nonneg _) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) (by positivity)
  · calc _ ≤ _ := hn
      _ ≤ ‖A‖ * ‖V‖ * F := mul_le_mul (mul_le_mul (QD.Lib.norm_block_le A x u) hVn (norm_nonneg _) (norm_nonneg _))
          (hC v y h) (norm_nonneg _) (by positivity)
      _ = F * ‖V‖ * ‖A‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) (by positivity)

/-- The sandwich rule: `A V C` with a local middle factor has far blocks at distance `2d + 1`. -/
lemma FarBlocks.sandwich {d F : ℝ} (hF : 0 ≤ F) {A V C : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hA : FarBlocks d F A)
    (hC : FarBlocks d F C) (hV : LocalOrb V) :
    FarBlocks (2 * d + 1) ((Λ.card : ℝ) ^ 2 * (F * ‖V‖ * (‖A‖ + ‖C‖))) (A * V * C) := by
  intro x y hxy
  have e : block (A * V * C) x y = ∑ v, ∑ u, block A x u * block V u v * block C v y := by
    rw [QD.Lib.BlockSum.block_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [QD.Lib.BlockSum.block_mul, Finset.sum_mul]
  rw [e]
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun u _ => sandwich_term_le hF hA hC hV hxy u v))).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  ring

/-- The sandwich rule for site matrices. -/
lemma FarEntries.sandwich {d F : ℝ} (hF : 0 ≤ F) {X Z Y : Matrix Λ Λ ℂ} (hX : FarEntries d F X)
    (hY : FarEntries d F Y) (hZ : LocalSite Z) :
    FarEntries (2 * d + 1) ((Λ.card : ℝ) ^ 2 * (F * ‖Z‖ * (‖X‖ + ‖Y‖))) (X * Z * Y) := by
  intro x y hxy
  have hR : 0 ≤ F * ‖Z‖ * (‖X‖ + ‖Y‖) := by positivity
  have hterm : ∀ u v : Λ, ‖X x u * Z u v * Y v y‖ ≤ F * ‖Z‖ * (‖X‖ + ‖Y‖) := by
    intro u v
    by_cases h0 : Z u v = 0
    · rw [h0, mul_zero, zero_mul, norm_zero]
      exact hR
    have hn : ‖X x u * Z u v * Y v y‖ = ‖X x u‖ * ‖Z u v‖ * ‖Y v y‖ := by rw [norm_mul, norm_mul]
    have hZn := QD.Lib.Walk.norm_entry_le_norm Z u v
    rw [hn]
    rcases far_leg (hZ u v h0) hxy with h | h
    · calc _ ≤ F * ‖Z‖ * ‖Y‖ := mul_le_mul (mul_le_mul (hX x u h) hZn (norm_nonneg _) hF)
            (QD.Lib.Walk.norm_entry_le_norm Y v y) (norm_nonneg _) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) (by positivity)
    · calc _ ≤ ‖X‖ * ‖Z‖ * F := mul_le_mul (mul_le_mul (QD.Lib.Walk.norm_entry_le_norm X x u) hZn (norm_nonneg _)
            (norm_nonneg _)) (hY v y h) (norm_nonneg _) (by positivity)
        _ = F * ‖Z‖ * ‖X‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) (by positivity)
  have e : (X * Z * Y) x y = ∑ v, ∑ u, X x u * Z u v * Y v y := by
    simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [e]
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun u _ => hterm u v))).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  ring

/-! ### Norms from entries -/

/-- `‖Z‖ ≤ |Λ| e` if every entry has modulus at most `e`. -/
lemma norm_le_card_mul_of_entries {Z : Matrix Λ Λ ℂ} {e : ℝ} (he : 0 ≤ e) (h : ∀ x y, ‖Z x y‖ ≤ e) :
    ‖Z‖ ≤ Λ.card * e := by
  have h1 := QD.Lib.MatrixNorms.norm_sq_le_sum Z
  have h2 : ∑ x, ∑ y, ‖Z x y‖ ^ 2 ≤ ((Λ.card : ℝ) * e) ^ 2 := by
    calc _ ≤ ∑ _x : Λ, ∑ _y : Λ, e ^ 2 :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => pow_le_pow_left₀ (norm_nonneg _) (h x y) 2
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
          ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (h1.trans h2)

/-- `𝒱(B) ≤ ∑ᵢ ‖Bᵢ‖²`. -/
lemma familyVariance_le_sum_sq {ι : Type*} [Fintype ι] (B : ι → Matrix Λ Λ ℂ) :
    familyVariance B ≤ ∑ i, ‖B i‖ ^ 2 := by
  unfold familyVariance
  rw [QD.Lib.ResidualBox.matOpNorm_eq, QD.Lib.ResidualBox.matOpNorm_eq]
  refine max_le ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_))
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_))
  · refine (norm_mul_le _ _).trans_eq ?_
    rw [Matrix.l2_opNorm_conjTranspose, sq]
  · refine (norm_mul_le _ _).trans_eq ?_
    rw [Matrix.l2_opNorm_conjTranspose, sq]

end QD.M8DampingClaim
