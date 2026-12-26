module

public import QD.Lib.DistanceMultiplier
public import QD.Lib.RandomTwo.ClauseTwo
public import QD.Lib.MatrixCalculus
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Lemma 20.5: the dyadic distance cutoffs of the commutator (Step 2)

The commutator `[Ψ_q, T]` has the entries `(e^{iq·x/r} - e^{iq·y/r}) T_xy`; its pieces at
the distances `|x - y| ∼ 2^j` are bounded operators of norm at most `C (2^j/r) |q| ‖T‖`, and their partial sums converge to the
commutator in the weak sense.
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace RealInnerProductSpace ContDiff

namespace QD.IncrementsCharacter

open QD.Lib.ColumnParseval QD.Lib.DistanceMultiplier QD.Lib.MatrixCalculus

variable {M : ℕ}

/-! ### The cutoff functions -/

/-- The smooth bump equal to one on the unit ball and zero outside the ball of radius two. -/
noncomputable def zeta : ContDiffBump (0 : R3) :=
  ⟨1, 2, one_pos, one_lt_two⟩

/-- The shape of the `j`-th dyadic piece. -/
noncomputable def mshape (j : ℕ) (v : R3) : ℂ :=
  if j = 0 then (zeta v : ℂ) else ((zeta v - zeta ((2 : ℝ) • v) : ℝ) : ℂ)

/-- The weight of the `j`-th dyadic piece at the separation `v`. -/
noncomputable def wt (j : ℕ) (v : R3) : ℂ :=
  mshape j (((2 : ℝ) ^ j)⁻¹ • v)

lemma zeta_one {v : R3} (h : ‖v‖ ≤ 1) : zeta v = 1 :=
  zeta.one_of_mem_closedBall (by rw [Metric.mem_closedBall, dist_zero_right]; exact h)

lemma zeta_zero {v : R3} (h : 2 ≤ ‖v‖) : zeta v = 0 :=
  zeta.zero_of_le_dist (by rw [dist_zero_right]; exact h)

lemma norm_inv_two_pow_smul (j : ℕ) (v : R3) : ‖((2 : ℝ) ^ j)⁻¹ • v‖ = ‖v‖ / 2 ^ j := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (pow_nonneg zero_le_two _)), inv_mul_eq_div]

lemma norm_two_smul' (v : R3) : ‖(2 : ℝ) • v‖ = 2 * ‖v‖ := by
  rw [norm_smul, Real.norm_of_nonneg zero_le_two]

lemma sum_wt (n : ℕ) (v : R3) : ∑ j ∈ Finset.range (n + 1), wt j v = (zeta (((2 : ℝ) ^ n)⁻¹ • v) : ℂ) := by
  induction n with
  | zero => rw [Finset.sum_range_one, wt, mshape, ite_eq_left rfl]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, wt, mshape, ite_eq_right (Nat.succ_ne_zero n)]
    have e : (2 : ℝ) • ((2 : ℝ) ^ (n + 1))⁻¹ • v = ((2 : ℝ) ^ n)⁻¹ • v := by
      rw [smul_smul]
      congr 1
      rw [pow_succ]
      field_simp
    rw [e]
    push_cast
    ring

lemma norm_mshape_le (j : ℕ) (v : R3) : ‖mshape j v‖ ≤ 1 := by
  rw [mshape]
  split_ifs
  · rw [Complex.norm_real, Real.norm_of_nonneg zeta.nonneg]
    exact zeta.le_one
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    have h1 := zeta.nonneg (x := v)
    have h2 := zeta.le_one (x := v)
    have h3 := zeta.nonneg (x := (2 : ℝ) • v)
    have h4 := zeta.le_one (x := (2 : ℝ) • v)
    exact ⟨by linarith, by linarith⟩

lemma norm_lt_of_wt_ne {j : ℕ} {v : R3} (h : wt j v ≠ 0) : ‖v‖ < 2 ^ (j + 1) := by
  refine not_le.1 fun hv => h ?_
  have h2 : 2 ≤ ‖((2 : ℝ) ^ j)⁻¹ • v‖ := by
    rw [norm_inv_two_pow_smul, le_div_iff₀ (pow_pos two_pos _), ← pow_succ']
    exact hv
  have h4 : 2 ≤ ‖(2 : ℝ) • ((2 : ℝ) ^ j)⁻¹ • v‖ := by
    rw [norm_two_smul']
    linarith
  rw [wt, mshape, zeta_zero h2, zeta_zero h4]
  simp

lemma lt_norm_of_wt_ne {j : ℕ} (hj : j ≠ 0) {v : R3} (h : wt j v ≠ 0) : (2 : ℝ) ^ (j - 1) < ‖v‖ := by
  refine not_le.1 fun hv => h ?_
  have e : (2 : ℝ) ^ j = 2 * 2 ^ (j - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have h2 : ‖((2 : ℝ) ^ j)⁻¹ • v‖ ≤ 1 / 2 := by
    rw [norm_inv_two_pow_smul, div_le_iff₀ (pow_pos two_pos _), e]
    linarith
  have h4 : ‖(2 : ℝ) • ((2 : ℝ) ^ j)⁻¹ • v‖ ≤ 1 := by
    rw [norm_two_smul']
    linarith
  rw [wt, mshape, ite_eq_right hj, zeta_one (h2.trans (by norm_num)), zeta_one h4, sub_self, Complex.ofReal_zero]

/-! ### The multiplier `Ψ_q` -/

/-- The phase `e^{iq·x/r}`. -/
noncomputable def ph (q : R3) (r : ℝ) (x : Site) : ℂ :=
  Complex.exp (Complex.I * (⟪q, r⁻¹ • Site.toE x⟫ : ℝ))

lemma norm_ph (q : R3) (r : ℝ) (x : Site) : ‖ph q r x‖ = 1 := by
  rw [ph, mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

lemma inner_basis_phase (q : R3) (r : ℝ) (v : Hil M) (a : Site × Fin M) :
    ⟪basisVec a.1 a.2, phaseMultiplier M q r v⟫_ℂ = ph q r a.1 * ⟪basisVec a.1 a.2, v⟫_ℂ := by
  rw [inner_basisVec_left, inner_basisVec_left]
  exact siteMultiplier_apply (fun x => (norm_ph q r x).le) v _

lemma phase_basis (q : R3) (r : ℝ) (b : Site × Fin M) :
    phaseMultiplier M q r (basisVec b.1 b.2) = ph q r b.1 • (basisVec b.1 b.2 : Hil M) := by
  ext a
  have h : (phaseMultiplier M q r (basisVec b.1 b.2) : Site × Fin M → ℂ) a =
      ph q r a.1 * (basisVec b.1 b.2 : Hil M) a := siteMultiplier_apply (fun x => (norm_ph q r x).le) _ a
  rw [h, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hab : a = b
  · rw [hab]
  · have h0 : (basisVec b.1 b.2 : Hil M) a = 0 := by
      rw [basisVec, lp.single_apply_ne]
      exact hab
    rw [h0, mul_zero, mul_zero]

lemma entry_commutator (q : R3) (r : ℝ) (T : Hil M →L[ℂ] Hil M) (a b : Site × Fin M) :
    ⟪basisVec a.1 a.2, (phaseMultiplier M q r ∘L T - T ∘L phaseMultiplier M q r) (basisVec b.1 b.2)⟫_ℂ =
      (ph q r a.1 - ph q r b.1) * ⟪basisVec a.1 a.2, T (basisVec b.1 b.2)⟫_ℂ := by
  rw [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, inner_sub_right, inner_basis_phase,
    phase_basis, map_smul, inner_smul_right]
  ring

/-! ### Strong convergence of the cutoffs -/

/-- Uniformly bounded operators whose entries are eventually those of `T` (times factors of modulus at most one) converge
strongly to `T`. -/
lemma tendsto_of_entries (C : ℕ → Hil M →L[ℂ] Hil M) (T : Hil M →L[ℂ] Hil M) (B : ℝ) (hB : ∀ n, ‖C n‖ ≤ B)
    (φ : ℕ → Site × Fin M → Site × Fin M → ℂ)
    (hC : ∀ n a b, ⟪basisVec a.1 a.2, C n (basisVec b.1 b.2)⟫_ℂ =
      φ n a b * ⟪basisVec a.1 a.2, T (basisVec b.1 b.2)⟫_ℂ)
    (hφ1 : ∀ n a b, ‖φ n a b‖ ≤ 1) (hφ : ∀ a b, ∀ᶠ n in atTop, φ n a b = 1) (v : Hil M) :
    Tendsto (fun n => C n v) atTop (𝓝 (T v)) := by
  have hbasis : ∀ b : Site × Fin M, Tendsto (fun n => C n (basisVec b.1 b.2)) atTop (𝓝 (T (basisVec b.1 b.2))) := by
    intro b
    set w : Hil M := T (basisVec b.1 b.2) with hw
    have hsum : Summable fun a : Site × Fin M => ‖(w : Site × Fin M → ℂ) a‖ ^ 2 := by
      have h := lp.hasSum_norm (p := 2) (by norm_num) w
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
      exact h.summable
    have key : ∀ n, ‖C n (basisVec b.1 b.2) - w‖ ^ 2 =
        ∑' a : Site × Fin M, ‖(φ n a b - 1) * (w : Site × Fin M → ℂ) a‖ ^ 2 := by
      intro n
      have h := lp.hasSum_norm (p := 2) (by norm_num) (C n (basisVec b.1 b.2) - w)
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
      rw [← h.tsum_eq]
      refine tsum_congr fun a => ?_
      rw [lp.coeFn_sub, Pi.sub_apply, sub_mul, one_mul]
      congr 2
      have e := hC n a b
      rw [inner_basisVec_left, inner_basisVec_left] at e
      rw [e]
    have hlim : Tendsto (fun n => ∑' a : Site × Fin M, ‖(φ n a b - 1) * (w : Site × Fin M → ℂ) a‖ ^ 2) atTop
        (𝓝 (∑' _ : Site × Fin M, (0 : ℝ))) := by
      refine tendsto_tsum_of_dominated_convergence (bound := fun a => 4 * ‖(w : Site × Fin M → ℂ) a‖ ^ 2)
        (hsum.mul_left 4) (fun a => ?_) (Eventually.of_forall fun n a => ?_)
      · refine tendsto_const_nhds.congr' ((hφ a b).mono fun n hn => ?_)
        dsimp only
        rw [hn, sub_self, zero_mul, norm_zero, sq, mul_zero]
      · rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have h2 : ‖φ n a b - 1‖ ≤ 2 := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_one]
          linarith [hφ1 n a b]
        exact (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans_eq (by norm_num)
    rw [tsum_zero] at hlim
    have h2 := hlim.congr fun n => (key n).symm
    have h3 := h2.sqrt
    rw [Real.sqrt_zero] at h3
    exact tendsto_iff_norm_sub_tendsto_zero.2 (h3.congr fun n => Real.sqrt_sq (norm_nonneg _))
  have hfin : ∀ F : Finset (Site × Fin M), ∀ z : Site × Fin M → ℂ,
      Tendsto (fun n => C n (∑ c ∈ F, z c • basisVec c.1 c.2)) atTop (𝓝 (T (∑ c ∈ F, z c • basisVec c.1 c.2))) := by
    intro F z
    simp only [map_sum, map_smul]
    exact tendsto_finsetSum _ fun c _ => (hbasis c).const_smul _
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  set D : ℝ := B + ‖T‖ + 1 with hD
  have hD0 : 0 < D := by positivity
  have hv := hasSum_coord v
  obtain ⟨F, hF⟩ := ((Metric.tendsto_nhds.1 hv) (ε / (2 * D)) (by positivity)).exists
  set vF : Hil M := ∑ c ∈ F, (v : Site × Fin M → ℂ) c • basisVec c.1 c.2 with hvF
  rw [dist_eq_norm] at hF
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hfin F fun c => (v : Site × Fin M → ℂ) c) (ε / 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  rw [dist_eq_norm, ← hvF] at h1
  rw [dist_eq_norm]
  have e : C n v - T v = C n (v - vF) + (C n vF - T vF) + T (vF - v) := by
    rw [map_sub, map_sub]
    abel
  have h2 : ‖C n (v - vF)‖ ≤ B * ‖vF - v‖ := by
    rw [norm_sub_rev vF]
    exact ((C n).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hB n) (norm_nonneg _))
  have h3 : ‖T (vF - v)‖ ≤ ‖T‖ * ‖vF - v‖ := T.le_opNorm _
  have h4 : (B + ‖T‖) * ‖vF - v‖ ≤ ε / 2 := by
    refine (mul_le_mul (show B + ‖T‖ ≤ D by rw [hD]; linarith) hF.le (norm_nonneg _) hD0.le).trans_eq ?_
    field_simp
  rw [e]
  refine (norm_add₃_le).trans_lt ?_
  rw [add_mul] at h4
  linarith

/-! ### The dyadic pieces -/

lemma contDiff_zetaC : ContDiff ℝ ∞ fun v : R3 => (zeta v : ℂ) :=
  Complex.ofRealCLM.contDiff.comp zeta.contDiff

lemma hasCompactSupport_zetaC : HasCompactSupport fun v : R3 => (zeta v : ℂ) :=
  zeta.hasCompactSupport.comp_left Complex.ofReal_zero

lemma contDiff_mshape (j : ℕ) : ContDiff ℝ ∞ (mshape j) := by
  unfold mshape
  split_ifs
  · exact contDiff_zetaC
  · exact Complex.ofRealCLM.contDiff.comp (zeta.contDiff.sub (zeta.contDiff.comp (contDiff_id.const_smul (2 : ℝ))))

lemma hasCompactSupport_mshape (j : ℕ) : HasCompactSupport (mshape j) := by
  unfold mshape
  split_ifs
  · exact hasCompactSupport_zetaC
  · have h2 : HasCompactSupport fun v : R3 => zeta ((2 : ℝ) • v) :=
      zeta.hasCompactSupport.comp_smul (two_ne_zero' ℝ)
    exact (zeta.hasCompactSupport.sub h2).comp_left (g := ((↑) : ℝ → ℂ)) Complex.ofReal_zero

/-- The norm bounds of the pieces, with one constant. -/
lemma exists_shape_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ (j M : ℕ) (R : ℝ) (p : R3) (T : Hil M →L[ℂ] Hil M),
    ∃ C : Hil M →L[ℂ] Hil M, ‖C‖ ≤ K * ‖p‖ * ‖T‖ ∧ ∀ a b : Site × Fin M,
      ⟪basisVec a.1 a.2, C (basisVec b.1 b.2)⟫_ℂ =
        (Complex.exp (Complex.I * (⟪p, R⁻¹ • (Site.toE a.1 - Site.toE b.1)⟫ : ℝ)) - 1) *
          mshape j (R⁻¹ • (Site.toE a.1 - Site.toE b.1)) * ⟪basisVec a.1 a.2, T (basisVec b.1 b.2)⟫_ℂ := by
  obtain ⟨K₀, h0, H0⟩ := exists_multiplier_character (contDiff_mshape 0) (hasCompactSupport_mshape 0)
  obtain ⟨K₁, h1, H1⟩ := exists_multiplier_character (contDiff_mshape 1) (hasCompactSupport_mshape 1)
  refine ⟨max K₀ K₁, h0.trans (le_max_left _ _), fun j M R p T => ?_⟩
  have mono : ∀ K : ℝ, K ≤ max K₀ K₁ → K * ‖p‖ * ‖T‖ ≤ max K₀ K₁ * ‖p‖ * ‖T‖ := fun K h =>
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (norm_nonneg _)) (norm_nonneg _)
  by_cases hj : j = 0
  · rw [hj]
    obtain ⟨C, hC, he⟩ := H0 M R p T
    exact ⟨C, hC.trans (mono _ (le_max_left _ _)), he⟩
  · have e : mshape j = mshape 1 := by
      funext v
      rw [mshape, mshape, ite_eq_right hj, ite_eq_right one_ne_zero]
    rw [e]
    obtain ⟨C, hC, he⟩ := H1 M R p T
    exact ⟨C, hC.trans (mono _ (le_max_right _ _)), he⟩

/-- **The dyadic pieces of the commutator** (proof of Lemma 20.5). -/
lemma exists_pieces : ∃ K : ℝ, 0 ≤ K ∧ ∀ (M : ℕ) (r : ℝ), 0 < r → ∀ (q : R3) (T : Hil M →L[ℂ] Hil M),
    ∃ B : ℕ → Hil M →L[ℂ] Hil M, (∀ j, ‖B j‖ ≤ K * (2 ^ j / r) * ‖q‖ * ‖T‖) ∧
      (∀ j (a b : Site × Fin M), ⟪basisVec a.1 a.2, B j (basisVec b.1 b.2)⟫_ℂ =
        (ph q r a.1 - ph q r b.1) * wt j (Site.toE a.1 - Site.toE b.1) *
          ⟪basisVec a.1 a.2, T (basisVec b.1 b.2)⟫_ℂ) ∧
      ∀ u v : Hil M, Tendsto (fun n => ⟪u, (∑ j ∈ Finset.range (n + 1), B j) v⟫_ℂ) atTop
        (𝓝 ⟪u, (phaseMultiplier M q r ∘L T - T ∘L phaseMultiplier M q r) v⟫_ℂ) := by
  obtain ⟨K, hK0, hK⟩ := exists_shape_bound
  obtain ⟨Kz, hz0, hz⟩ := exists_multiplier contDiff_zetaC hasCompactSupport_zetaC
  refine ⟨K, hK0, fun M r hr q T => ?_⟩
  have h2 : ∀ j : ℕ, (0 : ℝ) < 2 ^ j := fun j => pow_pos two_pos j
  choose C hC hCe using fun j : ℕ => hK j M ((2 : ℝ) ^ j) (((2 : ℝ) ^ j / r) • q) T
  set Ps := phaseMultiplier M q r with hPs
  set B : ℕ → Hil M →L[ℂ] Hil M := fun j => C j ∘L Ps with hBd
  have hent : ∀ j (a b : Site × Fin M), ⟪basisVec a.1 a.2, B j (basisVec b.1 b.2)⟫_ℂ =
      (ph q r a.1 - ph q r b.1) * wt j (Site.toE a.1 - Site.toE b.1) *
        ⟪basisVec a.1 a.2, T (basisVec b.1 b.2)⟫_ℂ := by
    intro j a b
    have e1 : B j (basisVec b.1 b.2) = ph q r b.1 • C j (basisVec b.1 b.2) := by
      rw [hBd]
      dsimp only
      rw [ContinuousLinearMap.comp_apply, hPs, phase_basis, map_smul]
    have e2 : ph q r a.1 = ph q r b.1 * Complex.exp (Complex.I *
        (⟪((2 : ℝ) ^ j / r) • q, ((2 : ℝ) ^ j)⁻¹ • (Site.toE a.1 - Site.toE b.1)⟫ : ℝ)) := by
      rw [ph, ph, ← Complex.exp_add, ← mul_add, ← Complex.ofReal_add]
      congr 3
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, inner_sub_right]
      have := (h2 j).ne'
      have := hr.ne'
      field_simp
      ring
    rw [e1, inner_smul_right, hCe j a b, e2, wt]
    ring
  refine ⟨B, fun j => ?_, hent, fun u v => ?_⟩
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine (mul_le_mul (hC j) (QD.Lib.RandomTwo.norm_phaseMultiplier_le q r) (norm_nonneg _)
      (by positivity)).trans_eq ?_
    rw [mul_one, norm_smul, Real.norm_of_nonneg (div_nonneg (h2 j).le hr.le)]
    ring
  choose D hD hDe using fun n : ℕ => hz M ((2 : ℝ) ^ n) T
  have hsum : ∀ n, ∑ j ∈ Finset.range (n + 1), B j = Ps ∘L D n - D n ∘L Ps := by
    intro n
    refine ext_entries fun a b => ?_
    rw [hPs, entry_commutator, hDe n a b, ← sum_wt n, sum_apply, inner_sum,
      Finset.sum_congr rfl fun j _ => hent j a b, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hstrong : ∀ z : Hil M, Tendsto (fun n => D n z) atTop (𝓝 (T z)) := by
    refine tendsto_of_entries D T (Kz * ‖T‖) hD
      (fun n a b => (zeta (((2 : ℝ) ^ n)⁻¹ • (Site.toE a.1 - Site.toE b.1)) : ℂ)) hDe (fun n a b => ?_) fun a b => ?_
    · rw [Complex.norm_real, Real.norm_of_nonneg zeta.nonneg]
      exact zeta.le_one
    · have h := (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))).eventually_ge_atTop
        ‖Site.toE a.1 - Site.toE b.1‖
      refine h.mono fun n hn => ?_
      rw [zeta_one, Complex.ofReal_one]
      rw [norm_inv_two_pow_smul, div_le_one (h2 n)]
      exact hn
  have l1 : Tendsto (fun n => ⟪u, Ps (D n v)⟫_ℂ) atTop (𝓝 ⟪u, Ps (T v)⟫_ℂ) :=
    ((innerSL ℂ u).continuous.comp Ps.continuous).continuousAt.tendsto.comp (hstrong v)
  have l2 : Tendsto (fun n => ⟪u, D n (Ps v)⟫_ℂ) atTop (𝓝 ⟪u, T (Ps v)⟫_ℂ) :=
    (innerSL ℂ u).continuous.continuousAt.tendsto.comp (hstrong (Ps v))
  have l := l1.sub l2
  rw [← inner_sub_right] at l
  refine l.congr fun n => ?_
  rw [hsum n, sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, inner_sub_right]

end QD.IncrementsCharacter
