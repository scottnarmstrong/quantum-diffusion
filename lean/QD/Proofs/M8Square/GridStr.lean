module

public import QD.Proofs.M8Square.GridVal
public import QD.Proofs.M8Square.PreStar
public import QD.Proofs.M8Square.GridInt
public import QD.Lib.PersistShared

/-!
# Lemma 13.10, item (1''): the stretch bounds of the concrete grid

On `GridData`: the stretch constants `D`, `β` (`gridDr`, `gridBe`) and their sums (`GridInt`), the stretch bounds of
`stretch_pack` in the form of `GridPart.hstrB` (`str_z`), the bound `K₀ = (1 + C_f)36n_obs⁵` before the start of the stop of `j`
(`pre`: `phi_le_of_good` on the live states, `h_j ≤ n_obs` there since the hit time `h_j = n_obs` is a grid point), the bound of
`Vset` (`bdd`) and the start bound (`start`: the value before `i₀(j)` is `≤ K₀`).
-/

@[expose] public section

open MeasureTheory Finset
open scoped NNReal

namespace QD.M8Square

open QD.Lib.M8Stretch QD.Lib.RegularStop QD.Lib.M8SquareShared

variable {d : Det} {Kc : DriftConsts}

lemma height_le_of_le_hit (hn : NumHyp d Kc) (j : ℕ) {u : ℝ} (hu : u ≤ hitTime d.ℓ d.nobs j) :
    heightLength (1 - u) (M8.eta d.ℓ j) ≤ d.nobs := by
  have hn0 : 0 < d.nobs := by linarith [hn.hn1]
  have hpos : 0 < d.nobs ^ (-2 : ℝ) := Real.rpow_pos_of_pos hn0 _
  have h1 : d.nobs ^ (-2 : ℝ) ≤ 1 - u + M8.eta d.ℓ j := by unfold hitTime at hu; linarith
  unfold heightLength
  calc (1 - u + M8.eta d.ℓ j) ^ (-(1 / 2 : ℝ)) ≤ (d.nobs ^ (-2 : ℝ)) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hpos h1 (by norm_num)
    _ = d.nobs := by rw [← Real.rpow_mul hn0.le]; norm_num

lemma lt_hit_of_height_lt (hn : NumHyp d Kc) (j : ℕ) {u : ℝ} (hu : 0 < 1 - u + M8.eta d.ℓ j)
    (h : heightLength (1 - u) (M8.eta d.ℓ j) < d.nobs) : u < hitTime d.ℓ d.nobs j := by
  have hn0 : 0 < d.nobs := by linarith [hn.hn1]
  by_contra hc
  push Not at hc
  have h1 : 1 - u + M8.eta d.ℓ j ≤ d.nobs ^ (-2 : ℝ) := by unfold hitTime at hc; linarith
  have := Real.rpow_le_rpow_of_nonpos hu h1 (by norm_num : (-(1 / 2 : ℝ)) ≤ 0)
  rw [← Real.rpow_mul hn0.le] at this
  norm_num at this
  unfold heightLength at h
  linarith

lemma hit_mem_gridSet {j : ℕ} (hj : j ≤ d.jfin) (h1 : d.s₀ < hitTime d.ℓ d.nobs j) (h2 : hitTime d.ℓ d.nobs j < d.sFin) :
    hitTime d.ℓ d.nobs j ∈ gridSet d := by
  classical
  unfold gridSet
  exact mem_union_right _ (mem_filter.2 ⟨mem_image.2 ⟨j, mem_range.2 (by omega), rfl⟩, h1, h2⟩)

/-- **`h_j ≤ n_obs` on a stretch that starts below `n_obs`** (the hit time is a grid point). -/
lemma height_le_nobs (hn : NumHyp d Kc) {j : ℕ} (hj : j ≤ d.jfin) {k : ℕ}
    (hlt : heightLength (1 - gridA d k) (M8.eta d.ℓ j) < d.nobs) {u : ℝ} (hu : u ≤ gridA d (k + 1)) :
    heightLength (1 - u) (M8.eta d.ℓ j) ≤ d.nobs := by
  apply height_le_of_le_hit hn
  have hka := lt_hit_of_height_lt hn j (by linarith [gridA_lt_one hn k, hn.hη j]) hlt
  by_cases hT : d.sFin ≤ hitTime d.ℓ d.nobs j
  · exact hu.trans ((gridA_Icc hn (k + 1)).2.trans hT)
  · push Not at hT
    have := not_mem_between (i := k) (hit_mem_gridSet hj ((gridA_Icc hn k).1.trans_lt hka) hT)
    rw [← gridA_coe hn, ← gridA_coe hn] at this
    push Not at this
    exact hu.trans (this hka)

/-- **`φ_j ≤ K₀` on `stretchF` where `h_j ≤ n_obs`** (`phi_le_of_good`). -/
lemma val_le_K0 (hstab : QD.Stability.Stmt) (hD : DetHyp d) (hn : NumHyp d Kc) {j : ℕ} (hj : j ≤ d.jfin) {n : ℕ}
    {sa sb t : ℝ≥0} {H D : Matrix (d.Λ × Fin d.M) (d.Λ × Fin d.M) ℂ} (hsb : (sb : ℝ) ≤ 1)
    (hp : ((t : ℝ), (H : d.Λ × Fin d.M → d.Λ × Fin d.M → ℂ), (D : d.Λ × Fin d.M → d.Λ × Fin d.M → ℂ)) ∈
      stretchF d.c d.E d.ℓ d.ℓin d.μ n sa sb) (hh : heightLength (1 - t) (M8.eta d.ℓ j) ≤ d.nobs) :
    d.val Kc.Cf j t H ≤ (1 + Kc.Cf) * 36 * d.nobs ^ 5 := by
  have hcard : (d.Λobs.card : ℝ) ≤ d.nobs ^ 3 := by
    rw [QD.Lib.PersistShared.card_cube hD.hΛobs]
    push_cast
    exact le_rfl
  have := phi_le_of_good hstab hD.hc0 hD.hc1 hn.hbox hD.hcond hD.hdeg hn.hM hn.hCf.le hsb (hn.hη j)
    (mem_stretchF.1 hp j hj) hh d.Λobs hcard
  exact this.trans_eq (by ring)

lemma timeIntegral_le_of_le {f : ℝ≥0 → ℝ} {sa t sb : ℝ≥0} (h1 : sa ≤ t) (h2 : t ≤ sb)
    (hf : ∀ s : ℝ, (sa : ℝ) < s → s ≤ sb → 0 ≤ f s.toNNReal)
    (hi : IntervalIntegrable (fun s : ℝ => f s.toNNReal) volume sa sb) :
    timeIntegral f sa t ≤ timeIntegral f sa sb := by
  unfold timeIntegral
  exact intervalIntegral.integral_mono_interval le_rfl (NNReal.coe_le_coe.2 h1) (NNReal.coe_le_coe.2 h2)
    ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun s hs => hf s hs.1 hs.2)) hi

lemma height_nonneg (hn : NumHyp d Kc) (j : ℕ) {s : ℝ} (hs : s < 1) : 0 ≤ heightLength (1 - s) (M8.eta d.ℓ j) :=
  Real.rpow_nonneg (by linarith [hn.hη j]) _

lemma drift_nonneg (hn : NumHyp d Kc) (j : ℕ) {s : ℝ≥0} (hs : (s : ℝ) < 1) :
    0 ≤ stretchDrift Kc.Cf Kc.Ck (M8.radius d.ℓin) (M8.eta d.ℓ j) d.Λobs.card s := by
  have := height_nonneg hn j hs
  have := hn.hCf
  have : 0 < M8.radius d.ℓin := by linarith [hn.hR]
  unfold stretchDrift
  positivity

lemma beta0_nonneg (hn : NumHyp d Kc) : 0 ≤ beta0 d Kc := by
  have := hn.hCU
  have := hn.hCV
  have : 0 < M8.radius d.ℓin := by linarith [hn.hR]
  have : 0 < d.ℓin := by linarith [hn.one_le_ℓin]
  unfold beta0
  positivity

lemma rate_nonneg (hn : NumHyp d Kc) (j : ℕ) (s : ℝ≥0) :
    0 ≤ stretchRate Kc.Cf (beta0 d Kc) (M8.eta d.ℓ j) s := by
  have := beta0_nonneg hn
  have := hn.hCf
  unfold stretchRate
  positivity

/-- The integrated drift of stretch `i` from the start of the stop of `j`. -/
noncomputable def gridDr (d : Det) (Kc : DriftConsts) (j i : ℕ) : ℝ :=
  if gridI0 d j ≤ i then
    timeIntegral (stretchDrift Kc.Cf Kc.Ck (M8.radius d.ℓin) (M8.eta d.ℓ j) d.Λobs.card) (gridA d i) (gridA d (i + 1))
  else 0

/-- The integrated rate of stretch `i` from the start of the stop of `j`. -/
noncomputable def gridBe (d : Det) (Kc : DriftConsts) (j i : ℕ) : ℝ :=
  if gridI0 d j ≤ i then timeIntegral (stretchRate Kc.Cf (beta0 d Kc) (M8.eta d.ℓ j)) (gridA d i) (gridA d (i + 1)) else 0

lemma gridDr_nonneg (hn : NumHyp d Kc) (j i : ℕ) : 0 ≤ gridDr d Kc j i := by
  unfold gridDr
  split_ifs
  · exact timeIntegral_nonneg (gridA_mono (Nat.le_succ i)) fun s hs =>
      drift_nonneg hn j ((NNReal.coe_le_coe.2 hs).trans_lt (gridA_lt_one hn _))
  · exact le_rfl

lemma gridBe_nonneg (hn : NumHyp d Kc) (j i : ℕ) : 0 ≤ gridBe d Kc j i := by
  unfold gridBe
  split_ifs
  · exact timeIntegral_nonneg (gridA_mono (Nat.le_succ i)) fun s _ => rate_nonneg hn j s
  · exact le_rfl

lemma sum_gridDr_le (hD : DetHyp d) (hn : NumHyp d Kc) (j : ℕ) :
    ∑ i ∈ range (gridK d), gridDr d Kc j i ≤ DtotF d Kc := by
  have hn0 : 0 < d.nobs := by linarith [hn.hn1]
  refine (sum_stretchDrift_le (Ck := Kc.Ck) (R := M8.radius d.ℓin) (nb := d.Λobs.card) hn.hCf.le hn0 gridA_mono
    (gridI0_le d j) (fun i => by linarith [gridA_lt_one hn i, hn.hη j])
    (fun h => (gridI0_le_iff hn j h).1 le_rfl)).trans (le_of_eq ?_)
  unfold DtotF
  rw [QD.Lib.PersistShared.card_cube hD.hΛobs]
  push_cast
  field_simp

lemma sum_gridBe_le (hn : NumHyp d Kc) {j : ℕ} (hj : j ≤ d.jfin) :
    ∑ i ∈ range (gridK d), gridBe d Kc j i ≤ βtotF d Kc := by
  have hK : (gridA d (gridK d) : ℝ) = 1 - d.ℓ ^ (-2 : ℝ) := by
    rw [gridA_coe hn, grid_gridSet_K hn.one_le_ℓin hn.hs₀F.le le_rfl]
    rfl
  exact sum_stretchRate_le hn.hCf.le (beta0_nonneg hn) (by linarith [hn.hLℓ, hn.one_le_ℓin]) gridA_mono
    (gridI0_le d j) (fun i => by linarith [gridA_lt_one hn i, hn.hη j])
    (by linarith [(gridA_Icc hn (gridI0 d j)).1, hn.hs₀, hn.hη1 j hj]) (by rw [hK]; linarith [hn.hη j])

namespace GridData

variable {X : Setting d} (g : GridData X Kc) (hstab : QD.Stability.Stmt) (hD : DetHyp d) (hn : NumHyp d Kc)

lemma pack {k : ℕ} (hk : k < gridK d) :
    PackOut X Kc (g.N k) (g.E' k) (gridA d k) (gridA d (k + 1)) (gridStop X g.W' k) (g.ρ k) :=
  (g.hρ k).2.1 hk

lemma x_eq_pack {j : ℕ} (hj : j ≤ d.jfin) {i : ℕ} {ω : X.Ω} (hω : ω ∈ g.E' i) (hN : ω ∉ g.N₀) :
    gridX X Kc j i ω = packV X Kc (gridA d i) j (gridA d i) ω := by
  simp only [gridX, hj, ↓reduceIte]
  rw [xval_eq_of_mem_gridC X (g.off hN i) hω.2 Kc.Cf hj]
  unfold packV
  rw [freePath_start]
  rfl

lemma integral_x_eq {j : ℕ} (hj : j ≤ d.jfin) (i : ℕ) :
    ∫ ω, (g.E' i).indicator (gridX X Kc j i) ω ∂X.P' =
      ∫ ω, (g.E' i).indicator (packV X Kc (gridA d i) j (gridA d i)) ω ∂X.P' := by
  refine integral_congr_ae ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 g.null_N₀] with ω hω
  by_cases h : ω ∈ g.E' i
  · simp only [Set.indicator_of_mem h]
    exact g.x_eq_pack hj h hω
  · simp only [Set.indicator_of_notMem h]

include hn in
/-- **The stretch bound** (the second conjunct of `hstrB`; the first is the case `u = a_{k+1}`). -/
lemma str_z {B : ℝ} (hB0 : 0 ≤ B) (hV : ∀ v ∈ vset X.P' (gridK d) d.jfin g.E' (gridA d) g.w, v ≤ B) {j : ℕ}
    (hj : j ≤ d.jfin) {k : ℕ} (hik : gridI0 d j ≤ k) (hk : k < gridK d) {u : ℝ≥0}
    (hu : u ∈ Set.Icc (gridA d k) (gridA d (k + 1))) :
    ∫ ω, (g.E' k).indicator (g.z j k u) ω ∂X.P' ≤
      ∫ ω, (g.E' k).indicator (gridX X Kc j k) ω ∂X.P' + (gridDr d Kc j k + B * gridBe d Kc j k) := by
  have hP := ((g.pack hk).2.2.2.2 j hj u hu.1 hu.2).2.2 B hB0 fun s hs1 hs2 => by
    have e : g.w j k s = fun ω => if s ≤ g.ρ k ω then packV X Kc (gridA d k) j s ω else 0 :=
      funext (g.w_eq_pack hj k hs1.le)
    exact hV _ ⟨j, hj, k, hk, s, ⟨hs1.le, hs2.trans hu.2⟩, by rw [e]⟩
  have e2 : g.z j k u = fun ω => packV X Kc (gridA d k) j (min u (g.ρ k ω)) ω :=
    funext fun ω => by rw [g.z_eq_pack hj k u ω, min_eq_left hu.2, max_eq_right hu.1]
  rw [e2, g.integral_x_eq hj k]
  refine hP.trans (add_le_add_right ?_ _)
  have hb : ∀ i, (gridA d i : ℝ) < 1 + M8.eta d.ℓ j := fun i => by linarith [gridA_lt_one hn i, hn.hη j]
  simp only [gridDr, gridBe, hik, ↓reduceIte]
  refine add_le_add (timeIntegral_le_of_le hu.1 hu.2 (fun s _ hs => ?_)
    (intervalIntegrable_stretchDrift _ _ _ _ _ (hb k) (hb (k + 1))))
    (mul_le_mul_of_nonneg_left (timeIntegral_le_of_le hu.1 hu.2 (fun s _ _ => ?_)
      (intervalIntegrable_stretchRate _ _ _ (hb k) (hb (k + 1)))) hB0)
  · refine drift_nonneg hn j ?_
    rw [Real.coe_toNNReal']
    exact (max_le hs (gridA d (k + 1)).2).trans_lt (gridA_lt_one hn _)
  · exact rate_nonneg hn j _

include hstab hD hn in
/-- **Before the start of the stop of `j`, the values are at most `K₀`** (`hpre`). -/
lemma pre {j : ℕ} (hj : j ≤ d.jfin) {k : ℕ} (hk : k < gridK d) (hki : k < gridI0 d j) {u : ℝ≥0}
    (hu : u ∈ Set.Icc (gridA d k) (gridA d (k + 1))) :
    ∫ ω, (g.E' k).indicator (g.w j k u) ω ∂X.P' ≤ (1 + Kc.Cf) * 36 * d.nobs ^ 5 := by
  have := X.isProbabilityMeasure_P'
  have := hn.hCf
  have hlt : heightLength (1 - gridA d k) (M8.eta d.ℓ j) < d.nobs :=
    not_le.1 ((gridI0_le_iff hn j hk).not.1 (not_le.2 hki))
  rw [funext (g.w_eq_pack hj k hu.1)]
  refine integral_live_le (g.hF k).isNull (by positivity) fun ω hω hN hu' => ?_
  exact val_le_K0 hstab hD hn hj (gridA_lt_one hn (k + 1)).le ((g.pack hk).2.2.2.1 ω hω hN u hu.1 hu')
    (height_le_nobs hn hj hlt (NNReal.coe_le_coe.2 hu.2))

include hstab hD hn in
/-- **`Vset` is bounded** (`hbdd`). -/
lemma bdd : BddAbove (vset X.P' (gridK d) d.jfin g.E' (gridA d) g.w) := by
  have := X.isProbabilityMeasure_P'
  have hK : ∀ j ≤ d.jfin, ∃ K, 0 ≤ K ∧ ∀ (n : ℕ) (sa sb : ℝ≥0), M8.startTime d.ℓin ≤ sa → (sb : ℝ) ≤ 1 →
      ∀ (t : ℝ≥0) (H D : Matrix (d.Λ × Fin d.M) (d.Λ × Fin d.M) ℂ),
        ((t : ℝ), (H : d.Λ × Fin d.M → d.Λ × Fin d.M → ℂ), (D : d.Λ × Fin d.M → d.Λ × Fin d.M → ℂ)) ∈
          stretchF d.c d.E d.ℓ d.ℓin d.μ n sa sb → d.val Kc.Cf j t H ≤ K := fun j hj =>
    exists_stretchVal_le hstab hD.hc0 hD.hc1 hn.hbox hD.hcond hD.hdeg hn.hM hn.hA' hn.hre hn.hLA
      (by linarith [hD.hμ16]) d.Λobs Kc.Cf hj (hn.hη j) (hn.hη1 j hj)
  choose! Kj hKj0 hKj using hK
  refine bddAbove_vset (Kj := Kj) fun j hj k hk u hu => ?_
  rw [funext (g.w_eq_pack hj k hu.1)]
  exact integral_live_le (g.hF k).isNull (hKj0 j hj) fun ω hω hN hu' => hKj j hj _ _ _ (gridA_Icc hn k).1
    (gridA_lt_one hn (k + 1)).le u _ _ ((g.pack hk).2.2.2.1 ω hω hN u hu.1 hu')

include hstab hD hn in
/-- The value before the start of the stop of `j` is at most `K₀`. -/
lemma prev_le {j : ℕ} (hj : j ≤ d.jfin) (hi : gridI0 d j < gridK d) {ω : X.Ω} (hω : ω ∈ g.E (gridI0 d j))
    (hN : ω ∉ g.N₀) : prevVal (gridX X Kc j) (g.y j) (gridI0 d j) ω ≤ (1 + Kc.Cf) * 36 * d.nobs ^ 5 := by
  rcases Nat.eq_zero_or_pos (gridI0 d j) with h | h
  · have h0 := (gridI0_le_iff hn j (i := 0) (by omega)).1 h.le
    rw [gridA_coe hn, grid_gridSet_zero hn.one_le_ℓin hn.hs₀F.le] at h0
    exact absurd (hn.hh0 j hj) (not_lt.2 h0)
  · obtain ⟨k, hk'⟩ : ∃ k, gridI0 d j = k + 1 := ⟨gridI0 d j - 1, by omega⟩
    have hlt : heightLength (1 - gridA d k) (M8.eta d.ℓ j) < d.nobs :=
      not_le.1 ((gridI0_le_iff hn j (by omega)).not.1 (by omega))
    rw [hk'] at hω hi ⊢
    have hk : k < gridK d := by omega
    have hρ := gridRho_eq_end X hstab hD hn g.hF (fun i => ⟨(g.hρ i).2.1, (g.hρ i).2.2⟩) k hω (g.not_mem_N hN k)
    simp only [prevVal, y, z, hj, ↓reduceIte, hρ, min_self, max_eq_right (gridA_mono (Nat.le_succ k))]
    exact val_le_K0 hstab hD hn hj (gridA_lt_one hn (k + 1)).le ((g.pack hk).2.2.2.1 ω (g.E_succ_subset k hω)
      (g.not_mem_N hN k) _ (gridA_mono (Nat.le_succ k)) hρ.ge) (height_le_nobs hn hj hlt le_rfl)

include hstab hD hn in
/-- **The start bound** (the third conjunct of `hstrB`). -/
lemma start {j : ℕ} (hj : j ≤ d.jfin) (hi : gridI0 d j < gridK d) :
    ∫ ω, (g.E (gridI0 d j)).indicator (gridX X Kc j (gridI0 d j)) ω ∂X.P' ≤ (1 + Kc.Cf) * 36 * d.nobs ^ 5 +
      ∫ ω, (g.E (gridI0 d j)).indicator (fun ω => |gridX X Kc j (gridI0 d j) ω -
        prevVal (gridX X Kc j) (g.y j) (gridI0 d j) ω|) ω ∂X.P' := by
  have := X.isProbabilityMeasure_P'
  have hl := g.integrable_jump hstab hD hn j _ hi.le
  have hK0 : 0 ≤ (1 + Kc.Cf) * 36 * d.nobs ^ 5 := by have := hn.hCf; positivity
  have hx := g.integrable_x hstab hD hn j _ hi.le
  have hle : ∫ ω, (g.E (gridI0 d j)).indicator (gridX X Kc j (gridI0 d j)) ω ∂X.P' ≤
      ∫ ω, ((1 + Kc.Cf) * 36 * d.nobs ^ 5 + (g.E (gridI0 d j)).indicator (fun ω => |gridX X Kc j (gridI0 d j) ω -
        prevVal (gridX X Kc j) (g.y j) (gridI0 d j) ω|) ω) ∂X.P' := by
    refine integral_mono_ae hx ((integrable_const _).add hl) ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 g.null_N₀] with ω hN
    by_cases hω : ω ∈ g.E (gridI0 d j)
    · simp only [Set.indicator_of_mem hω]
      have := g.prev_le hstab hD hn hj hi hω hN
      have := le_abs_self (gridX X Kc j (gridI0 d j) ω - prevVal (gridX X Kc j) (g.y j) (gridI0 d j) ω)
      linarith
    · simp only [Set.indicator_of_notMem hω]
      linarith
  rwa [integral_add (integrable_const _) hl, integral_const, probReal_univ, one_smul] at hle

end GridData

end QD.M8Square
