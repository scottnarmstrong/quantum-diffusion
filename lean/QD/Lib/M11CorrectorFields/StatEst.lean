module

public import QD.Lib.M11CorrectorFields.LocMaps
public import QD.Lib.M11CorrectorFields.Series

/-!
# Library: the `L²` estimates of the truncated series (proof of Lemma 16.9, Steps 1 and 2)

In the setting `L2Setting` (the stationary form of `B_J` on a translation invariant probability law, the polynomials `Φ_R`,
locality of `B_J`, and the bound of Lemma 16.8 on fields of input radius at least `R_min`):

* `norm_approx_sub_le`: `‖p̃_k - p_k‖ ≤ 2kC_pR_minW_k‖e‖/R` for the iterates `p_{k+1} = e + 𝒫𝒦p_k`, `p̃_{k+1} = e + 𝒫_R𝒦p̃_k`
  from `e ∈ Loc R_min`, where `W_k = (1 + 2K)^k`;
* `norm_fixed_sub_le`: `‖p - p_k‖ ≤ q^k ‖p - e‖` for a fixed point `p = e + 𝒫𝒦p`;
* `norm_D_opB_fixed_le`: `‖D B_J p‖ ≤ 4C_pR_minW_k‖e‖/R + 4q^k‖p - e‖` for `D = 𝒫 - 𝒫_R` and `D = Φ_R(𝓛)(· - 𝔼·)`.
-/

@[expose] public section

open MeasureTheory Polynomial QD.Lib.StatField QD.Lib.HomogStat

namespace QD.Lib.M11CorrectorFields

variable {M : ℕ}

/-- The hypotheses of the `L²` estimates. -/
structure L2Setting (P : Measure (Input M)) (sol : UpperSolMap M) (E J : ℝ) (N : ℕ) (cstar Rmin Cp : ℝ) : Prop where
  prob : IsProbabilityMeasure P
  shift : ∀ z, MeasurePreserving (inputShift z) P P
  form : FormSetting P sol E J N (cstar / 2)
  cs : 0 < cstar
  cs4 : cstar ≤ 4
  hJ : 18 ≤ J
  solLocal : SolLocal sol
  phi : ∀ R : ℕ, 2 ≤ R → (∀ t : ℝ, 0 ≤ t → t ≤ 12 → (phiRPoly R).eval t = phiR R t) ∧
    (phiRPoly R).natDegree ≤ 2 * R ∧ (phiRPoly R).eval 0 = 1
  Rmin2 : 2 ≤ Rmin
  Rrow : 2 * (rowRange J : ℝ) ≤ Rmin
  Cp0 : 0 ≤ Cp
  proj : ProjBound P Rmin Cp

variable {P : Measure (Input M)} {sol : UpperSolMap M} {E J : ℝ} {N : ℕ} {cstar Rmin Cp : ℝ}
  (S : L2Setting P sol E J N cstar Rmin Cp)

namespace L2Setting

/-- `𝒦`. -/
noncomputable def K : FieldL2 P →L[ℝ] FieldL2 P :=
  opK S.form (4 / (4 + cstar))

/-- `𝒫_R` (`0` for `R < 2`). -/
noncomputable def PR (R : ℕ) : FieldL2 P →L[ℝ] FieldL2 P :=
  if h : 2 ≤ R then opPR S.shift h (S.phi R h).2.2 (S.phi R h).1 else 0

/-- `Φ_R(𝓛)(· - 𝔼·)`. -/
noncomputable def PhiC {R : ℕ} (hR : 2 ≤ R) : FieldL2 P →L[ℝ] FieldL2 P :=
  @opPhiC M P S.shift S.prob R hR (S.phi R hR).1

lemma PR_eq {R : ℕ} (hR : 2 ≤ R) : S.PR R = opPR S.shift hR (S.phi R hR).2.2 (S.phi R hR).1 := by
  simp only [PR, hR, ↓reduceDIte]

/-- `q = (4 - c_*)/(4 + c_*)`. -/
noncomputable def q (cstar : ℝ) : ℝ := (4 - cstar) / (4 + cstar)

include S in
lemma q_nonneg : 0 ≤ q cstar := div_nonneg (by linarith [S.cs4]) (by linarith [S.cs])

include S in
lemma q_le_one : q cstar ≤ 1 := (div_le_one (by linarith [S.cs])).2 (by linarith [S.cs])

include S in
lemma q_lt_one : q cstar < 1 := (div_lt_one (by linarith [S.cs])).2 (by linarith [S.cs])

lemma norm_K_le (z : FieldL2 P) : ‖S.K z‖ ≤ q cstar * ‖z‖ :=
  norm_opK_le S.form rfl S.cs S.cs4 z

lemma norm_K_le' (z : FieldL2 P) : ‖S.K z‖ ≤ ‖z‖ :=
  (S.norm_K_le z).trans (mul_le_of_le_one_left (norm_nonneg _) S.q_le_one)

lemma K_loc {r : ℝ} (hr : Rmin ≤ r) {z : FieldL2 P} (hz : z ∈ Loc P r) : S.K z ∈ Loc P (2 * r) :=
  opK_loc S.form S.hJ S.solLocal _ (S.Rrow.trans hr) hz

lemma B_loc {r : ℝ} (hr : Rmin ≤ r) {z : FieldL2 P} (hz : z ∈ Loc P r) : opB S.form z ∈ Loc P (2 * r) :=
  opB_loc S.form S.hJ S.solLocal (S.Rrow.trans hr) hz

lemma norm_PR_le (R : ℕ) (z : FieldL2 P) : ‖S.PR R z‖ ≤ ‖z‖ := by
  by_cases hR : 2 ≤ R
  · rw [S.PR_eq hR]
    exact norm_opPR_le _ _ _ _ z
  · simp only [PR, hR, ↓reduceDIte, zero_apply, norm_zero]
    exact norm_nonneg _

lemma PR_loc (R : ℕ) (r : ℝ) (z : FieldL2 P) (hz : z ∈ Loc P r) : S.PR R z ∈ Loc P (r + 4 * R + 2) := by
  by_cases hR : 2 ≤ R
  · rw [S.PR_eq hR]
    exact opPR_loc _ _ _ _ (S.phi R hR).2.1 hz
  · simp only [PR, hR, ↓reduceDIte, zero_apply]
    exact zero_mem_loc _

lemma norm_proj_le' {r : ℝ} (hr : Rmin ≤ r) {R : ℕ} (hR : 2 ≤ R) {z : FieldL2 P} (hz : z ∈ Loc P r) :
    ‖S.PhiC hR z‖ + ‖opP P z - S.PR R z‖ ≤ Cp * min 1 ((r / R) ^ (3 / 2 : ℝ)) * ‖z‖ := by
  have := S.prob
  rw [S.PR_eq hR]
  exact norm_proj_le S.shift S.proj hr hR _ _ hz

lemma min_le_ratio {r : ℝ} (hr : 0 < r) {R : ℝ} (hR : 0 < R) : min 1 ((r / R) ^ (3 / 2 : ℝ)) ≤ r / R := by
  rcases le_or_gt (r / R) 1 with h | h
  · refine (min_le_right _ _).trans ?_
    have := Real.rpow_le_rpow_of_exponent_ge (div_pos hr hR) h (by norm_num : (1 : ℝ) ≤ 3 / 2)
    rwa [Real.rpow_one] at this
  · exact (min_le_left _ _).trans h.le

lemma herr (R : ℕ) (r : ℝ) (z : FieldL2 P) (hr : Rmin ≤ r) (hrR : r ≤ R) (hz : z ∈ Loc P r) :
    ‖opP P z - S.PR R z‖ ≤ Cp * (r / R) ^ (3 / 2 : ℝ) * ‖z‖ := by
  have hR : 2 ≤ R := by
    have : (2 : ℝ) ≤ R := S.Rmin2.trans (hr.trans hrR)
    exact_mod_cast this
  have h := S.norm_proj_le' hr hR hz
  have h2 : min 1 ((r / R) ^ (3 / 2 : ℝ)) ≤ (r / R) ^ (3 / 2 : ℝ) := min_le_right _ _
  have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 S.Cp0) (norm_nonneg z)
  linarith [norm_nonneg (S.PhiC hR z)]

/-- On `Loc r`: `‖(𝒫 - 𝒫_R)z‖ ≤ C_p r‖z‖/R`. -/
lemma norm_D_le {R : ℕ} (hR : 2 ≤ R) (r : ℝ) (z : FieldL2 P) (hr : Rmin ≤ r) (hz : z ∈ Loc P r) :
    ‖(opP P - S.PR R) z‖ ≤ Cp / R * r * ‖z‖ := by
  have h := S.norm_proj_le' hr hR hz
  have hR0 : (0 : ℝ) < R := by positivity
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (min_le_ratio (by linarith [S.Rmin2] : (0 : ℝ) < r) hR0) S.Cp0) (norm_nonneg z)
  rw [sub_apply]
  have e : Cp * (r / R) * ‖z‖ = Cp / R * r * ‖z‖ := by ring
  linarith [norm_nonneg (S.PhiC hR z)]

/-- On `Loc r`: `‖Φ_R(𝓛)(z - 𝔼z)‖ ≤ C_p r‖z‖/R`. -/
lemma norm_PhiC_le {R : ℕ} (hR : 2 ≤ R) (r : ℝ) (z : FieldL2 P) (hr : Rmin ≤ r) (hz : z ∈ Loc P r) :
    ‖S.PhiC hR z‖ ≤ Cp / R * r * ‖z‖ := by
  have h := S.norm_proj_le' hr hR hz
  have hR0 : (0 : ℝ) < R := by positivity
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (min_le_ratio (by linarith [S.Rmin2] : (0 : ℝ) < r) hR0) S.Cp0) (norm_nonneg z)
  have e : Cp * (r / R) * ‖z‖ = Cp / R * r * ‖z‖ := by ring
  linarith [norm_nonneg (opP P z - S.PR R z)]

lemma norm_PhiC_le' {R : ℕ} (hR : 2 ≤ R) (z : FieldL2 P) : ‖S.PhiC hR z‖ ≤ ‖z‖ := by
  have := S.prob
  exact norm_opPhiC_le _ _ _ z

lemma norm_D_le' (R : ℕ) (z : FieldL2 P) : ‖(opP P - S.PR R) z‖ ≤ 2 * ‖z‖ := by
  rw [sub_apply]
  linarith [norm_sub_le (opP P z) (S.PR R z), norm_opP_le z, S.norm_PR_le R z]

/-! ### The series -/

/-- The weight constant `1 + 2K_{C_p}`. -/
noncomputable def growth (Cp : ℝ) : ℝ := 1 + 2 * approxConst Cp

include S in
lemma one_le_growth : 1 ≤ growth Cp := by
  have := approxConst_nonneg S.Cp0
  rw [growth]
  linarith

/-- **Step 1**: the exact iterates have decompositions of weight `R_min‖e‖(1 + 2K)^k`. -/
lemma hasDecomp_iter {e : FieldL2 P} (he : e ∈ Loc P Rmin) (k : ℕ) :
    HasDecomp (Loc P) Rmin (affIter e (fun x => opP P (S.K x)) k) (Rmin * ‖e‖ * growth Cp ^ k) :=
  hasDecomp_iterate zero_mem_loc (fun _ _ h => loc_mono h) (fun _ _ _ ha hb => loc_sub ha hb) (opP P) S.PR
    S.norm_PR_le (fun R r z _ hz => S.PR_loc R r z hz) S.Cp0 S.herr (by linarith [S.Rmin2]) S.K S.norm_K_le'
    (fun _ _ hr hz => S.K_loc hr hz) he le_rfl k

/-- **Step 2**: `‖p̃_k - p_k‖ ≤ 2k C_p R_min‖e‖(1 + 2K)^k / R`. -/
lemma norm_approx_sub_le {R : ℕ} (hR : 2 ≤ R) {e : FieldL2 P} (he : e ∈ Loc P Rmin) (k : ℕ) :
    ‖affIter e (fun x => S.PR R (S.K x)) k - affIter e (fun x => opP P (S.K x)) k‖ ≤
      k * (Cp / R * (2 * (Rmin * ‖e‖ * growth Cp ^ k))) := by
  refine (norm_approxIter_sub_le e (opP P) (S.PR R) S.K (S.norm_PR_le R) S.norm_K_le' k).trans ?_
  have hR0 : (0 : ℝ) < R := by positivity
  have hb : ∀ k' ∈ Finset.range k, ‖S.PR R (S.K (affIter e (fun x => opP P (S.K x)) k')) -
      opP P (S.K (affIter e (fun x => opP P (S.K x)) k'))‖ ≤ Cp / R * (2 * (Rmin * ‖e‖ * growth Cp ^ k)) := by
    intro k' hk'
    have hd := HasDecomp.map S.K zero_le_one (fun z => by rw [one_mul]; exact S.norm_K_le' z)
      (fun _ _ hr hz => S.K_loc hr hz) (by linarith [S.Rmin2]) (S.hasDecomp_iter he k')
    have h := HasDecomp.norm_le (opP P - S.PR R) (by have := S.Cp0; positivity) (fun r z hr hz => S.norm_D_le hR r z hr hz)
      hd
    rw [norm_sub_rev, ← sub_apply]
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by have := S.Cp0; positivity))
    have hg : growth Cp ^ k' ≤ growth Cp ^ k :=
      pow_le_pow_right₀ S.one_le_growth (Finset.mem_range.1 hk').le
    have : 0 ≤ Rmin * ‖e‖ := mul_nonneg (by linarith [S.Rmin2]) (norm_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left hg this]
  refine (Finset.sum_le_sum hb).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **The tail of the series**: `‖p - p_k‖ ≤ q^k ‖p - e‖` for a fixed point `p = e + 𝒫𝒦p`. -/
lemma norm_fixed_sub_le {e p : FieldL2 P} (hp : p = e + opP P (S.K p)) (k : ℕ) :
    ‖p - affIter e (fun x => opP P (S.K x)) k‖ ≤ q cstar ^ k * ‖p - e‖ :=
  norm_fixed_sub_iter_le e (opP P ∘L S.K) S.q_nonneg
    (fun z => (norm_opP_le _).trans (S.norm_K_le z)) hp k

/-- `‖p - e‖ ≤ q/(1-q)` for a fixed point with `‖e‖ ≤ 1`. -/
lemma norm_fixed_sub_e_le {e p : FieldL2 P} (hp : p = e + opP P (S.K p)) (he : ‖e‖ ≤ 1) :
    ‖p - e‖ ≤ q cstar / (1 - q cstar) := by
  have h1 : ‖p - e‖ ≤ q cstar * ‖p‖ := by
    have : p - e = opP P (S.K p) := by rw [hp]; abel_nf; rw [← hp]
    rw [this]
    exact (norm_opP_le _).trans (S.norm_K_le p)
  have h2 : ‖p‖ ≤ ‖p - e‖ + ‖e‖ := by
    have := norm_add_le (p - e) e
    rwa [sub_add_cancel] at this
  have hq := S.q_lt_one
  have hq0 := S.q_nonneg
  rw [le_div_iff₀ (by linarith)]
  nlinarith

/-- **The two error terms on `B_Jp`**: for `D = 𝒫 - 𝒫_R` and `D = Φ_R(𝓛)(· - 𝔼·)`,
`‖D B_J p‖ ≤ 4C_pR_min‖e‖(1 + 2K)^k/R + 4q^k‖p - e‖`. -/
lemma norm_D_opB_fixed_le {R : ℕ} (hR : 2 ≤ R) (D : FieldL2 P →L[ℝ] FieldL2 P)
    (hD : ∀ r z, Rmin ≤ r → z ∈ Loc P r → ‖D z‖ ≤ Cp / R * r * ‖z‖) (hD' : ∀ z, ‖D z‖ ≤ 2 * ‖z‖)
    {e p : FieldL2 P} (he : e ∈ Loc P Rmin) (hp : p = e + opP P (S.K p)) (k : ℕ) :
    ‖D (opB S.form p)‖ ≤ Cp / R * (4 * (Rmin * ‖e‖ * growth Cp ^ k)) + 4 * (q cstar ^ k * ‖p - e‖) := by
  set pk := affIter e (fun x => opP P (S.K x)) k
  have hd := HasDecomp.map (opB S.form) zero_le_two (norm_opB_le S.form) (fun _ _ hr hz => S.B_loc hr hz)
    (by linarith [S.Rmin2]) (S.hasDecomp_iter he k)
  have h1 := HasDecomp.norm_le D (by have := S.Cp0; positivity) hD hd
  have e1 : D (opB S.form p) = D (opB S.form pk) + D (opB S.form (p - pk)) := by
    rw [← map_add, ← map_add, add_sub_cancel]
  rw [e1]
  refine (norm_add_le _ _).trans (add_le_add (h1.trans (le_of_eq (by ring))) ?_)
  refine (hD' _).trans ?_
  have h2 := norm_opB_le S.form (p - pk)
  have h3 := S.norm_fixed_sub_le hp k
  nlinarith

end L2Setting

end QD.Lib.M11CorrectorFields
