module

public import QD.Statements.M7.Columns
public import QD.Statements.M7.Propagation
public import QD.Proofs.Columns.Shells
public import QD.Proofs.Columns.Weights
public import QD.Lib.Displacement
public import QD.Lib.FourthTools
public import QD.Lib.PositiveUnique
public import QD.Lib.SiteFacts

/-!
# Proposition 11.7: column tests persist

The only input is Proposition 11.1 (`QD.Propagation.Stmt`, taken with `s_a = s_J`): on its
event the branch solutions exist and the orbital tests of Definition 8.5 hold, among them the fourth-power test and the three
pure
column tests with `k = q_* e_i`. Item (i) of Definition 10.2 gives `Im g_{s_J} > 0`, item (ii) the averages on the balls `Q_r`,
and
the uniqueness of the branch solution identifies the trace field of Definition 10.2 with the one of the statement.

* `QD.Columns.Shells`: the weighted column sum from the growth of the weight, the fourth-power test and the column tests.
* `QD.Columns.Weights`: the column weights on the balls `Q_r`, also with the shifts.
-/

public section

open MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder NNReal ENNReal
open QD.Lib.ColumnWeightOne (one_le_columnWeightU)

namespace QD.Columns

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The data of Definition 10.2 (items (i) and (ii)) used here, at one upper parameter `z`, with `G = G_{s_J}(z)` and
`g = g_{s_J}`. -/
structure InitData (S : Matrix Λ Λ ℝ) (Cemp ν₀ J : ℝ) (z : ℂ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : Λ → ℂ) :
    Prop where
  herm : H.IsHermitian
  branch : M4.IsStabilityBranch H S (timeOf J) z g
  trace : ∀ x, g x = siteTrace (shiftedResolvent H S (timeOf J) z g) x
  crude : ∀ x,
    (matImPart (block (shiftedResolvent H S (timeOf J) z g) x x) - (((J ^ ν₀)⁻¹ : ℝ) : ℂ) • 1).PosSemidef ∧
      (((J ^ ν₀ : ℝ) : ℂ) • 1 - matImPart (block (shiftedResolvent H S (timeOf J) z g) x x)).PosSemidef
  excess : ∀ Q ⊆ Λ, IsBoxWithSidesAtLeast J Q →
    ∃ μ, 0 ≤ μ ∧ μ ≤ 1 ∧ ExcessesAtMost Cemp μ Q (shiftedResolvent H S (timeOf J) z g) g

lemma initData_of_init {S : Matrix Λ Λ ℝ} {Cpr ν₀ Cemp q₀ J μ η : ℝ} {𝒢 : Finpartition Λ} {U : List ℂ}
    {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hInit : if η = 0 then ∃ E : ℝ, U = [(E : ℂ)] ∧ M6.InitialEstimateReal S Cpr ν₀ Cemp q₀ J μ 𝒢 E H
      else M6.InitialEstimateUpper S Cpr ν₀ Cemp q₀ J μ 𝒢 U H) {z : ℂ} (hz : z ∈ U) :
    ∃ g, InitData S Cemp ν₀ J z H g := by
  split_ifs at hInit
  · obtain ⟨E, rfl, hH, -, g, hg, hcr, hex, -⟩ := hInit
    obtain rfl := List.mem_singleton.1 hz
    exact ⟨g, hH, Or.inr ⟨Complex.ofReal_im E, by simpa only [Complex.ofReal_re] using hg⟩, hg.2.1.2, hcr.2.1,
      fun Q hQ hbox => ⟨μ, hμ, hμ1, hex Q hQ hbox⟩⟩
  · obtain ⟨hH, -, gU, hsol, hcr, hex, -⟩ := hInit
    exact ⟨gU z, hH, Or.inl (hsol z hz), (hsol z hz).2.1.2, (hcr z hz).2.1,
      fun Q hQ hbox => ⟨μ, hμ, hμ1, hex z hz Q hQ hbox⟩⟩

/-- The constant of the averages of `u^16` and `(Im g)^{-12}`. -/
noncomputable def meanConst (Cemp : ℝ) : ℝ :=
  2 ^ 15 * ((1 + Cemp) ^ 16 + 2)

/-- The constant of the growth of a column weight whose translations are at most `c`. -/
noncomputable def growthConst (Cemp c : ℝ) : ℝ :=
  (4 ^ 16 + 1) * meanConst Cemp * (2 * c + 3) ^ 3

/-- The constant of the weighted column sum. -/
noncomputable def columnConst (Cemp Cd : ℝ) (m : ℕ) (c : ℝ) : ℝ :=
  7 * 2 ^ m * Cd * Cd ^ (2 * m) * growthConst Cemp c

lemma one_le_growthConst {Cemp c : ℝ} (hC : 0 ≤ Cemp) (hc : 0 ≤ c) : 1 ≤ growthConst Cemp c := by
  have h1 : 1 ≤ meanConst Cemp :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (by
      have := pow_nonneg (show 0 ≤ 1 + Cemp by linarith) 16
      linarith)
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) h1) (one_le_pow₀ (by linarith))

lemma le_columnConst {Cemp Cd c : ℝ} (hC : 0 ≤ Cemp) (hCd : 1 ≤ Cd) (hc : 0 ≤ c) (m : ℕ) :
    Cd ≤ columnConst Cemp Cd m c := by
  have h0 : 0 ≤ Cd := zero_le_one.trans hCd
  have h1 : (1 : ℝ) ≤ 7 * 2 ^ m := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ one_le_two)
  exact (le_mul_of_one_le_left h0 h1).trans
    ((le_mul_of_one_le_right (by positivity) (one_le_pow₀ hCd)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_growthConst hC hc)))

/-- The growth of a column weight at all radii `r ≥ J`, from the excesses of Definition 10.2 (ii).
-/
lemma growth_le {n : ℕ} (hΛ : IsCubeOfSide Λ n) {c : Cond} {cstar ν₀ J Cemp : ℝ} (hc0 : 0 ≤ cstar)
    (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M) (hJ : 2 ≤ J) (hn : J ≤ n)
    (hCemp : 0 ≤ Cemp) {z : ℂ} {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : Λ → ℂ}
    (D : InitData (walkMatrix c Λ) Cemp ν₀ J z H g) (x₀ : Λ) {cs : ℝ} (hcs : 1 ≤ cs) {V₁ V₂ : Λ → ℝ}
    (h₁ : IsDominated x₀ (M7.columnWeightU (shiftedResolvent H (walkMatrix c Λ) (timeOf J) z g)) cs V₁)
    (h₂ : IsDominated x₀ (M7.columnWeightU (shiftedResolvent H (walkMatrix c Λ) (timeOf J) z g)) cs V₂)
    (hv : ∀ x, 0 < (g x).im) {r : ℝ} (hr : J ≤ r) :
    ∑ x ∈ ball x₀ r, ((1 + (walkMatrix c Λ *ᵥ fun y => (g y).im) x + V₁ x + V₂ x) ^ 16 +
        ((walkMatrix c Λ *ᵥ fun y => (g y).im) x)⁻¹ ^ 12) ≤ growthConst Cemp cs * r ^ 3 := by
  have hcf : ∀ x j, 0 ≤ c x j := fun x j => hc0.trans (hc x j)
  have hS := QD.Lib.RangeWalk.isRangeWalk_walkMatrix (Λ := Λ) c hcf hdeg
  set G := shiftedResolvent H (walkMatrix c Λ) (timeOf J) z g with hG
  have hJ0 : 0 < J := by linarith
  have hR : J ≤ r + cs := by linarith
  obtain ⟨hsub, hbox, hcard, hcard3⟩ := supBall_facts hΛ x₀ hJ0 hR hn
  set Q := M7.supBall Λ x₀.1 (r + cs) with hQ
  obtain ⟨μ, hμ, hμ1, hex⟩ := D.excess Q hsub hbox
  have hu : ∑ x ∈ ball x₀ (r + cs), M7.columnWeightU G x ^ 16 ≤ meanConst Cemp * Q.card := by
    have h := sum_one_add_pow_le hcard hCemp hμ hμ1 (f := fun x => matOpNorm (block G x x))
      (fun x => norm_nonneg _) hex.1
    rw [filter_supBall] at h
    exact (Finset.sum_le_sum fun x _ => pow_le_pow_left₀ (zero_le_one.trans (one_le_columnWeightU G x))
      (columnWeightU_le G x) 16).trans h
  have hw : ∑ x ∈ ball x₀ (r + cs), ((g x).im)⁻¹ ^ 12 ≤ meanConst Cemp * Q.card := by
    have h := sum_one_add_pow_le hcard hCemp hμ hμ1 (f := fun x => ((g x).im)⁻¹)
      (fun x => inv_nonneg.2 (hv x).le) hex.2
    rw [filter_supBall] at h
    refine (Finset.sum_le_sum fun x _ => ?_).trans h
    have h0 : 0 ≤ ((g x).im)⁻¹ := inv_nonneg.2 (hv x).le
    exact (pow_le_pow_left₀ h0 (le_add_of_nonneg_left zero_le_one) 12).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_right h0) (by norm_num))
  refine (sum_weight_le hS x₀ (one_le_columnWeightU G) hv (im_le_columnWeightU hM G g D.trace) hcs h₁ h₂ r).trans ?_
  have hQr : (Q.card : ℝ) ≤ (2 * cs + 3) ^ 3 * r ^ 3 := by
    rw [← mul_pow]
    refine hcard3.trans (pow_le_pow_left₀ (by linarith) ?_ 3)
    have h1 : 0 ≤ (2 * cs + 1) * (r - 1) := mul_nonneg (by linarith) (by linarith)
    linear_combination h1
  have hm0 : 0 ≤ meanConst Cemp := by
    have := pow_nonneg (show 0 ≤ 1 + Cemp by linarith) 16
    unfold meanConst
    positivity
  refine (add_le_add (mul_le_mul_of_nonneg_left hu (by positivity)) hw).trans ?_
  refine le_of_eq_of_le (show _ = (4 ^ 16 + 1) * meanConst Cemp * Q.card by ring) ?_
  refine (mul_le_mul_of_nonneg_left hQr (mul_nonneg (by positivity) hm0)).trans_eq ?_
  unfold growthConst
  ring

/-- For `h ≥ J²` the displacement length of the base family is `C_d h` ((7.15)). -/
lemma familyLength_eq {Cd J η h : ℝ} (hCd : 1 ≤ Cd) (hJ : 2 ≤ J) (hη : 0 ≤ η) (hh : J ^ 2 ≤ h) :
    M3.familyLength Cd M3.baseLengthExp J h (heightLength (1 - timeOf J) η) = h * Cd := by
  have hJ0 : 0 < J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  have hh0 : 0 < h := lt_of_lt_of_le (pow_pos hJ0 2) hh
  have htau : (0 : ℝ) < J ^ (-2 : ℝ) := Real.rpow_pos_of_pos hJ0 _
  have hhJ : heightLength (1 - timeOf J) η ≤ J := by
    have e : 1 - timeOf J = J ^ (-2 : ℝ) := by
      unfold timeOf
      ring
    rw [heightLength, e]
    refine (Real.rpow_le_rpow_of_nonpos htau (le_add_of_nonneg_right hη) (by norm_num)).trans_eq ?_
    rw [← Real.rpow_mul hJ0.le]
    norm_num
  have hhJ0 : 0 ≤ heightLength (1 - timeOf J) η := by
    unfold heightLength timeOf
    refine Real.rpow_nonneg ?_ _
    linarith
  have h1 : heightLength (1 - timeOf J) η / h ≤ J ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one, div_le_iff₀ hh0, inv_mul_eq_div, le_div_iff₀ hJ0]
    exact (mul_le_mul_of_nonneg_right hhJ hJ0.le).trans (by rwa [← sq])
  have h2 : J ^ M3.baseLengthExp * (heightLength (1 - timeOf J) η / h) ^ (1 / 4 : ℝ) ≤ 1 := by
    have h3 := Real.rpow_le_rpow (div_nonneg hhJ0 hh0.le) h1 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    rw [← Real.rpow_mul hJ0.le] at h3
    refine (mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hJ0.le _)).trans ?_
    rw [← Real.rpow_add hJ0]
    refine Real.rpow_le_one_of_one_le_of_nonpos hJ1 ?_
    norm_num [M3.baseLengthExp]
  rw [M3.familyLength, max_eq_left (h2.trans hCd)]

/-- **The two estimates (11.18) at one time**, for one orientation `G'`, from the orbital tests of Definition 8.5 and the data
of
Definition 10.2: the fourth-power bound, and the weighted sum for every weight `1 + S Im g + V₁ + V₂`. -/
lemma columns_of_tests {n : ℕ} (hΛ : IsCubeOfSide Λ n) {c : Cond} {cstar ν₀ J Cemp Cd η s : ℝ} (hc0 : 0 ≤ cstar)
    (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M) (hJ : 2 ≤ J) (hn : J ≤ n)
    (hCemp : 0 ≤ Cemp) (hCd : 1 ≤ Cd) (hη : 0 ≤ η) (hh : J ^ 2 ≤ heightLength (1 - s) η) {z : ℂ}
    {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : Λ → ℂ} (D : InitData (walkMatrix c Λ) Cemp ν₀ J z H g)
    {G G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {sIn sFin : ℝ} {qStar : ℕ} (hq : 1 ≤ qStar)
    {further : List (ℕ × ℝ)}
    (ht : M4.ContinuationTests 1 (walkMatrix c Λ) g (shiftedResolvent H (walkMatrix c Λ) (timeOf J) z g) G n J η s
      sIn sFin qStar Cd further)
    (hG' : G' ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ))) (x₀ : Λ) (ψ : Fin M → ℂ)
    (hψ : M3.IsUnitVec ψ) :
    ∑ x, M3.columnWeight G' x₀ ψ x ^ 2 ≤
        Cd * heightLength (1 - s) η * M4.testU (shiftedResolvent H (walkMatrix c Λ) (timeOf J) z g) x₀ ψ ^ 2 ∧
      ∀ q : ℕ, q ≤ qStar → ∀ (cs : ℝ), 1 ≤ cs → ∀ V₁ V₂ : Λ → ℝ,
        IsDominated x₀ (M7.columnWeightU (shiftedResolvent H (walkMatrix c Λ) (timeOf J) z g)) cs V₁ →
        IsDominated x₀ (M7.columnWeightU (shiftedResolvent H (walkMatrix c Λ) (timeOf J) z g)) cs V₂ →
        ∑ x, (1 + (walkMatrix c Λ *ᵥ fun y => (g y).im) x + V₁ x + V₂ x) *
              (1 + (supDist x.1 x₀.1 : ℝ) / heightLength (1 - s) η) ^ q * M3.columnWeight G' x₀ ψ x ≤
            columnConst Cemp Cd qStar cs * heightLength (1 - s) η ^ 2 *
              M4.testU (shiftedResolvent H (walkMatrix c Λ) (timeOf J) z g) x₀ ψ := by
  set h := heightLength (1 - s) η with hhdef
  set G₀ := shiftedResolvent H (walkMatrix c Λ) (timeOf J) z g with hG₀
  have hJ0 : 0 < J := by linarith
  have hh0 : 0 < h := lt_of_lt_of_le (pow_pos hJ0 2) hh
  have hfam : M3.familyLength Cd M3.baseLengthExp J h (heightLength (1 - timeOf J) η) = h * Cd :=
    familyLength_eq hCd hJ hη hh
  have htests := (ht G' hG').1 x₀ ψ hψ
  have h4 : ∑ x, M3.columnWeight G' x₀ ψ x ^ 2 ≤ Cd * h * M4.testU G₀ x₀ ψ ^ 2 := by
    have h1 := htests.1
    unfold M4.FourthPowerTest M4.wCont at h1
    rw [← hhdef, hfam, one_mul, mul_comm h] at h1
    exact h1
  refine ⟨h4, fun q hqm cs hcs V₁ V₂ h₁ h₂ => ?_⟩
  have hcf : ∀ x j, 0 ≤ c x j := fun x j => hc0.trans (hc x j)
  have hR : 0 < (J ^ ν₀)⁻¹ := inv_pos.2 (Real.rpow_pos_of_pos hJ0 _)
  have hvR : ∀ x, (J ^ ν₀)⁻¹ ≤ (g x).im := fun x =>
    (QD.Lib.SiteFacts.im_g_bounds hM D.trace D.crude x).1
  have hv : ∀ x, 0 < (g x).im := fun x => hR.trans_le (hvR x)
  have hw : ∀ x, 0 < (walkMatrix c Λ *ᵥ fun y => (g y).im) x := fun x => by
    refine hR.trans_le (le_of_eq_of_le ?_ (Finset.sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left (hvR y) (QD.Lib.Walk.walkMatrix_nonneg hcf hdeg x y)))
    rw [← Finset.sum_mul, QD.Lib.Walk.walkMatrix_row_sum, one_mul]
  have hcs0 : 0 ≤ cs := zero_le_one.trans hcs
  have hΔ : ∀ x : Λ, ∃ i : Fin 3, (supDist x.1 x₀.1 : ℝ) = |((x.1 i - x₀.1 i : ℤ) : ℝ)| := fun x => by
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      fun i => (x.1 i - x₀.1 i).natAbs
    refine ⟨i, ?_⟩
    rw [supDist, hi, Nat.cast_natAbs, Int.cast_abs]
  have hc' : ∀ i : Fin 3, ∑ x, (walkMatrix c Λ *ᵥ fun y => (g y).im) x *
        (|((x.1 i - x₀.1 i : ℤ) : ℝ)| / h) ^ (2 * qStar) * M3.columnWeight G' x₀ ψ x ≤
      Cd ^ (2 * qStar) * h ^ 2 * M4.testU G₀ x₀ ψ := fun i => by
    set k : Fin 3 → ℕ := Pi.single i qStar with hk
    have hka : multiIndexAbs k = qStar := by
      simp [multiIndexAbs, hk]
    have h1 := htests.2 (M3.familyDenominators (h * Cd), k) (Or.inl ⟨by rw [← hhdef, hfam], hka⟩)
    have hCd0 : Cd ≠ 0 := (lt_of_lt_of_le one_pos hCd).ne'
    have e : ∀ x : Λ, M4.weightField (walkMatrix c Λ) g x *
          M3.columnWeight (orbDisplaceNorm (M3.familyDenominators (h * Cd)) k G') x₀ ψ x =
        (walkMatrix c Λ *ᵥ fun y => (g y).im) x * (|((x.1 i - x₀.1 i : ℤ) : ℝ)| / h) ^ (2 * qStar) *
          M3.columnWeight G' x₀ ψ x / Cd ^ (2 * qStar) := fun x => by
      have hmon : (displacementMonomial k (x.1 - x₀.1) : ℝ) = ((x.1 i - x₀.1 i : ℤ) : ℝ) ^ qStar := by
        have : displacementMonomial k (x.1 - x₀.1) = (x.1 i - x₀.1 i) ^ qStar := by
          unfold displacementMonomial
          rw [Finset.prod_eq_single i (fun j _ hj => by simp [hk, hj]) (by simp)]
          simp [hk]
        exact_mod_cast this
      rw [QD.Lib.columnWeight_displace, hka, hmon, M3.familyDenominators, M4.weightField, div_pow,
        pow_mul |_| 2, sq_abs, ← pow_mul (((x.1 i - x₀.1 i : ℤ) : ℝ)), mul_comm 2 qStar, pow_mul _ qStar 2,
        pow_mul h, pow_mul Cd]
      field_simp
      ring
    unfold M4.ColumnTest at h1
    rw [Finset.sum_congr rfl fun x _ => e x, ← Finset.sum_div, one_mul, ← hhdef,
      div_le_iff₀ (pow_pos (lt_of_lt_of_le one_pos hCd) _)] at h1
    exact h1.trans_eq (by ring)
  refine weighted_sum_le (fun x : Λ => (supDist x.1 x₀.1 : ℝ)) (walkMatrix c Λ *ᵥ fun y => (g y).im)
    (fun x => 1 + (walkMatrix c Λ *ᵥ fun y => (g y).im) x + V₁ x + V₂ x) (M3.columnWeight G' x₀ ψ)
    (fun i x => |((x.1 i - x₀.1 i : ℤ) : ℝ)|) hh0 hCd (one_le_pow₀ hCd) (one_le_growthConst hCemp hcs0) hq hqm
    (fun x => Nat.cast_nonneg _) (fun i x => abs_nonneg _) hΔ hw (fun x => ?_)
    (QD.Lib.columnWeight_nonneg G' x₀ ψ) (fun r hr => ?_) h4 hc'
  · linarith [hw x, h₁.1 x, h₂.1 x]
  · have hJr : J ≤ r := (le_self_pow₀ (by linarith) two_ne_zero).trans (hh.trans hr)
    exact growth_le hΛ hc0 hc hdeg hM hJ hn hCemp D x₀ hcs h₁ h₂ hv hJr

/-- The column weight `W` is the doubly shifted one with no shift. -/
lemma columnWeightW_eq (S : Matrix Λ Λ ℝ) (g : Λ → ℂ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    M7.columnWeightW S g G = M7.columnWeightShift₂ S g G 0 0 := by
  funext x
  simp only [M7.columnWeightW, M7.columnWeightShift₂, add_zero, QD.Lib.AltSlopes.extendZero_val]

/-- **Proposition 11.7**, from Proposition 11.1. -/
theorem proof : QD.Propagation.Stmt → QD.Columns.Stmt := by
  intro hP cstar hc0 hc12 a b ha hab hb Cpr hCpr Cgrid hCgrid Cemp hCemp
  obtain ⟨Cdist, -, qStar₀, h⟩ := hP cstar hc0 hc12 a b ha hab hb Cpr hCpr Cgrid hCgrid Cemp hCemp
  refine ⟨qStar₀, fun qStar hq hq8 => ?_⟩
  obtain ⟨Cd₀, h⟩ := h qStar hq hq8
  refine ⟨Cd₀, fun Cd hCd hCd100 q₀ hq₀ => ?_⟩
  obtain ⟨μ₀, hμ₀, hμ₀1, Cfam₀, h⟩ := h Cd hCd hCd100 q₀ hq₀
  refine ⟨μ₀, hμ₀, hμ₀1, Cfam₀, fun further hfur ν₀ hν₀ hν => ?_⟩
  obtain ⟨C, -, δ, M₁, -, M₀, J₀, h⟩ := h further hfur ν₀ hν₀ hν
  have hq1 : 1 ≤ qStar := by
    rcases Nat.eq_zero_or_pos qStar with h0 | h0
    · rw [h0, Nat.cast_zero, mul_zero] at hq8
      exact absurd hq8 (not_lt.2 (by positivity))
    · exact h0
  have hCd1 : 1 ≤ Cd := le_trans (by norm_num) hCd100
  set cs : (Fin 3 → ℤ) → (Fin 3 → ℤ) → ℝ := fun b b' => 1 + supDist b 0 + supDist b' 0 with hcs
  have hcs1 : ∀ b b', 1 ≤ cs b b' := fun b b' => by
    have h1 : (0 : ℝ) ≤ supDist b 0 := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ supDist b' 0 := Nat.cast_nonneg _
    simp only [hcs]
    linarith
  have hK : ∀ b b', Cd ≤ columnConst Cemp Cd qStar (cs b b') := fun b b' =>
    le_columnConst hCemp.le hCd1 (zero_le_one.trans (hcs1 b b')) _
  have hK0 : ∀ b b', 0 < columnConst Cemp Cd qStar (cs b b') := fun b b' =>
    lt_of_lt_of_le (lt_of_lt_of_le one_pos hCd1) (hK b b')
  refine ⟨columnConst Cemp Cd qStar (cs 0 0), hK0 0 0, fun b b' => columnConst Cemp Cd qStar (cs b b'), hK0,
    max M₀ 1, J₀, fun M hM J hJ n hset Λ hΛ c hc hdeg 𝒢 h𝒢 η U hU hre hlen μ hμ hμμ Ω mΩ P ℱ W hW sJ sF hsJ hsF H'
      hpath hrange => ?_⟩
  intro S hgt Gof Br Init Good A hA
  have hJ2 : 2 ≤ J := hset.1
  have hJn : J ≤ n :=
    (Real.self_le_rpow_of_one_le (le_trans one_le_two hJ2) (by norm_num)).trans hset.2.2.2.1
  have hM0 : 0 < M := by
    have h1 : (1 : ℝ) ≤ M := (le_max_right _ _).trans hM
    exact_mod_cast lt_of_lt_of_le one_pos h1
  have : Nonempty Λ := by
    have h1 : 0 < n := by
      have : (0 : ℝ) < n := lt_of_lt_of_le (by linarith) hJn
      exact_mod_cast this
    exact Fintype.card_pos_iff.1 (by
      rw [QD.Lib.SiteFacts.card_of_isCubeOfSide hΛ]
      positivity)
  have hη : 0 ≤ η := by
    rcases hU with ⟨h0, -⟩ | ⟨h0, -⟩
    · exact h0.ge
    · exact h0.le
  have hJpos : 0 < J := by linarith
  have htau : J ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have htau0 : 0 ≤ J ^ (-2 : ℝ) := Real.rpow_nonneg hJpos.le _
  have hs0 : 0 ≤ timeOf J := by
    unfold timeOf
    linarith
  have hs1 : timeOf J ≤ 1 := by
    unfold timeOf
    linarith
  have hsJF : sJ ≤ sF := by
    rw [← NNReal.coe_le_coe, hsJ, hsF, M7.finalTime]
    split
    · unfold timeOf
      have := Real.rpow_le_rpow_of_nonpos hJpos hJn (show (-2 : ℝ) ≤ 0 by norm_num)
      linarith
    · exact hs1
  have hmain := h M ((le_max_left _ _).trans hM) J hJ n hset Λ hΛ c hc hdeg 𝒢 h𝒢 η U hU hre μ hμ hμμ Ω mΩ P ℱ W hW
    sJ sF hsJ hsF H' hpath hrange sJ le_rfl hsJF A hA
  refine le_trans (measure_mono ?_) hmain
  rintro ω ⟨hωA, hI, hG⟩
  refine ⟨hωA, hI, fun hGood => hG ?_⟩
  obtain ⟨hex, -, -, hbound⟩ := hGood
  refine ⟨hex, fun s hs₁ hs₂ hJh _ g₀ gs hg₀ hgs z hz => ?_⟩
  obtain ⟨-, -, -, -, -, htests, -⟩ := hbound s hs₁ hs₂ g₀ gs g₀ hg₀ hgs hg₀
  intro G₀ G' hG' x₀ ψ hψ
  obtain ⟨g, D⟩ := initData_of_init hμ.le (hμμ.trans hμ₀1) hI hz
  have hcf : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  have hgg : g₀ z = g := by
    have h1 := hg₀ z hz
    rw [hsJ] at h1
    exact QD.Lib.PositiveUnique.stabilityBranch_unique hM0 D.herm hcf hdeg hs0 hs1 h1 D.branch
  have hG₀ : G₀ = shiftedResolvent (H' sJ ω) (walkMatrix c Λ) (timeOf J) z g := by
    simp only [G₀, Gof, S, hgg, hsJ]
  have ht := htests z hz
  rw [← hgg] at D
  have hG₀' : G₀ = shiftedResolvent (H' sJ ω) (walkMatrix c Λ) (timeOf J) z (g₀ z) := by rw [hG₀, hgg]
  have ht' : M4.ContinuationTests 1 (walkMatrix c Λ) (g₀ z)
      (shiftedResolvent (H' sJ ω) (walkMatrix c Λ) (timeOf J) z (g₀ z)) (Gof s (H' s ω) z (gs z)) n J η s sJ sF
      qStar Cd further := by
    rw [← hG₀']
    exact ht
  obtain ⟨h4, hW'⟩ := columns_of_tests hΛ hc0.le hc hdeg hM0 hJ2 hJn hCemp.le hCd1 hη hJh D hq1 ht' hG' x₀ ψ hψ
  rw [← hG₀'] at h4 hW'
  have hu : ∀ x, 0 ≤ M7.columnWeightU G₀ x := fun x => zero_le_one.trans (one_le_columnWeightU G₀ x)
  have hSr := QD.Lib.RangeWalk.isRangeWalk_walkMatrix (Λ := Λ) c hcf hdeg
  have hb₁ : ∀ b b', (supDist b 0 : ℝ) + 1 ≤ cs b b' ∧ (supDist b' 0 : ℝ) + 1 ≤ cs b b' ∧
      (supDist b 0 : ℝ) ≤ cs b b' := fun b b' => by
    have h1 : (0 : ℝ) ≤ supDist b 0 := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ supDist b' 0 := Nat.cast_nonneg _
    simp only [hcs]
    exact ⟨by linarith, by linarith, by linarith⟩
  have hshift₂ : ∀ q, q ≤ qStar → ∀ b b' : Fin 3 → ℤ,
      ∑ x, M7.columnWeightShift₂ S (g₀ z) G₀ b b' x * (1 + (supDist x.1 x₀.1 : ℝ) / hgt s) ^ q *
          M3.columnWeight G' x₀ ψ x ≤
        columnConst Cemp Cd qStar (cs b b') * hgt s ^ 2 * M4.testU G₀ x₀ ψ := fun q hqm b b' =>
    hW' q hqm (cs b b') (hcs1 b b') _ _ (isDominated_shift x₀ hu b (hb₁ b b').2.2)
      (isDominated_shift_walk hSr x₀ hu b' (hb₁ b b').2.1)
  refine ⟨h4.trans ?_, fun q hqm => ⟨?_, fun b b' => ⟨?_, hshift₂ q hqm b b'⟩⟩⟩
  · have h1 : 0 ≤ hgt s := le_trans (sq_nonneg J) hJh
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hK 0 0) h1) (sq_nonneg _)
  · rw [columnWeightW_eq]
    exact hshift₂ q hqm 0 0
  · exact hW' q hqm (cs b b') (hcs1 b b') _ _ (isDominated_shift x₀ hu b (hb₁ b b').2.2)
      (isDominated_walk_shift hSr x₀ hu b (hb₁ b b').1)

end QD.Columns
