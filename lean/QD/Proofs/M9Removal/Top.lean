module

public import QD.Proofs.M9Removal.Main
public import QD.Statements.M9.M9ProfileproductClaim
public import QD.Lib.ErrorBoundSmall
public import QD.Lib.BulkInterval
public import QD.Lib.LengthLarge

/-!
# Removing a correction: the quantifiers of Lemma 14.17

The constants are chosen, the lengths are large for large `M`, and `main_core` gives the conclusions at every level `j ≥ 1`.
-/

@[expose] public section

open Filter Topology

namespace QD.M9Removal

/-- The energies of `I_j` stay in a fixed compact part of the bulk for large `M`. -/
lemma eventually_bulk {Cbulk B : ℝ} (hB : 2 ≤ B) (hC : 0 ≤ Cbulk) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ M : ℕ in atTop, ∀ j, bulkEnlargement M B Cbulk j ≤ δ := by
  have ht : Tendsto (fun M : ℕ => Real.exp ((M : ℝ) ^ Numbers.lengthExp) ^ (-2 : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop two_pos).comp (Real.tendsto_exp_atTop.comp
      ((tendsto_rpow_atTop (by norm_num [Numbers.lengthExp])).comp tendsto_natCast_atTop_atTop))
  have hd : 0 < min (1 / 2) (δ / (2 * Cbulk + 1)) := lt_min (by norm_num) (div_pos hδ (by linarith))
  filter_upwards [ht.eventually (ge_mem_nhds hd)] with M hM j
  have h1 : Real.exp ((M : ℝ) ^ Numbers.lengthExp) ^ (-2 : ℝ) ≤ min (1 / 2) (δ / (2 * Cbulk + 1)) := hM
  have h2 := QD.Lib.BulkInterval.bulkEnlargement_le (M := M) hB hC j (h1.trans (min_le_left _ _))
  have h3 : Real.exp ((M : ℝ) ^ Numbers.lengthExp) ^ (-2 : ℝ) * (2 * Cbulk + 1) ≤ δ := by
    rw [← le_div_iff₀ (by linarith)]
    exact h1.trans (min_le_right _ _)
  have h4 : 0 ≤ Real.exp ((M : ℝ) ^ Numbers.lengthExp) ^ (-2 : ℝ) := Real.rpow_nonneg (Real.exp_pos _).le _
  nlinarith only [h2, h3, h4, hC]

/-- The large-length conditions of `main_core`. -/
lemma eventually_large (K K₂ : ℝ) (hK₂ : 0 < K₂) :
    ∀ᶠ X : ℝ in atTop, K ≤ X ∧ K₂ * X ^ (-0.1 : ℝ) ≤ 1 / 4 := by
  have ht := tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 0.1)
  filter_upwards [eventually_ge_atTop K, ht.eventually (ge_mem_nhds (div_pos (by norm_num : (0 : ℝ) < 1 / 4) hK₂))]
    with X h1 h2
  refine ⟨h1, ?_⟩
  have h3 : X ^ (-0.1 : ℝ) ≤ 1 / 4 / K₂ := h2
  rw [le_div_iff₀ hK₂, mul_comm] at h3
  exact h3

/-- **Lemma 14.17** from the profile product bound (14.31). -/
theorem stmt_of_profileproduct (hpp : QD.M9ProfileproductClaim.Stmt) : Stmt := by
  intro a b ha hab hb cstar hcs hcs12
  refine ⟨1, 0, fun Cpr Cbulk hCpr hCbulk => ?_⟩
  refine ⟨1, 1, one_pos, one_pos, fun _ _ _ => 0, fun _ => 0, fun _ => 0,
    fun p hp _ _ _ _ _ _ Cemp hCemp hqS _ _ Ccor => ?_⟩
  refine ⟨1, p.qMid, one_pos, fun ε _ _ q₁ hq₁ Ca Ce => ?_⟩
  obtain ⟨hν0, hν1, -, hb3, hq0, -, -, -, hqMid, hγ0, hγ1, -, hBmax, -, -⟩ := hp
  simp only [max_lt_iff] at hBmax
  obtain ⟨-, hBb3, -, hBg⟩ := hBmax
  have hCe0 : 0 ≤ Cemp := hCemp
  have hqS0 : 0 ≤ p.qStar := hqS
  have hq00 : 0 ≤ p.q₀ := by
    have : 0 ≤ max p.qStar p.m := hqS0.trans (le_max_left _ _)
    nlinarith only [this, hq0]
  have hq40 : 40 ≤ p.qMid := by linarith only [hq00, hqMid]
  have hBs : 0 ≤ p.Bs := by
    simp only [M9.Params.Bs, M9.Params.B₀]
    positivity
  have hB2 : 2 ≤ p.B := by
    norm_num at hb3
    linarith only [hBb3, hb3]
  have hexp : 10 ^ 4 * (p.Bs + 100) * (p.qMid + 100) ≤ p.B * (p.γ₁ / 1000) := by
    have h1 := hBg
    rw [M9.Params.γ, div_lt_iff₀ (by positivity)] at h1
    have e : p.B * (p.γ₁ / 1000) = 100 * (p.B * (p.γ₁ / 10 ^ 5)) := by ring
    rw [e]
    linarith only [h1]
  have hγ11 : p.γ₁ ≤ 1 := by
    norm_num at hγ1 hν1
    linarith only [hγ1, hν1]
  obtain ⟨C, hCprod⟩ := hpp Cpr p.qMid (by linarith only [hCpr]) (by linarith only [hq40])
  -- the bulk bound `|E| ≤ A₁ < 2`
  have hA2 : max |a| |b| < 2 := max_lt (abs_lt.2 ⟨ha, by linarith only [hab, hb]⟩) (abs_lt.2 ⟨by linarith only [ha, hab], hb⟩)
  have hAx : ∀ x ∈ Set.Icc a b, |x| ≤ max |a| |b| := fun x hx => abs_le.2
    ⟨by linarith only [neg_abs_le a, le_max_left |a| |b|, hx.1], by linarith only [le_abs_self b, le_max_right |a| |b|, hx.2]⟩
  have hA0 : 0 ≤ max |a| |b| := (abs_nonneg a).trans (le_max_left _ _)
  have hA₁ : 3 / 2 + max |a| |b| / 4 < 2 := by linarith only [hA2]
  have h4A : 0 < 4 - (3 / 2 + max |a| |b| / 4) ^ 2 := by nlinarith only [hA₁, hA0]
  have hK₂ : 0 < 2 * |Ccor| + 8 / (4 - (3 / 2 + max |a| |b| / 4) ^ 2) := by positivity
  have hev := (eventually_large (max (max (10 ^ 4) (Cpr * p.qMid)) (max (max C 0) (max Cemp
      (64 / (4 - (3 / 2 + max |a| |b| / 4) ^ 2))))) _ hK₂)
  have hM := (QD.Lib.LengthLarge.eventually_forall_lengthJ (by linarith only [hB2]) hev).and
    ((QD.Lib.ErrorBoundSmall.eventually_errorBoundA_le_of_pos hB2 Ca (by norm_num : (0 : ℝ) < 1 / 2)).and
      ((eventually_bulk hB2 hCbulk (by linarith only [hA2] : (0 : ℝ) < (1 - max |a| |b| / 2) / 2)).and
        (eventually_ge_atTop 1)))
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 hM
  refine ⟨M₀, fun M hM c hc hdeg j hj Λ hΛ E hE 𝒢 _ => ?_⟩
  obtain ⟨hlarge, herr, hbulk, hM1⟩ := hM₀ M hM
  dsimp only
  intro H V gt hH _ hDir hCorr
  obtain ⟨hV, hpb, -, -, -, -, hXpp, -, hKt, hbox⟩ := hCorr
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have hk : k + 1 - 1 = k := Nat.add_sub_cancel k 1
  rw [hk] at hV hXpp hKt hbox
  obtain ⟨hX1, hX3⟩ := hlarge k
  simp only [max_le_iff] at hX1
  obtain ⟨⟨hJm, hCq⟩, ⟨hC1, hC0⟩, hCe, h64⟩ := hX1
  obtain ⟨a₀, hΛ⟩ := hΛ
  have hJ0 : 0 < lengthJ M p.B (k + 1) := by
    change 0 < lengthJ M p.B k ^ p.B
    exact Real.rpow_pos_of_pos (by linarith only [hJm]) _
  have hEA : |E| ≤ 3 / 2 + max |a| |b| / 4 := by
    have h1 := QD.Lib.BulkInterval.abs_le_of_mem_intervalJ hab hAx hE
    have h2 := hbulk (k + 1)
    linarith only [h1, h2]
  have hsm := hX3
  refine main_core (by omega : 0 < M) (fun x j => hcs.le.trans (hc x j))
    hdeg hΛ rfl rfl hH hJm hB2 hexp hBs hq40 hq₁ hγ0 hγ11 hCpr
    hCq (le_max_right _ _) (max_le hC1 hC0) hCe0 hCe hEA (by linarith only [hA₁])
    ?_ hsm ?_ (fun x u y => (hCprod _ hJ0 x u y).trans ?_) hDir hV hpb hXpp hKt (fun Q hQ hQb => (hbox Q hQ hQb).2)
  · have h1 := h64
    rw [div_le_iff₀ h4A, mul_comm] at h1
    exact h1
  · have h1 := herr k
    have h0 : 0 ≤ lengthJ M p.B k ^ (-0.1 : ℝ) := Real.rpow_nonneg (by linarith only [hJm]) _
    have h2 : Ccor * lengthJ M p.B k ^ (-0.1 : ℝ) ≤ |Ccor| * lengthJ M p.B k ^ (-0.1 : ℝ) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) h0
    have h3 : 0 ≤ 8 / (4 - (3 / 2 + max |a| |b| / 4) ^ 2) * lengthJ M p.B k ^ (-0.1 : ℝ) :=
      mul_nonneg (div_nonneg (by norm_num) h4A.le) h0
    have h4 : (2 * |Ccor| + 8 / (4 - (3 / 2 + max |a| |b| / 4) ^ 2)) * lengthJ M p.B k ^ (-0.1 : ℝ) =
        2 * (|Ccor| * lengthJ M p.B k ^ (-0.1 : ℝ)) + 8 / (4 - (3 / 2 + max |a| |b| / 4) ^ 2) *
          lengthJ M p.B k ^ (-0.1 : ℝ) := by ring
    linarith only [h1, h2, h3, h4, hsm]
  · have hp0 : ∀ x y : Fin 3 → ℤ, 0 ≤ profile Cpr p.qMid (lengthJ M p.B (k + 1)) x y := fun x y =>
      (QD.Lib.M9RemovalProfile.profile_pos (by positivity) _ _).le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (hp0 _ _))
      (add_nonneg (hp0 _ _) (hp0 _ _))

end QD.M9Removal
