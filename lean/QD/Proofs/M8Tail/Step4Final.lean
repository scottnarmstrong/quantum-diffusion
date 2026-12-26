module

public import QD.Proofs.M8Tail.Step4Cover
public import QD.Proofs.M8Tail.Step4Count
public import QD.Proofs.M8Tail.Step4Osc
public import QD.Proofs.M8Tail.Step3Tail
public import QD.Lib.M6Path
public import QD.Lib.RangeOne

/-!
# Steps 2–4 of Lemma 13.9: the union over the mesh

`steps_2_4_of (hrow : RowBound) (hdet : DetTail) (hosc : OscBound) : Stmt`: the statement's conclusion from (13.24) (Step 1),
the tail of the deterministic continuation (Steps 2–3) and the oscillation between mesh points (Step 4). Constants: `μmax` the
minimum of `1/16` and the three thresholds, `μ₀max` the minimum of the three and `μ/2`, `q*₀` the maximum, `K = 11C_vol + 302`,
mesh spacing `δ = ℓ_in^{-10C_vol-300}`. The bad event lies in the union over the tests `(t_k, j, y, tr)` (mesh point, parameter,
row, orientation) of the events of `RowBound` (right side of `t_k`, `s₁ = stepStart`, when `s₁ < t_k`) and `OscBound`
(`point_cover`), each of probability `≤ ℓ_in^{-K}`, and `card_tests_le` bounds the sum by `ε`.
* `measure_le_of_tests`: the union bound;
* `large_facts`: the conditions on a large `ℓ_in`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ENNReal ComplexOrder

namespace QD.M8Tail

/-- The union bound over a finite set of tests, two events per test. -/
lemma measure_le_of_tests {Ω ι : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) (I : Finset ι) (A B : ι → Set Ω)
    {X : Set Ω} {x ε : ℝ} (hx : 0 ≤ x) (hA : ∀ i ∈ I, P (A i) ≤ ENNReal.ofReal x)
    (hB : ∀ i ∈ I, P (B i) ≤ ENNReal.ofReal x) (hX : X ⊆ ⋃ i ∈ I, (A i ∪ B i)) (hε : 2 * (I.card : ℝ) * x ≤ ε) :
    P X ≤ ENNReal.ofReal ε := by
  calc P X ≤ P (⋃ i ∈ I, (A i ∪ B i)) := measure_mono hX
    _ ≤ ∑ i ∈ I, P (A i ∪ B i) := measure_biUnion_finset_le I _
    _ ≤ ∑ _i ∈ I, ENNReal.ofReal (x + x) := Finset.sum_le_sum fun i hi => by
        rw [ENNReal.ofReal_add hx hx]
        exact (measure_union_le _ _).trans (add_le_add (hA i hi) (hB i hi))
    _ = ENNReal.ofReal (I.card • (x + x)) := by rw [Finset.sum_const, ENNReal.ofReal_nsmul]
    _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal (by rw [nsmul_eq_mul]; linarith)

/-- The conditions on a large `ℓ_in`. -/
lemma large_facts (Cvol : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ L : ℝ in Filter.atTop,
    1 ≤ L ∧ 3 ≤ L ^ ((10 : ℝ) ^ (-8 : ℤ)) ∧ Cvol * Real.log L ≤ L ∧ 128 ≤ ε * L := by
  have hr : (0 : ℝ) < (10 : ℝ) ^ (-8 : ℤ) := by positivity
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ), (tendsto_rpow_atTop hr).eventually_ge_atTop 3,
    QD.Lib.M8Shared.large_length Cvol, Filter.eventually_ge_atTop (128 / ε)] with L h1 h2 h3 h4
  refine ⟨h1, h2, h3.2.2.1.trans ?_, ?_⟩
  · conv_rhs => rw [← Real.rpow_one L]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  · rw [div_le_iff₀ hε] at h4
    linarith

/-- **Steps 2–4 of Lemma 13.9**: (13.24), the tail of the deterministic continuation and the
oscillation between mesh points give the statement's statement. -/
theorem steps_2_4_of (hrow : RowBound) (hdet : DetTail) (hosc : OscBound) : Stmt := by
  intro cstar hc0 hc1 a b ha hab hb Cpr hCpr c₁ C₁ hc₁ hc₁' hC₁
  obtain ⟨μr, hμr, hR⟩ := hrow cstar hc0 hc1 a b ha hab hb Cpr hCpr c₁ C₁ hc₁ hc₁' hC₁
  obtain ⟨μd, hμd, hD⟩ := hdet cstar hc0 hc1 a b ha hab hb Cpr hCpr c₁ C₁ hc₁ hc₁' hC₁
  obtain ⟨μo, hμo, hO⟩ := hosc cstar hc0 hc1 a b ha hab hb Cpr hCpr c₁ C₁ hc₁ hc₁' hC₁
  refine ⟨min (min μr μd) (min μo (1 / 16)), lt_min (lt_min hμr hμd) (lt_min hμo (by norm_num)),
    (min_le_right _ _).trans (min_le_right _ _), fun μ hμ0 hμ1 => ?_⟩
  obtain ⟨μ₀r, hμ₀r, hR⟩ := hR μ hμ0 (hμ1.trans ((min_le_left _ _).trans (min_le_left _ _)))
  obtain ⟨μ₀d, hμ₀d, hD⟩ := hD μ hμ0 (hμ1.trans ((min_le_left _ _).trans (min_le_right _ _)))
  obtain ⟨μ₀o, hμ₀o, hO⟩ := hO μ hμ0 (hμ1.trans ((min_le_right _ _).trans (min_le_left _ _)))
  refine ⟨min (min μ₀r μ₀d) (min μ₀o (μ / 2)), lt_min (lt_min hμ₀r hμ₀d) (lt_min hμ₀o (by linarith)),
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith), fun μ₀ hμ₀0 hμ₀1 b₁ b₂ hb₁ hb₁₂ Cvol hCvol
      qpol hqpol => ?_⟩
  obtain ⟨qr, hR⟩ := hR μ₀ hμ₀0 (hμ₀1.trans ((min_le_left _ _).trans (min_le_left _ _))) b₁ b₂ hb₁ hb₁₂ Cvol hCvol
    qpol hqpol
  obtain ⟨qd, hD⟩ := hD μ₀ hμ₀0 (hμ₀1.trans ((min_le_left _ _).trans (min_le_right _ _))) b₁ b₂ hb₁ hb₁₂ Cvol hCvol
    qpol hqpol
  obtain ⟨qo, hO⟩ := hO μ₀ hμ₀0 (hμ₀1.trans ((min_le_right _ _).trans (min_le_left _ _))) b₁ b₂ hb₁ hb₁₂ Cvol hCvol
    qpol hqpol
  refine ⟨max (max qr qd) qo, fun qStar hqS qin cbox hcbox Cgrid hCgrid ε hε => ?_⟩
  obtain ⟨Mr, hR⟩ := hR qStar ((le_max_left _ _).trans ((le_max_left _ _).trans hqS)) qin cbox hcbox Cgrid hCgrid
    (11 * Cvol + 302)
  obtain ⟨Md, hD⟩ := hD qStar ((le_max_right _ _).trans ((le_max_left _ _).trans hqS)) qin cbox hcbox Cgrid hCgrid
  obtain ⟨Mo, hO⟩ := hO qStar ((le_max_right _ _).trans hqS) qin cbox hcbox Cgrid hCgrid (11 * Cvol + 302)
  obtain ⟨Mn, hMn⟩ := exists_large (large_facts Cvol hε)
  refine ⟨max (max Mr Md) (max Mo (max Mn 1)), fun M hM Θ ℓ hset hcell E hE Λ _ hΛ Λobs hobs hΛobs c hc hdeg 𝒢 h𝒢
    hord => ?_⟩
  have hMr : Mr ≤ M := (le_max_left _ _).trans ((le_max_left _ _).trans hM)
  have hMd : Md ≤ M := (le_max_right _ _).trans ((le_max_left _ _).trans hM)
  have hMo : Mo ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans hM)
  have hMn' : Mn ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hM))
  have hM1 : 1 ≤ M := by
    have : (1 : ℝ) ≤ M := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hM))
    exact_mod_cast this
  obtain ⟨hL, h3, hlog, hLε⟩ := hMn M hMn' b₁ b₂ cbox Θ ℓ hset
  obtain ⟨-, hLℓ, hℓ1⟩ := QD.Lib.M8Lengths.ellIn_bounds hM1 hset
  have hRb := hR M hMr Θ ℓ hset hcell E hE Λ hΛ Λobs hobs hΛobs c hc hdeg 𝒢 h𝒢 hord
  have hDp := hD M hMd Θ ℓ hset hcell E hE Λ hΛ Λobs hobs hΛobs c hc hdeg 𝒢 h𝒢 hord
  have hOb := hO M hMo Θ ℓ hset hcell E hE Λ hΛ Λobs hobs hΛobs c hc hdeg 𝒢 h𝒢 hord
  intro S 𝒬 ℓin s₀ sFin jfin Ω mΩ P ℱ W hW sF hsF F hF hPF ℱ' What Hdot hlaw g₀ Ytilde hYm hrule P' Hhat RL RR
    Reached Hside
  have hRb' := hRb Ω mΩ P ℱ W hW sF hsF F hF hPF ℱ' What Hdot hlaw g₀ Ytilde hYm hrule
  have hOb' := hOb Ω mΩ P ℱ W hW sF hsF F hF hPF ℱ' What Hdot hlaw g₀ Ytilde hYm hrule
  have hdd : ∀ ω, DetOne S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar (Hhat ω) (Ytilde ω) (g₀ ω) ∧
      DetZero S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar (Hhat ω) (Ytilde ω) (g₀ ω) := fun ω =>
    hDp (Hhat ω) (fun u => Hdot u ω) (Ytilde ω) (g₀ ω)
      (fun u => ⟨QD.Lib.M6Path.isHermitian_input S _, QD.Lib.RangeOne.isRangeOne_sum_direction S _⟩)
      (fun u => hlaw.2.2.2.1 u ω) (hrule ω)
  have hsF1 : sFin < 1 := by
    have : 0 < ℓ ^ (-2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    change M8.finTime ℓ < 1
    unfold M8.finTime
    linarith
  set δ : ℝ := ℓin ^ (-(10 * Cvol + 300)) with hδ
  have hδ0 : 0 < δ := Real.rpow_pos_of_pos (by linarith) _
  set I : Finset (ℝ × ℕ × Λ × Bool) := meshSet ℓ ℓin δ ×ˢ Finset.range (jfin + 1) ×ˢ Finset.univ ×ˢ Finset.univ
    with hI
  have hmemI : ∀ tk ∈ meshSet ℓ ℓin δ, ∀ j ≤ jfin, ∀ (y : Λ) (tr : Bool), (tk, j, y, tr) ∈ I := fun tk htk j hj y tr => by
    simp only [hI, Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true]
    exact ⟨htk, Nat.lt_succ_of_le hj⟩
  let A : ℝ × ℕ × Λ × Bool → Set Ω := fun i => {ω | stepStart ℓin (M8.eta ℓ i.2.1) i.1 < i.1 ∧
    heightLength (1 - i.1) 0 ≤ heightLength (1 - i.1) (M8.eta ℓ i.2.1) * ℓin ^ ((10 : ℝ) ^ (-8 : ℤ)) ∧
    RowBadRight S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar (Hhat ω) (Ytilde ω) (g₀ ω)
      (stepStart ℓin (M8.eta ℓ i.2.1) i.1) i.1 i.2.2.2 i.2.1 (farInd i.2.2.1.1 (rad ℓin i.1))}
  let B : ℝ × ℕ × Λ × Bool → Set Ω := fun i => {ω | OscBadAt S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar (Hhat ω)
    (Ytilde ω) (g₀ ω) i.1 δ i.2.2.2 i.2.1 (farInd i.2.2.1.1 (rad ℓin i.1))}
  have hI' : ∀ i ∈ I, i.1 ∈ meshSet ℓ ℓin δ ∧ i.2.1 ≤ jfin := fun i hi => by
    simp only [hI, Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true] at hi
    exact ⟨hi.1, Nat.le_of_lt_succ hi.2⟩
  refine measure_le_of_tests P' I A B (x := ℓin ^ (-(11 * Cvol + 302))) (Real.rpow_nonneg (by linarith) _)
    (fun i hi => ?_) (fun i hi => ?_) ?_ ?_
  · obtain ⟨hm, hj⟩ := hI' i hi
    obtain ⟨htk0, htk1⟩ := mem_meshSet_bounds hm
    by_cases hc : stepStart ℓin (M8.eta ℓ i.2.1) i.1 < i.1 ∧
        heightLength (1 - i.1) 0 ≤ heightLength (1 - i.1) (M8.eta ℓ i.2.1) * ℓin ^ ((10 : ℝ) ^ (-8 : ℤ))
    · refine le_trans (measure_mono fun ω hω => hω.2.2) (hRb' (stepStart ℓin (M8.eta ℓ i.2.1) i.1) i.1 true i.2.2.2
        i.2.1 (farInd i.2.2.1.1 (rad ℓin i.1)) (stepStart_ge _ _ _) hc.1 htk1 hj (norm_farInd_le _ _) hc.2
        (stepStart_spec _ _ _))
    · have he : A i = ∅ := Set.eq_empty_of_forall_notMem fun ω hω => hc ⟨hω.1, hω.2.1⟩
      rw [he, measure_empty]
      exact bot_le
  · obtain ⟨hm, hj⟩ := hI' i hi
    exact le_trans (measure_mono fun ω hω => hω) (hOb' i.1 i.2.2.2 i.2.1 (farInd i.2.2.1.1 (rad ℓin i.1))
      (mem_meshSet_bounds hm).1 hj (norm_farInd_le _ _))
  · intro ω hω
    obtain ⟨t, ht0, ht1, side, hreach, j, hj, hrange, g, hg, hfail⟩ := hω
    by_contra hnot
    simp only [Set.mem_iUnion, not_exists] at hnot
    apply hfail
    intro G X h far y
    have hpc := fun tr => point_cover hL hLℓ h3 hsF1 hδ0 (hdd ω).1 (hdd ω).2
      (fun tk htk j' hj' tr' y' h1 h2 hbad => hnot (tk, j', y', tr') (hmemI tk htk j' hj' y' tr') (Or.inl ⟨h1, h2, hbad⟩))
      (fun tk htk j' hj' tr' y' hbad => hnot (tk, j', y', tr') (hmemI tk htk j' hj' y' tr') (Or.inr hbad))
      ht0 ht1 side hreach hj hrange hg tr y
    exact ⟨hpc false, hpc true⟩
  · have hord' : ℓ ^ 2 + (M8.sideLength ℓ : ℝ) ^ 3 ≤ ℓin ^ Cvol := by
      have hΘ : 0 ≤ Θ := (Real.rpow_nonneg (Nat.cast_nonneg M) _).trans hset.2.2.2.1
      have := hord.1
      nlinarith [sq_nonneg (M : ℝ)]
    have hc := card_tests_le (Λ := Λ) hCvol hL hLℓ hΛ hord' hlog hLε
    have hcard : I.card = ((meshSet ℓ ℓin δ).card + 0) * (M8.jFin ℓ ℓin + 1) * Λ.card * 2 := by
      simp only [hI, Finset.card_product, Finset.card_range, Finset.card_univ, Fintype.card_coe, Fintype.card_bool,
        add_zero]
      ring
    rw [hcard]
    exact_mod_cast hc

end QD.M8Tail
