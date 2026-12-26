module

public import QD.Statements.M14.Mass
public import QD.Statements.M15.Tails
public import QD.Statements.M16.M16Tails
public import QD.Lib.L1Shells
public import QD.Lib.ResponseWeight
public import QD.Lib.SampleSum
public import QD.Proofs.M16Tails.Column

/-!
# Proof of `QD.M16Tails.Stmt` (Lemma 22.6, Tails of the position law)

(20.2) of Proposition 20.1 for `{χ}` with `C₀ = C_supp + 1`, `D = 3`, `ν_t = 1/2`,
`N₀ = N + 4l + 2`, summed over the source sites of the ball (Cauchy–Schwarz), and the mass bound of Corollary 19.5
for `Z_H`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ContDiff

namespace QD.M16Tails

variable {M : ℕ}

/-- The sites of the ball of radius `l` about `x₀` are within `(C_supp + 1) r` of the origin once `2l ≤ r`. -/
lemma norm_le_of_mem_ball {x₀ y : Site} {l : ℕ} {Csupp r : ℝ} (hy : y ∈ shellBall x₀ l) (hx₀ : Site.norm x₀ ≤ Csupp * r)
    (hl : 2 * (l : ℝ) ≤ r) : Site.norm y ≤ (Csupp + 1) * r := by
  have h1 : Site.norm1 (y - x₀) ≤ l := QD.Lib.L1Shells.mem_shellBall.1 hy
  have h2 : supDist y x₀ ≤ l := by
    refine Finset.sup_le fun i _ => ?_
    have h3 : |(y - x₀) i| ≤ (l : ℤ) :=
      le_trans (Finset.single_le_sum (f := fun j => |(y - x₀) j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)) h1
    rw [Pi.sub_apply, abs_le] at h3
    omega
  have h4 : Site.norm (y - x₀) ≤ 2 * (l : ℝ) :=
    (QD.Lib.SampleSum.siteNorm_sub_le y x₀).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.2 h2) zero_le_two)
  linarith [QD.Lib.ResponseWeight.site_norm_sub_le y x₀]

/-- The weight and the tail cut at `x`, seen from a source site `y` with `|y| ≤ (C_supp + 1) r`. -/
lemma weight_from_source {x y : Site} {r ε Csupp m : ℝ} (hr : 1 ≤ r) (hCs : 0 < Csupp) (hm : 0 ≤ m)
    (hε : Csupp + 1 ≤ r ^ ε) (hy : Site.norm y ≤ (Csupp + 1) * r) (hx : 2 * r ^ ε < Site.norm x / r) :
    r ^ (1 + ε) < Site.norm (x - y) ∧
      (1 + Site.norm x / r) ^ m ≤ (Csupp + 2) ^ m * (1 + Site.norm (x - y) / r) ^ m := by
  have hr0 : 0 < r := by linarith
  have htri : Site.norm x ≤ Site.norm y + Site.norm (x - y) := by
    linarith [QD.Lib.ResponseWeight.site_norm_sub_le x y]
  have hd : 0 ≤ Site.norm (x - y) / r := div_nonneg (QD.Lib.ResponseWeight.site_norm_nonneg _) hr0.le
  have hx0 : 0 ≤ Site.norm x / r := div_nonneg (QD.Lib.ResponseWeight.site_norm_nonneg _) hr0.le
  constructor
  · have h1 : 2 * r ^ ε * r < Site.norm x := (lt_div_iff₀ hr0).1 hx
    have h2 : (Csupp + 1) * r ≤ r ^ ε * r := mul_le_mul_of_nonneg_right hε hr0.le
    rw [Real.rpow_add hr0, Real.rpow_one, mul_comm]
    linarith
  · rw [← Real.mul_rpow (by linarith) (by linarith)]
    refine Real.rpow_le_rpow (by linarith) ?_ hm
    have h1 : Site.norm x / r ≤ (Csupp + 1) + Site.norm (x - y) / r := by
      rw [div_le_iff₀ hr0, add_mul, div_mul_cancel₀ _ hr0.ne']
      linarith
    nlinarith [mul_nonneg hCs.le hd]

/-- The number of sites of a ball of radius `l`. -/
lemma card_ball_le_cube (x₀ : Site) (l : ℕ) : ((shellBall x₀ l).card : ℝ) ≤ (2 * (l : ℝ) + 1) ^ 3 := by
  have h : (shellBall x₀ l).card ≤ (2 * l + 1) ^ 3 := by
    refine (Finset.card_filter_le _ _).trans_eq ?_
    rw [Pi.card_Icc]
    have h1 : ∀ i : Fin 3, (Finset.Icc (x₀ i - (l : ℤ)) (x₀ i + (l : ℤ))).card = 2 * l + 1 := by
      intro i
      rw [Int.card_Icc]
      omega
    exact (Finset.prod_congr rfl fun i _ => h1 i).trans (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
  exact_mod_cast h

/-- The arithmetic of the proof of Lemma 22.6: `δ / Z_H` is at most `r^{4l+1}`. -/
lemma tail_arithmetic {r δ Z β N A : ℝ} {l : ℕ} (hr : 1 ≤ r) (hβ : β ≤ 1) (hA : A ≤ r)
    (hδ : r ^ (-2 : ℝ) ≤ δ) (hZ : r ^ (-(β / 10 ^ 6)) * δ ^ (2 * l + 1) ≤ Z) :
    A * (δ * r ^ (-(N + 4 * (l : ℝ) + 2))) ≤ r ^ (-N) * Z := by
  have hr0 : 0 < r := by linarith
  have hδ0 : 0 < δ := (Real.rpow_pos_of_pos hr0 _).trans_le hδ
  have h1 : r ^ (-(4 * (l : ℝ))) ≤ δ ^ (2 * l) := by
    refine le_of_eq_of_le ?_ (pow_le_pow_left₀ (Real.rpow_nonneg hr0.le _) hδ (2 * l))
    rw [← Real.rpow_mul_natCast hr0.le]
    push_cast
    ring_nf
  have h2 : A * r ^ (-(N + 4 * (l : ℝ) + 2)) ≤ r ^ (-N) * (r ^ (-(β / 10 ^ 6)) * r ^ (-(4 * (l : ℝ)))) := by
    refine (mul_le_mul_of_nonneg_right (hA.trans_eq (Real.rpow_one r).symm) (Real.rpow_nonneg hr0.le _)).trans ?_
    rw [← Real.rpow_add hr0, ← Real.rpow_add hr0, ← Real.rpow_add hr0]
    exact Real.rpow_le_rpow_of_exponent_le hr (by linarith)
  calc A * (δ * r ^ (-(N + 4 * (l : ℝ) + 2))) = δ * (A * r ^ (-(N + 4 * (l : ℝ) + 2))) := by ring
    _ ≤ δ * (r ^ (-N) * (r ^ (-(β / 10 ^ 6)) * δ ^ (2 * l))) := by
        refine mul_le_mul_of_nonneg_left (h2.trans ?_) hδ0.le
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hr0.le _))
          (Real.rpow_nonneg hr0.le _)
    _ = r ^ (-N) * (r ^ (-(β / 10 ^ 6)) * δ ^ (2 * l + 1)) := by ring
    _ ≤ r ^ (-N) * Z := mul_le_mul_of_nonneg_left hZ (Real.rpow_nonneg hr0.le _)

/-- (22.4) from the column tails (20.2) at the source sites and the mass bound. -/
lemma integral_positionLaw_le (Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M) (χ : ℝ → ℝ) {E δ r t ε m N β Csupp : ℝ} {l : ℕ}
    {x₀ : Site} {ψ : Hil M} (hψ : IsLocalPreparation M l x₀ ψ) (hr : 1 ≤ r) (hl : 2 * (l : ℝ) ≤ r)
    (hε : Csupp + 1 ≤ r ^ ε) (hbig : (Csupp + 2) ^ m * (2 * (l : ℝ) + 1) ^ 3 ≤ r) (hCs : 0 < Csupp) (hm : 0 ≤ m)
    (hβ : β ≤ 1) (hx₀ : Site.norm x₀ ≤ Csupp * r) (hδ : r ^ (-2 : ℝ) ≤ δ)
    (hZ : r ^ (-(β / 10 ^ 6)) * δ ^ (2 * l + 1) ≤ filterMass Φ χ E δ ψ)
    (htail : ∀ y : Site, Site.norm y ≤ (Csupp + 1) * r →
      let a : Site → ℝ := fun x =>
        if r ^ (1 + ε) < Site.norm (x - y) then
          (1 + Site.norm (x - y) / r) ^ m *
            hsNorm (siteBlock M (evol Φ (r ^ 2 * t) ∘L Φ (filterFn χ E δ)) x y) ^ 2
        else 0
      Summable a ∧ ∑' x, a x ≤ δ * r ^ (-(N + 4 * (l : ℝ) + 2))) :
    IntegrableOn (fun x : R3 => (1 + ‖x‖) ^ m) {x | 2 * r ^ ε < ‖x‖} (positionLaw Φ χ E δ r t ψ) ∧
      ∫ x in {x : R3 | 2 * r ^ ε < ‖x‖}, (1 + ‖x‖) ^ m ∂positionLaw Φ χ E δ r t ψ ≤ r ^ (-N) := by
  classical
  have hr0 : 0 < r := by linarith
  have hδ0 : 0 < δ := (Real.rpow_pos_of_pos hr0 _).trans_le hδ
  have hZ0 : 0 < filterMass Φ χ E δ ψ :=
    (mul_pos (Real.rpow_pos_of_pos hr0 _) (pow_pos hδ0 _)).trans_le hZ
  set S : Set R3 := {x | 2 * r ^ ε < ‖x‖} with hSdef
  have hS : MeasurableSet S := measurableSet_lt measurable_const measurable_norm
  have hg : ∀ z : R3, 0 ≤ (1 + ‖z‖) ^ m := fun z => Real.rpow_nonneg (by positivity) _
  have hgm : Measurable fun z : R3 => (1 + ‖z‖) ^ m := by fun_prop
  set T : Hil M →L[ℂ] Hil M := evol Φ (r ^ 2 * t) ∘L Φ (filterFn χ E δ) with hT
  have hsupp : ∀ a : Site × Fin M, ψ a ≠ 0 → a.1 ∈ shellBall x₀ l := fun a ha =>
    QD.Lib.L1Shells.mem_shellBall.2 (hψ.2 a ha)
  have hball : ∀ y ∈ shellBall x₀ l, Site.norm y ≤ (Csupp + 1) * r := fun y hy => norm_le_of_mem_ball hy hx₀ hl
  have hC : 0 ≤ (Csupp + 2) ^ m := Real.rpow_nonneg (by linarith) _
  have hlin := setLIntegral_posMeasure_le T hψ.1 (shellBall x₀ l) hsupp r hS (fun z => (1 + ‖z‖) ^ m) hg hC
    (b := δ * r ^ (-(N + 4 * (l : ℝ) + 2)))
    (fun y x => if r ^ (1 + ε) < Site.norm (x - y) then
      (1 + Site.norm (x - y) / r) ^ m * hsNorm (siteBlock M T x y) ^ 2 else 0)
    (fun y _ x => by
      split_ifs
      · exact mul_nonneg (Real.rpow_nonneg (add_nonneg zero_le_one
          (div_nonneg (QD.Lib.ResponseWeight.site_norm_nonneg _) hr0.le)) _) (sq_nonneg _)
      · exact le_rfl)
    (fun y hy => (htail y (hball y hy)).1) (fun y hy => (htail y (hball y hy)).2)
    (fun y hy x hx => by
      have hnorm : ‖r⁻¹ • Site.toE x‖ = Site.norm x / r := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hr0.le, inv_mul_eq_div]
        rfl
      rw [hSdef, Set.mem_ofPred_eq, hnorm] at hx
      obtain ⟨hfar, hw⟩ := weight_from_source hr hCs hm hε (hball y hy) hx
      rw [hnorm, ite_eq_left hfar, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hw (sq_nonneg _))
  have hfinal : ∫⁻ z in S, ENNReal.ofReal ((1 + ‖z‖) ^ m) ∂positionLaw Φ χ E δ r t ψ ≤ ENNReal.ofReal (r ^ (-N)) := by
    have hv : filteredState Φ χ E δ r t ψ = T ψ := rfl
    rw [positionLaw, hv, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
    refine (mul_le_mul_right hlin _).trans ?_
    rw [← ENNReal.ofReal_inv_of_pos hZ0, ← ENNReal.ofReal_mul (inv_nonneg.2 hZ0.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [inv_mul_le_iff₀ hZ0, ← mul_assoc, mul_comm (filterMass Φ χ E δ ψ)]
    exact tail_arithmetic hr hβ
      ((mul_le_mul_of_nonneg_left (card_ball_le_cube x₀ l) hC).trans hbig) hδ hZ
  have hae : 0 ≤ᵐ[(positionLaw Φ χ E δ r t ψ).restrict S] fun z : R3 => (1 + ‖z‖) ^ m :=
    Eventually.of_forall hg
  refine ⟨⟨hgm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hae).2 (hfinal.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hae hgm.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (Real.rpow_nonneg hr0.le _) hfinal

/-- **Lemma 22.6**, from Corollary 19.5 and Proposition 20.1. -/
theorem proof : QD.Mass.Stmt → QD.Tails.Stmt → QD.M16Tails.Stmt := by
  intro hMass hTails μc cstar Rdep hlaw a₀ b₀ ha₀ hab₀ hb₀
  obtain ⟨ν₀max, γ₂max, h1, h2, Cemp₀, qStar₀, m₀, h⟩ := hMass μc cstar Rdep hlaw a₀ b₀ ha₀ hab₀ hb₀
  refine ⟨ν₀max, γ₂max, h1, h2, Cemp₀, qStar₀, m₀, fun p hp k1 k2 k3 k4 hν hγ Cemp hC hq hqm hmq => ?_⟩
  obtain ⟨cD, ν, hcD, hν', h'⟩ := h p hp k1 k2 k3 k4 hν hγ Cemp hC hq hqm hmq
  refine ⟨cD, ν, hcD, hν', fun ν₁ ν₂ σ β hrow hpow hβ a b δmax hab hδmax hδ1 haa hbb χ hχ hsupp hne l Csupp T hCs hT
    ε N m hε hN hm => ?_⟩
  have hM := h' ν₁ ν₂ σ β hrow hpow hβ a b δmax hab hδmax hδ1 haa hbb χ hχ.continuous hsupp hne l Csupp hCs
  have hβ1 : β ≤ 1 := hβ.2.1.le.trans (by norm_num)
  have hβ0 : 0 ≤ β := hβ.1.le
  set margin : ℝ := min (a₀ + 2) (2 - b₀) / 2 with hmargin
  have hmargin0 : 0 < margin := half_pos (lt_min (by linarith) (by linarith))
  have hlist : ∀ f ∈ [χ], ContDiff ℝ ∞ f ∧ tsupport f ⊆ Set.Icc (-1 : ℝ) 1 := by
    intro f hf
    rw [List.mem_singleton.1 hf]
    exact ⟨hχ, hsupp.trans Set.Ioo_subset_Icc_self⟩
  have htl := hTails μc cstar Rdep hlaw T (Csupp + 1) margin 1 hT (by linarith) hmargin0 [χ] hlist
    (1 / 2) ε m (N + 4 * (l : ℝ) + 2) 3 (by norm_num) (by norm_num) hε hm (by norm_num)
  obtain ⟨M₁, hM₁⟩ := hM
  obtain ⟨M₂, hM₂⟩ := htl
  refine ⟨max M₁ M₂, fun M hMM => ?_⟩
  obtain ⟨C₁, hC₁⟩ := hM₁ M ((le_max_left _ _).trans hMM)
  obtain ⟨C₂, hC₂⟩ := hM₂ M ((le_max_right _ _).trans hMM)
  have hev : ∀ᶠ r : ℝ in atTop, 1 ≤ r ∧ 2 * (l : ℝ) ≤ r ∧ Csupp + 1 ≤ r ^ ε ∧
      (Csupp + 2) ^ m * (2 * (l : ℝ) + 1) ^ 3 ≤ r :=
    (eventually_ge_atTop _).and ((eventually_ge_atTop _).and
      (((tendsto_rpow_atTop hε).eventually_ge_atTop _).and (eventually_ge_atTop _)))
  obtain ⟨R, hR⟩ := eventually_atTop.1 hev
  refine ⟨max C₁ 0 + max C₂ 0 + max R 0, fun Ω _ P c H hmodel r hr => ?_⟩
  have hr1 : C₁ ≤ r := by
    linarith [le_max_left C₁ 0, le_max_right C₂ 0, le_max_right R 0]
  have hr2 : C₂ ≤ r := by
    linarith [le_max_left C₂ 0, le_max_right C₁ 0, le_max_right R 0]
  have hrR : R ≤ r := by
    linarith [le_max_left R 0, le_max_right C₁ 0, le_max_right C₂ 0]
  obtain ⟨hrone, hrl, hrε, hrbig⟩ := hR r hrR
  have hr0 : (0 : ℝ) < r := by linarith
  have hE1 := hC₁ Ω P c H hmodel r hr1
  have hE2 := hC₂ Ω P c H hmodel.1 hmodel.2.1 hmodel.2.2 r hr2
  have hpow0 : 0 ≤ (r : ℝ) ^ (-3 : ℝ) := Real.rpow_nonneg hr0.le _
  have hsum : ENNReal.ofReal (C₁ * (r : ℝ) ^ (-3 : ℝ)) + ENNReal.ofReal (C₂ * (r : ℝ) ^ (-3 : ℝ)) ≤
      ENNReal.ofReal ((max C₁ 0 + max C₂ 0 + max R 0) * (r : ℝ) ^ (-3 : ℝ)) := by
    refine (add_le_add (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left C₁ 0) hpow0))
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left C₂ 0) hpow0))).trans ?_
    rw [← ENNReal.ofReal_add (mul_nonneg (le_max_right _ _) hpow0) (mul_nonneg (le_max_right _ _) hpow0), ← add_mul]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (le_max_right _ _)) hpow0)
  refine le_trans (le_trans (measure_mono fun w hw => ?_) (measure_union_le _ _)) ((add_le_add hE1 hE2).trans hsum)
  by_contra hcon
  rw [Set.mem_union, not_or] at hcon
  obtain ⟨hA1, hA2⟩ := hcon
  obtain ⟨_, hΦ, hmass⟩ := not_not.1 hA1
  obtain ⟨_, htails⟩ := not_not.1 hA2
  refine hw ⟨hΦ, fun Φ hcalc E hE x₀ hx₀ ψ hψ δ hδ hδmax' => ?_⟩
  have hδ0 : 0 < δ := (Real.rpow_pos_of_pos hr0 _).trans_le hδ
  obtain ⟨K, _, _, hK⟩ := hmass Φ hcalc
  have hZ : (r : ℝ) ^ (-(β / 10 ^ 6)) * δ ^ (2 * l + 1) ≤ filterMass Φ χ E δ ψ := by
    have h3 := (le_max_left _ _).trans ((hK x₀ hx₀).2 E hE δ hδ0 hδmax' ψ hψ)
    rw [Real.rpow_neg hr0.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos hr0 _)]
    exact h3
  refine ⟨le_trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hrone (by linarith))
    (pow_nonneg hδ0.le _)) hZ, fun t ht => ?_⟩
  have hadm : IsAdmissibleCenter margin χ E δ := by
    intro θ hθ u hu
    obtain ⟨hθ1, hθ2⟩ := hsupp hθ
    obtain ⟨hu1, hu2⟩ := abs_le.1 hu
    have h3 : margin ≤ (a₀ + 2) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
    have h4 : margin ≤ (2 - b₀) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
    have h5 : |δ * θ| ≤ δmax := by
      rw [abs_mul, abs_of_pos hδ0]
      exact (mul_le_mul hδmax' (abs_le.2 ⟨hθ1.le, hθ2.le⟩) (abs_nonneg _) hδmax.le).trans_eq (mul_one _)
    obtain ⟨h6, h7⟩ := abs_le.1 h5
    constructor
    · linarith only [hE.1, haa, h3, h6, hu1, ha₀]
    · linarith only [hE.2, hbb, h4, h7, hu2, hb₀]
  refine integral_positionLaw_le Φ χ hψ hrone hrl hrε hrbig hCs hm hβ1 hx₀ hδ hZ fun y hy => ?_
  exact (htails Φ hcalc χ (List.mem_singleton_self _) χ (List.mem_singleton_self _) E δ hadm hadm hδ
    (hδmax'.trans hδ1) y y hy hy).2 t ht χ List.mem_cons_self

end QD.M16Tails
