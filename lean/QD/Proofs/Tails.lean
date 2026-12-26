module

public import QD.Statements.M15.Tails
public import QD.Statements.M10.M10Density
public import QD.Statements.M15.IncrementsCharacter
public import QD.Statements.M15.IncrementsColumns
public import QD.Statements.M15.IncrementsTime
public import QD.Statements.M7.Longprofile
public import QD.Statements.P1.Moments
public import QD.Statements.M10.PPositivity
public import QD.Statements.M9.Induction
public import QD.Proofs.Tails.StepOne
public import QD.Proofs.Tails.StepTwo
public import QD.Proofs.Tails.StepThree
public import QD.Proofs.Tails.Assembly

/-!
# Proposition 20.1: time increments and spatial tails

At each sample a calculus is selected, a failing one if there is one
(`select_reduce`). Step 1 (`step_one`): the spatial tails, by (Lemma 20.4), Markov's inequality on dyadic annuli and a
mesh in `(E, δ, t)`; it is used twice, for (20.2) and for the tails beyond `r²` that control the change of `q`. Step 2
(`step_two`): the event `Ω_e` on which the diagonal resolvent blocks at the sites `|x₀| ≤ C₀ r` are at most `r^{ν_t/100}`, by
the first bound of (1.8) and Markov's inequality; on it the filtered inputs have mass at most `𝒦 δ` (`mass_le`, by
Poisson kernels). Step 3 (`step_three`): the increments, by (Lemma 20.5) on `Ω_e`, Markov's inequality and a mesh in
`(E, δ, t, t', q)`.

Inputs used: `QD.IncrementsCharacter.Stmt`, `QD.IncrementsTime.Stmt`, `QD.Moments.Stmt`,
`UnboundedSpectral.BorelCalculusAlgebra.Stmt`. Inputs not used: `QD.M10Density.Stmt`, `QD.IncrementsColumns.Stmt`,
`QD.Longprofile.Stmt`, `QD.PPositivity.Stmt`, `QD.Induction.Stmt` (Lemma 20.3 enters only through
Lemma 20.4 and Lemma 20.5, which are hypotheses).
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff ENNReal InnerProductSpace

theorem QD.Tails.proof : QD.M10Density.Stmt → QD.IncrementsCharacter.Stmt → QD.IncrementsColumns.Stmt →
    QD.IncrementsTime.Stmt → QD.Longprofile.Stmt → QD.Moments.Stmt → QD.PPositivity.Stmt → QD.Induction.Stmt →
    UnboundedSpectral.BorelCalculusAlgebra.Stmt → QD.Tails.Stmt := by
  intro _ hChar _ hTime _ hMom _ _ hAlg μc cstar Rdep hlaw T C₀ margin Lb hT hC₀ hm L hL νt ε m N D hν0 hν1 hε
    hm0 _
  -- the profiles, with a nonnegative bound of their supports
  set Lb' : ℝ := max Lb 0 with hLb'd
  have hLb' : 0 ≤ Lb' := le_max_right _ _
  have hL' : ∀ χ ∈ L, ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ Set.Icc (-Lb') Lb' := fun χ hχ =>
    ⟨(hL χ hχ).1, (hL χ hχ).2.trans (Set.Icc_subset_Icc (neg_le_neg (le_max_left _ _)) (le_max_left _ _))⟩
  -- the exponents
  obtain ⟨b₁, k₁, hb₁, hb₁1, hb₁2, hκ₁, hkD₁⟩ := QD.Tails.exists_params ε m N D hε hm0
  obtain ⟨b₂, k₂, hb₂, hb₂1, hb₂2, hκ₂, hkD₂⟩ := QD.Tails.exists_params 1 0 12 D one_pos le_rfl
  obtain ⟨Kp, hKp0, hKp⟩ := QD.Tails.exists_bound_list L hL' (max k₁ k₂ + 4)
  have hK₀ : ∀ χ ∈ L, ∀ θ, |χ θ| ≤ Kp := fun χ hχ θ => by
    have := hKp χ hχ 0 (by omega) θ
    rwa [iteratedDeriv_zero] at this
  have hK₁ : ∀ χ ∈ L, ∀ θ, |iteratedDeriv 1 χ θ| ≤ Kp := fun χ hχ θ => hKp χ hχ 1 (by omega) θ
  set m₂ : ℕ := ⌈5 * (D + 70) / νt⌉₊ + 1 with hm₂d
  have hm₂1 : 1 ≤ m₂ := Nat.le_add_left 1 _
  have hm₂D : D + 70 ≤ νt * m₂ / 5 := by
    have h := Nat.le_ceil (5 * (D + 70) / νt)
    have h' : 5 * (D + 70) / νt ≤ m₂ := by rw [hm₂d]; push_cast; linarith
    rw [div_le_iff₀ hν0] at h'
    linarith
  set m₁ : ℝ := max 1 (100 * (D + 3) / νt) with hm₁d
  have hm₁ : D + 3 ≤ νt / 100 * m₁ := by
    have h := mul_le_mul_of_nonneg_left (le_max_right 1 (100 * (D + 3) / νt)) (by positivity : (0 : ℝ) ≤ νt / 100)
    rw [← hm₁d] at h
    refine le_trans (le_of_eq ?_) h
    field_simp
  have hm₁0 : 0 < m₁ := lt_of_lt_of_le one_pos (le_max_left _ _)
  -- the bulk interval of Step 2
  set a : ℝ := -2 + min margin 1 / 2 with had
  set b : ℝ := 2 - min margin 1 / 2 with hbd
  have hmin0 : 0 < min margin 1 := lt_min hm one_pos
  have hmin1 : min margin 1 ≤ 1 := min_le_right _ _
  obtain ⟨C₂, hC₂⟩ := hMom cstar hlaw.2.1 hlaw.2.2.1 a b (by linarith) (by linarith) (by linarith)
  obtain ⟨M₀m, C₁m, hMm⟩ := hC₂ m₁ (le_max_left _ _)
  obtain ⟨M₀t₁, hMt₁⟩ := hTime μc cstar Rdep hlaw margin Lb' Kp hm k₁
  obtain ⟨M₀t₂, hMt₂⟩ := hTime μc cstar Rdep hlaw margin Lb' Kp hm k₂
  obtain ⟨M₀c, hMc⟩ := hChar μc cstar Rdep hlaw margin Lb' Kp hm m₂ hm₂1
  refine ⟨max (max (max M₀t₁ M₀t₂) (max M₀c ⌈M₀m⌉₊)) 1, fun M hM => ?_⟩
  have hMpos : 0 < M := by omega
  obtain ⟨Ct₁, hCt₁⟩ := hMt₁ M (by omega)
  obtain ⟨Ct₂, hCt₂⟩ := hMt₂ M (by omega)
  obtain ⟨Cc, hCc⟩ := hMc M (by omega)
  have hMm' : M₀m ≤ (M : ℝ) := Nat.ceil_le.1 (by omega)
  set K𝒦 : ℝ := max 1 (Kp ^ 2 * (4 * Lb' + 6)) with hK𝒦d
  have hK𝒦1 : 1 ≤ K𝒦 := le_max_left _ _
  obtain ⟨C₁a, r₁a, hS1a⟩ := QD.Tails.step_one hAlg hMpos hLb' hL' hK₀ hK₁ hKp0 hm hT hC₀ hε hm0 hb₁ hb₁1 hb₁2 hκ₁
    hkD₁ (le_max_right Ct₁ 0)
  obtain ⟨C₁b, r₁b, hS1b⟩ := QD.Tails.step_one (ε := 1) (m := 0) (N := 12) hAlg hMpos hLb' hL' hK₀ hK₁ hKp0 hm hT
    hC₀ one_pos le_rfl hb₂ hb₂1 hb₂2 hκ₂ hkD₂ (le_max_right Ct₂ 0)
  obtain ⟨C₃, r₃, hS3⟩ := QD.Tails.step_three hAlg hMpos hLb' hL' hK₀ hK₁ hKp0 hKp0 hm hT hC₀ hν0 hν1 hm₂D
    (le_max_right Cc 0) (by linarith : (0 : ℝ) ≤ K𝒦)
  set Cm : ℝ := (2 * C₀ + 3) ^ 3 * max C₁m 0 with hCm
  refine ⟨max (max (max r₁a r₁b) (max r₃ 2)) (max C₁a 0 + max C₁b 0 + max C₃ 0 + Cm), ?_⟩
  intro Ω _ P c H hP hmap hcond r hr
  have hr1a : r₁a ≤ r := le_trans (by simp) hr
  have hr1b : r₁b ≤ r := le_trans (by simp) hr
  have hr3 : r₃ ≤ r := le_trans (by simp) hr
  have hr2 : 2 ≤ r := le_trans (by simp) hr
  have hrC : max C₁a 0 + max C₁b 0 + max C₃ 0 + Cm ≤ r := le_trans (le_max_right _ _) hr
  have hr0 : 0 < r := by linarith
  have hr1 : 1 ≤ r := by linarith
  obtain ⟨hex, hall⟩ := hMm M hMm' μc Rdep hlaw Ω P c H hmap hcond
  refine QD.Tails.select_reduce P _ _ _ (fun Φf hΦf => ?_)
  have hΦae : ∀ᵐ w ∂P, UnboundedSpectral.IsBorelCalculus (hamOp (H w)).closure (Φf w) :=
    hex.mono fun w hw => hΦf w hw.2
  -- Step 2
  obtain ⟨hlim, hG⟩ := hall Φf hΦae
  classical
  let G0 : Ω → Site → ℝ → Matrix (Fin M) (Fin M) ℂ := fun w x E =>
    if h : ∃ B, IsBoundaryBlock (Φf w) E x x B then h.choose else 0
  have hG0 : ∀ᵐ w ∂P, ∀ x : Site, ∀ E ∈ Set.Icc a b, IsBoundaryBlock (Φf w) E x x (G0 w x E) :=
    hlim.mono fun w hw x E hE => by
      have h := hw x E hE
      have e : G0 w x E = h.choose := dite_eq_left h
      rw [e]
      exact h.choose_spec
  have hmom := hG G0 hG0
  obtain ⟨Ωe, hΩe, hPΩe, hΩeprop⟩ := QD.Tails.step_two P Φf
    (fun w => UnboundedSpectral.IsBorelCalculus (hamOp (H w)).closure (Φf w)) hΦae G0 (a := a) (b := b)
    (h := Real.exp (-(12 * (M : ℝ) ^ (0.9 : ℝ)))) (C := max C₁m 0) hm₁0 (QD.Tails.siteBox (C₀ * r))
    (fun x _ => ⟨(hmom x).1.1, (hmom x).1.2.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))⟩)
    (K := r ^ (νt / 100)) (by positivity)
  have hmass : ∀ w ∈ Ωe, ∀ χ ∈ L, ∀ E δ : ℝ, IsAdmissibleCenter margin χ E δ → 0 < δ →
      ∀ x₀ ∈ QD.Tails.siteBox (C₀ * r), ∀ o : Fin M,
        ‖Φf w (filterFn χ E δ) (basisVec x₀ o)‖ ^ 2 ≤ K𝒦 * r ^ (νt / 100) * δ := by
    intro w hw χ hχ E δ hadm hδ0 x₀ hx₀ o
    obtain ⟨hcal, hbd⟩ := hΩeprop w hw
    have h := QD.Tails.mass_le hAlg hcal (basisVec x₀ o) (hL' χ hχ).1.continuous hLb' (hL' χ hχ).2 (hK₀ χ hχ) hm
      hadm hδ0 (Real.exp_pos _) (by positivity)
      (fun E hE η hη hηh => (QD.Tails.im_inner_res_le (Φf w) _ x₀ o).trans (hbd x₀ hx₀ E hE η hη hηh))
    have hK : Kp ^ 2 * (4 * Lb' + 6) ≤ K𝒦 := le_max_right _ _
    exact h.trans (by gcongr)
  have h𝒦1 : 1 ≤ K𝒦 * r ^ (νt / 100) :=
    one_le_mul_of_one_le_of_one_le hK𝒦1 (Real.one_le_rpow hr1 (by positivity))
  -- the hypotheses of the three steps
  have hTH₁ : QD.Tails.TailHyp P Φf L margin k₁ (max Ct₁ 0) := by
    intro χ hχ E δ hadm hδ0 hδ1 u x₀ R hR
    obtain ⟨⟨-, hint, hbd⟩, -⟩ := hCt₁ Ω P c H hP hmap hcond Φf hΦae χ E δ (hL' χ hχ).1 (hL' χ hχ).2
      (fun i hi θ => hKp χ hχ i (by omega) θ) hδ0 hδ1 hadm u x₀ R hR
    refine ⟨hint, hbd.trans ?_⟩
    have hmn : 0 ≤ min 1 (√(max |u| δ⁻¹) * (√(max |u| δ⁻¹) / R) ^ (2 * k₁)) :=
      le_min zero_le_one (by positivity)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ0.le) hmn
  have hTH₂ : QD.Tails.TailHyp P Φf L margin k₂ (max Ct₂ 0) := by
    intro χ hχ E δ hadm hδ0 hδ1 u x₀ R hR
    obtain ⟨⟨-, hint, hbd⟩, -⟩ := hCt₂ Ω P c H hP hmap hcond Φf hΦae χ E δ (hL' χ hχ).1 (hL' χ hχ).2
      (fun i hi θ => hKp χ hχ i (by omega) θ) hδ0 hδ1 hadm u x₀ R hR
    refine ⟨hint, hbd.trans ?_⟩
    have hmn : 0 ≤ min 1 (√(max |u| δ⁻¹) * (√(max |u| δ⁻¹) / R) ^ (2 * k₂)) :=
      le_min zero_le_one (by positivity)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ0.le) hmn
  have hρ : ∀ δ : ℝ, r ^ (-2 : ℝ) ≤ δ → 0 < δ := fun δ hδ => lt_of_lt_of_le (by positivity) hδ
  obtain ⟨B1a, hPB1a, hB1a⟩ := hS1a r hr1a Ω P Φf hTH₁
  obtain ⟨B1b, hPB1b, hB1b⟩ := hS1b r hr1b Ω P Φf hTH₂
  obtain ⟨B3, hPB3, hB3⟩ := hS3 r hr3 Ω P Φf Ωe hΩe
    (fun χ₁ hχ₁ χ₂ hχ₂ E δ hadm₁ hadm₂ hδ hδ1 x₀ hx₀ y₀ hy₀ o o' q t t' => by
      obtain ⟨hint, hbd⟩ := hCc Ω P c H hP hmap hcond Φf hΦae χ₁ χ₂ E δ (hL' χ₁ hχ₁).1 (hL' χ₁ hχ₁).2
        (fun i hi θ => hKp χ₁ hχ₁ i (by omega) θ) (hL' χ₂ hχ₂).1 (hL' χ₂ hχ₂).2
        (fun i hi θ => hKp χ₂ hχ₂ i (by omega) θ) hadm₁ hadm₂ (hρ δ hδ) hδ1 x₀ y₀ (basisVec x₀ o) (basisVec y₀ o')
        (QD.Tails.norm_basisVec x₀ o) (QD.Tails.norm_basisVec y₀ o') (QD.Tails.basisVec_support x₀ o)
        (QD.Tails.basisVec_support y₀ o') Ωe (K𝒦 * r ^ (νt / 100)) hΩe h𝒦1
        (fun w hw => ⟨hmass w hw χ₁ hχ₁ E δ hadm₁ (hρ δ hδ) x₀ hx₀ o,
          hmass w hw χ₂ hχ₂ E δ hadm₂ (hρ δ hδ) y₀ hy₀ o'⟩) r q t t' hr2
      refine ⟨hint, hbd.trans ?_⟩
      gcongr
      exact le_max_left _ _)
  refine ⟨((Ωeᶜ ∪ B1a) ∪ B1b) ∪ B3, ?_, ?_⟩
  · -- the probability of the bad event
    have hΩc : P Ωeᶜ ≤ ENNReal.ofReal (Cm * r ^ (-D)) := hPΩe.trans (ENNReal.ofReal_le_ofReal
      (QD.Tails.step_two_numeric hr1 hC₀ (le_max_right _ _) hm₁))
    have hmono : ∀ C' : ℝ, P B1a ≤ ENNReal.ofReal (C' * r ^ (-D)) →
        P B1a ≤ ENNReal.ofReal (max C' 0 * r ^ (-D)) := fun C' h =>
      h.trans (ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_left _ _))
    have h1a := hmono C₁a hPB1a
    have h1b : P B1b ≤ ENNReal.ofReal (max C₁b 0 * r ^ (-D)) :=
      hPB1b.trans (ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_left _ _))
    have h3 : P B3 ≤ ENNReal.ofReal (max C₃ 0 * r ^ (-D)) :=
      hPB3.trans (ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_left _ _))
    have hrD : 0 ≤ r ^ (-D) := by positivity
    have hCm0 : 0 ≤ Cm := by positivity
    calc P (((Ωeᶜ ∪ B1a) ∪ B1b) ∪ B3) ≤ P Ωeᶜ + P B1a + P B1b + P B3 :=
          (measure_union_le _ _).trans (add_le_add_left ((measure_union_le _ _).trans
            (add_le_add_left (measure_union_le _ _) _)) _)
      _ ≤ ENNReal.ofReal (Cm * r ^ (-D)) + ENNReal.ofReal (max C₁a 0 * r ^ (-D)) +
            ENNReal.ofReal (max C₁b 0 * r ^ (-D)) + ENNReal.ofReal (max C₃ 0 * r ^ (-D)) := by gcongr
      _ = ENNReal.ofReal ((max C₁a 0 + max C₁b 0 + max C₃ 0 + Cm) * r ^ (-D)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_right _ _)
  · -- outside the bad event
    intro w hw
    simp only [Set.mem_union, not_or, Set.mem_compl_iff, not_not] at hw
    obtain ⟨⟨⟨hwΩ, hw1a⟩, hw1b⟩, hw3⟩ := hw
    obtain ⟨hcal, -⟩ := hΩeprop w hwΩ
    refine ⟨⟨Φf w, hcal⟩, ?_⟩
    intro χ₁ hχ₁ χ₂ hχ₂ E δ hadm₁ hadm₂ hδ hδ1 x₀ y₀ hx₀ hy₀
    have htail2 : ∀ χ ∈ L, ∀ E δ : ℝ, IsAdmissibleCenter margin χ E δ → r ^ (-2 : ℝ) ≤ δ → δ ≤ 1 → ∀ y₀ : Site,
        Site.norm y₀ ≤ C₀ * r → ∀ t : ℝ, |t| ≤ T →
        ∑' x, (if r ^ 2 < Site.norm (x - y₀) then
          hsNorm (siteBlock M (QD.Tails.colOp (Φf w) χ E δ r t) x y₀) ^ 2 else 0) ≤ (r ^ 12)⁻¹ := by
      intro χ hχ E δ hadm hδ hδ1 y₀ hy₀ t ht
      have h := (hB1b w hw1b _ hcal χ hχ E δ hadm hδ hδ1 y₀ hy₀ t ht).2
      have e2 : r ^ ((1 : ℝ) + 1) = r ^ 2 := by
        rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two]
      have e12 : r ^ (-(12 : ℝ)) = (r ^ 12)⁻¹ := by
        rw [Real.rpow_neg hr0.le]
        norm_cast
      calc ∑' x, (if r ^ 2 < Site.norm (x - y₀) then
            hsNorm (siteBlock M (QD.Tails.colOp (Φf w) χ E δ r t) x y₀) ^ 2 else 0)
          = ∑' x, (if r ^ ((1 : ℝ) + 1) < Site.norm (x - y₀) then
              (1 + Site.norm (x - y₀) / r) ^ (0 : ℝ) *
                hsNorm (siteBlock M (evol (Φf w) (r ^ 2 * t) ∘L Φf w (filterFn χ E δ)) x y₀) ^ 2 else 0) :=
            tsum_congr fun x => by simp only [e2, Real.rpow_zero, one_mul, QD.Tails.colOp]
        _ ≤ δ * r ^ (-(12 : ℝ)) := h
        _ ≤ (r ^ 12)⁻¹ := by
            rw [e12]
            exact mul_le_of_le_one_left (by positivity) hδ1
    refine ⟨hB3 w hwΩ hw3 _ hcal htail2 χ₁ hχ₁ χ₂ hχ₂ E δ hadm₁ hadm₂ hδ hδ1 x₀ y₀ hx₀ hy₀, ?_⟩
    intro t ht χ hχ
    have hχL : χ ∈ L ∧ IsAdmissibleCenter margin χ E δ := by
      rcases List.mem_pair.1 hχ with rfl | rfl
      · exact ⟨hχ₁, hadm₁⟩
      · exact ⟨hχ₂, hadm₂⟩
    exact hB1a w hw1a _ hcal χ hχL.1 E δ hχL.2 hδ hδ1 x₀ hx₀ t ht
