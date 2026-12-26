module

public import QD.Statements.P1.Moments
public import QD.Defs.Model.Semicircle
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.Data.Fintype.Pi

/-!
# Proposition 21.1, step 1: the resolvent bound for every calculus, with high probability

proof of Proposition 21.1 ("By the moment bounds (1.8) and Markov's inequality, with probability
`1 - O(r^{-3})` the blocks `G_xx(E + iη)` with `|x| ≤ C_supp r` are bounded by `r^κ`"). For each site the calculus is selected
adversarially (a violating calculus when one exists), so `Moments` applies to it and the event holds for EVERY calculus. The
union runs over the `(2⌈C_supp r⌉ + 1)³` sites of a box.
-/

@[expose] public section

open MeasureTheory Complex

namespace QD.Blocks

/-- The resolvent event: `‖G_xx(E + iη)‖ ≤ K` for every calculus, every `|x| ≤ C_supp r`, `E ∈ [a, b]`,
`0 < η ≤ e^{-12 M^{0.9}}`. -/
def ResGood (a b K Csupp : ℝ) (M r : ℕ) (H : Mat M) : Prop :=
  ∀ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, UnboundedSpectral.IsBorelCalculus (hamOp H).closure Φ →
    ∀ x : Site, Site.norm x ≤ Csupp * r → ∀ E ∈ Set.Icc a b, ∀ η : ℝ, 0 < η →
      η ≤ Real.exp (-(12 * (M : ℝ) ^ (0.9 : ℝ))) →
      matOpNorm (latticeResolventBlock Φ ((E : ℂ) + (η : ℂ) * I) x x) ≤ K

/-- The box `[-N, N]³` of sites. -/
noncomputable def siteBox (N : ℕ) : Finset Site :=
  Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(N : ℤ)) N

lemma card_siteBox (N : ℕ) : (siteBox N).card = (2 * N + 1) ^ 3 := by
  unfold siteBox
  rw [Fintype.card_piFinset]
  simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  omega

lemma mem_siteBox {x : Site} {R : ℝ} (hx : Site.norm x ≤ R) : x ∈ siteBox ⌈R⌉₊ := by
  unfold siteBox
  rw [Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Icc]
  have hi : |(x i : ℝ)| ≤ R := by
    refine le_trans ?_ hx
    have := PiLp.norm_apply_le (Site.toE x) i
    simpa [Site.toE, Site.norm] using this
  have hc : R ≤ (⌈R⌉₊ : ℝ) := Nat.le_ceil R
  rw [abs_le] at hi
  constructor
  · have : -(⌈R⌉₊ : ℝ) ≤ (x i : ℝ) := by linarith
    exact_mod_cast this
  · have : (x i : ℝ) ≤ (⌈R⌉₊ : ℝ) := by linarith
    exact_mod_cast this

lemma card_siteBox_le {Csupp : ℝ} (hC : 0 < Csupp) {r : ℕ} (hr : 1 ≤ r) :
    (((siteBox ⌈Csupp * r⌉₊).card : ℕ) : ℝ) ≤ (2 * Csupp + 3) ^ 3 * (r : ℝ) ^ 3 := by
  rw [card_siteBox]
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hN : (⌈Csupp * r⌉₊ : ℝ) ≤ Csupp * r + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have h2 : (2 * (⌈Csupp * r⌉₊ : ℝ) + 1) ≤ (2 * Csupp + 3) * r := by nlinarith
  push_cast
  calc (2 * (⌈Csupp * r⌉₊ : ℝ) + 1) ^ 3 ≤ ((2 * Csupp + 3) * r) ^ 3 := pow_le_pow_left₀ (by positivity) h2 3
    _ = (2 * Csupp + 3) ^ 3 * (r : ℝ) ^ 3 := by ring

/-- **Step 1.** The resolvent event fails with probability `O(r^{-3})`. -/
theorem resolvent_whp (hMom : QD.Moments.Stmt) {cstar a b : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) {κ : ℝ} (hκ : 0 < κ) {Csupp : ℝ} (hCs : 0 < Csupp) :
    ∃ M₀ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, M₀ ≤ M → ∀ (μc : Measure Cond) (R : ℕ), IsAdmissibleLaw μc cstar R →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (c : Ω → Cond) (H : Ω → Mat M), IsProbabilityMeasure P →
        P.map c = μc → IsConditionalHamiltonian M P c H → ∀ r : ℕ, 1 ≤ r →
          P {w | ¬ ResGood a b ((r : ℝ) ^ κ) Csupp M r (H w)} ≤ ENNReal.ofReal (C * (r : ℝ) ^ (-3 : ℝ)) := by
  classical
  obtain ⟨C₂, hC₂⟩ := hMom cstar hc0 hc1 a b ha hab hb
  have hm1 : (1 : ℝ) ≤ 6 / κ + 1 := le_add_of_nonneg_left (by positivity)
  obtain ⟨M₀, C₁, hMC⟩ := hC₂ (6 / κ + 1) hm1
  refine ⟨M₀, (2 * Csupp + 3) ^ 3 * max C₁ 0, by positivity, ?_⟩
  intro M hM μc R hlaw Ω _ P c H hP hmap hcond r hr
  have _ : IsProbabilityMeasure P := hP
  obtain ⟨hcalc, hrest⟩ := hMC M hM μc R hlaw Ω P c H hmap hcond
  set h : ℝ := Real.exp (-(12 * (M : ℝ) ^ (0.9 : ℝ))) with hh
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < r := by linarith
  -- the bad set at one site
  let V : Site → Set Ω := fun x => {w | ∃ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M,
    UnboundedSpectral.IsBorelCalculus (hamOp (H w)).closure Φ ∧ ∃ E ∈ Set.Icc a b, ∃ η : ℝ, 0 < η ∧ η ≤ h ∧
      (r : ℝ) ^ κ < matOpNorm (latticeResolventBlock Φ ((E : ℂ) + (η : ℂ) * I) x x)}
  have hsite : ∀ x : Site, P (V x) ≤ ENNReal.ofReal (max C₁ 0 / (r : ℝ) ^ 6) := by
    intro x
    let Φsel : Ω → (ℝ → ℂ) → Hil M →L[ℂ] Hil M := fun w =>
      if hv : w ∈ V x then hv.choose
      else if hc : ∃ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, UnboundedSpectral.IsBorelCalculus (hamOp (H w)).closure Φ then
        hc.choose else 0
    have hsel_v : ∀ w (hv : w ∈ V x), Φsel w = hv.choose := fun w hv => by
      simp only [Φsel, hv, dite_true]
    have hcal : ∀ᵐ w ∂P, UnboundedSpectral.IsBorelCalculus (hamOp (H w)).closure (Φsel w) := by
      filter_upwards [hcalc] with w hw
      by_cases hv : w ∈ V x
      · rw [hsel_v w hv]
        exact hv.choose_spec.1
      · have hc := hw.2
        simp only [Φsel, hv, hc, dite_true, dite_false]
        exact hc.choose_spec
    obtain ⟨hbd, hG⟩ := hrest Φsel hcal
    let G0 : Ω → Site → ℝ → Matrix (Fin M) (Fin M) ℂ := fun w y E =>
      if hB : ∃ B, IsBoundaryBlock (Φsel w) E y y B then hB.choose else 0
    have hG0 : ∀ᵐ w ∂P, ∀ y : Site, ∀ E ∈ Set.Icc a b, IsBoundaryBlock (Φsel w) E y y (G0 w y E) := by
      filter_upwards [hbd] with w hw y E hE
      have hB := hw y E hE
      simp only [G0, hB, dite_true]
      exact hB.choose_spec
    obtain ⟨⟨hmeas, hint⟩, -⟩ := hG G0 hG0 x
    set F : Ω → ENNReal := fun w => ⨆ E ∈ Set.Icc a b, ⨆ η ∈ Set.Icc 0 h,
      ENNReal.ofReal ((matOpNorm (if η = 0 then G0 w x E else
        latticeResolventBlock (Φsel w) ((E : ℂ) + (η : ℂ) * I) x x) +
        matOpNorm (matImPart (if η = 0 then G0 w x E else
          latticeResolventBlock (Φsel w) ((E : ℂ) + (η : ℂ) * I) x x))⁻¹) ^ (6 / κ + 1)) with hF
    have hsub : V x ⊆ {w | ENNReal.ofReal ((r : ℝ) ^ 6) ≤ F w} := by
      intro w hv
      have hspec := hv.choose_spec
      obtain ⟨E, hE, η, hη, hηh, hbig⟩ := hspec.2
      rw [← hsel_v w hv] at hbig
      change ENNReal.ofReal ((r : ℝ) ^ 6) ≤ F w
      refine le_trans ?_ (le_iSup₂_of_le E hE (le_iSup₂_of_le η ⟨hη.le, hηh⟩ le_rfl))
      simp only [hη.ne', ite_false]
      refine ENNReal.ofReal_le_ofReal ?_
      set A := matOpNorm (latticeResolventBlock (Φsel w) ((E : ℂ) + (η : ℂ) * I) x x)
      set B := matOpNorm (matImPart (latticeResolventBlock (Φsel w) ((E : ℂ) + (η : ℂ) * I) x x))⁻¹
      have hB0 : 0 ≤ B := norm_nonneg _
      have hK0 : 0 ≤ (r : ℝ) ^ κ := by positivity
      calc (r : ℝ) ^ 6 = (r : ℝ) ^ (6 : ℝ) := by norm_cast
        _ ≤ (r : ℝ) ^ (6 + κ) := Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)
        _ = ((r : ℝ) ^ κ) ^ (6 / κ + 1) := by
          rw [← Real.rpow_mul hr0.le]
          congr 1
          field_simp
        _ ≤ (A + B) ^ (6 / κ + 1) :=
          Real.rpow_le_rpow hK0 (by linarith) (by linarith)
    have hne : ENNReal.ofReal ((r : ℝ) ^ 6) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
      positivity
    calc P (V x) ≤ P {w | ENNReal.ofReal ((r : ℝ) ^ 6) ≤ F w} := measure_mono hsub
      _ ≤ (∫⁻ w, F w ∂P) / ENNReal.ofReal ((r : ℝ) ^ 6) :=
          meas_ge_le_lintegral_div hmeas hne ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal C₁ / ENNReal.ofReal ((r : ℝ) ^ 6) := by gcongr
      _ ≤ ENNReal.ofReal (max C₁ 0) / ENNReal.ofReal ((r : ℝ) ^ 6) := by
          gcongr
          exact le_max_left _ _
      _ = ENNReal.ofReal (max C₁ 0 / (r : ℝ) ^ 6) := (ENNReal.ofReal_div_of_pos (by positivity)).symm
  -- the union over the box
  have hcover : {w | ¬ ResGood a b ((r : ℝ) ^ κ) Csupp M r (H w)} ⊆ ⋃ x ∈ siteBox ⌈Csupp * r⌉₊, V x := by
    intro w hw
    simp only [Set.mem_ofPred_eq, ResGood] at hw
    push Not at hw
    obtain ⟨Φ, hΦ, x, hx, E, hE, η, hη, hηh, hbig⟩ := hw
    exact Set.mem_biUnion (mem_siteBox hx) ⟨Φ, hΦ, E, hE, η, hη, hηh, hbig⟩
  have hcard := card_siteBox_le hCs hr
  calc P {w | ¬ ResGood a b ((r : ℝ) ^ κ) Csupp M r (H w)} ≤ P (⋃ x ∈ siteBox ⌈Csupp * r⌉₊, V x) :=
        measure_mono hcover
    _ ≤ ∑ x ∈ siteBox ⌈Csupp * r⌉₊, P (V x) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _x ∈ siteBox ⌈Csupp * r⌉₊, ENNReal.ofReal (max C₁ 0 / (r : ℝ) ^ 6) := Finset.sum_le_sum fun x _ => hsite x
    _ = ENNReal.ofReal ((siteBox ⌈Csupp * r⌉₊).card * (max C₁ 0 / (r : ℝ) ^ 6)) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal ((2 * Csupp + 3) ^ 3 * max C₁ 0 * (r : ℝ) ^ (-3 : ℝ)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hrp : (r : ℝ) ^ (-3 : ℝ) = ((r : ℝ) ^ 3)⁻¹ := by
          rw [Real.rpow_neg hr0.le]
          norm_cast
        rw [hrp]
        have h6 : (r : ℝ) ^ 6 = (r : ℝ) ^ 3 * (r : ℝ) ^ 3 := by ring
        rw [h6]
        have hr3 : 0 < (r : ℝ) ^ 3 := by positivity
        have hC0 : 0 ≤ max C₁ 0 := le_max_right _ _
        calc ((siteBox ⌈Csupp * r⌉₊).card : ℝ) * (max C₁ 0 / ((r : ℝ) ^ 3 * (r : ℝ) ^ 3))
            ≤ (2 * Csupp + 3) ^ 3 * (r : ℝ) ^ 3 * (max C₁ 0 / ((r : ℝ) ^ 3 * (r : ℝ) ^ 3)) :=
              mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = (2 * Csupp + 3) ^ 3 * max C₁ 0 * ((r : ℝ) ^ 3)⁻¹ := by field_simp

end QD.Blocks
