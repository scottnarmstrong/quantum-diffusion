module

public import QD.Statements.M6.M6Rows
public import QD.Statements.M1.M1Oscillation
public import QD.Statements.M6.M6Profiles
public import QD.Statements.M6.M6Repeated
public import QD.Statements.M1.Continuation
public import QD.Statements.M1.Stability
public import QD.Statements.M6.M6RefboundClaim
public import QD.Statements.M6.M6ToStopClaim
public import QD.Statements.M1.ResidualClaim
public import QD.Proofs.M6Rows.World
public import QD.Proofs.M6Rows.Inputs

/-!
# Lemma 10.11: rows of `X⁺ - K⁺`

On the event of Lemma 10.6 and off the null set where a Brownian coordinate is discontinuous or does not start at zero,
every live time satisfies the bound (`omega_rows`). The constants: `C_pr⁰` is the largest of those of `M6RefboundClaim`,
`QD.M6TostopClaim` and Lemma 10.6; `C_q, c` are those of Lemma 10.6; then `ϱ` (`choose_rho`) and `M₀` (`eventually_small`,
with `M^{-0.49} ≤ R₀` of Proposition 5.9, and the `M₀` of `QD.M6TostopClaim` and Lemma 10.6). `ResidualClaim` is not used.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Matrix ComplexConjugate NNReal ENNReal

namespace QD.M6Rows

/-- A set inside the union of an event and a null set. -/
lemma measure_le_of_subset {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B R N : Set Ω} (hN : P N = 0)
    (hsub : B ⊆ R ∪ N) {c : ℝ≥0∞} (hR : P R ≤ c) : P B ≤ c :=
  (measure_mono hsub).trans ((measure_union_le R N).trans (by rw [hN, add_zero]; exact hR))

/-- Almost surely the Brownian coordinates are continuous and start at zero. -/
lemma ae_good {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W) :
    P {ω | ¬ ∀ ι : CubeDirection Λ M, Continuous (fun t => W ι.toLattice t ω) ∧ W ι.toLattice 0 ω = 0} = 0 :=
  ae_iff.1 (ae_all_iff.2 fun ι => (hW.2.1 ι.toLattice).cont.and
    (hW.2.1 ι.toLattice).toIsPreBrownianReal.eval_zero_ae_eq_zero)

lemma abs_lt_two {a b' : ℝ} (ha : -2 < a) (hab : a ≤ b') (hb' : b' < 2) : max |a| |b'| < 2 :=
  max_lt (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ⟨by linarith, by linarith⟩)

lemma small_mul {x δ D ε : ℝ} (hD : 0 ≤ D) (hε : 0 < ε) (hx : x ≤ δ) (hδ : δ ≤ ε / 4 / (D + 1)) :
    x * D ≤ ε / 4 := by
  have h1 := mul_le_mul_of_nonneg_right (hx.trans hδ) hD
  have h2 : ε / 4 / (D + 1) * D ≤ ε / 4 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  linarith

theorem proof : QD.M1Oscillation.Stmt → QD.M6Profiles.Stmt → QD.M6Repeated.Stmt → QD.Continuation.Stmt →
    QD.Stability.Stmt → QD.M6RefboundClaim.Stmt → QD.M6ToStopClaim.Stmt → QD.ResidualClaim.Stmt →
    QD.M6Rows.Stmt := by
  intro hOsc hProf hRep hCont hStab hRef hTS _ a b' ha hab hb' cstar hcs hcs' A hA
  obtain ⟨CK, cK, hCK, hcK, CprR, hCprR1, hRef'⟩ := hRef a b' ha hab hb' cstar hcs hcs' A hA
  obtain ⟨CprT, hCprT1, hTS1⟩ := hTS.1 a b' ha hab hb' cstar hcs hcs' A hA
  obtain ⟨CprQ, hCprQ, hRep'⟩ := hRep a b' ha hab hb' cstar hcs hcs' A hA
  obtain ⟨ϑ, hϑ0, hϑ1, hOsc'⟩ := hOsc cstar hcs hcs' 1 le_rfl
  obtain ⟨Cosc, hCosc, hOsc''⟩ := hOsc' a b' ha hab hb' A hA
  obtain ⟨R₀, Cc, hR₀, hCc, hCont'⟩ := hCont.1 cstar hcs hcs' a b' ha hab hb'
  refine ⟨max (max CprR CprT) CprQ, hCprQ.trans (le_max_right _ _),
    fun Cpr hCpr CH Cpos Cmom Cop hCH hCpos hCmom hCop q hq b hb => ?_⟩
  have hCpr1 : 1 ≤ Cpr := hCprQ.trans ((le_max_right _ _).trans hCpr)
  have hCprR : CprR ≤ Cpr := (le_max_left _ _).trans ((le_max_left _ _).trans hCpr)
  have hCprT : CprT ≤ Cpr := (le_max_right _ _).trans ((le_max_left _ _).trans hCpr)
  obtain ⟨Cf, hCf, hPq⟩ := hProf Cpr hCpr1
  obtain ⟨CqP, hCqP, hPq', hPg⟩ := hPq q (by linarith)
  have hq1 : 0 < q - 1 := by linarith
  have hCpr' : 1 ≤ Cpr * q / (q - 1) := by
    rw [le_div_iff₀ hq1]
    nlinarith
  obtain ⟨Cf', hCf', hPm⟩ := hProf (Cpr * q / (q - 1)) hCpr'
  obtain ⟨CqP', hCqP', hPm', hPg'⟩ := hPm (q - 1) (by linarith)
  obtain ⟨Cqr, cr, hCqr, hcr, M₀r, hRep''⟩ :=
    hRep' Cpr ((le_max_right _ _).trans hCpr) CH Cpos Cmom Cop hCH hCpos hCmom hCop q hq b hb
  obtain ⟨CT, cT, hCT, hcT, hTS1'⟩ := hTS1 Cpr hCprT
  obtain ⟨CqT, hCqT, M₀T, hTS1''⟩ := hTS1' CH Cpos Cmom Cop hCH hCpos hCmom hCop q hq b hb
  obtain ⟨M₀2, hTS2⟩ := hTS.2 a b' ha hab hb' cstar hcs hcs' A hA Cpr hCpr1 CH Cpos Cmom Cop hCH hCpos hCmom hCop q hq b hb
  refine ⟨Cqr, cr, hCqr, hcr, fun ε hε => ?_⟩
  have hA₁ := abs_lt_two ha hab hb'
  have hA₀ : 0 ≤ max |a| |b'| := le_max_of_le_left (abs_nonneg a)
  set k : Consts := ⟨Cpos, CK, Cf, Cc, Cosc, (Cpr * q) ^ ϑ * Cf', √((4 - max |a| |b'| ^ 2) / 64), ϑ⟩ with hk
  have hc₀ : 0 < k.c₀ := Real.sqrt_pos.2 (by nlinarith)
  have k1 : 0 ≤ k.Cpos := by change 0 ≤ Cpos; linarith
  have k2 : 0 ≤ k.CK := hCK.le
  have k3 : 0 ≤ k.Cf := hCf.le
  have k4 : 0 ≤ k.Cc := hCc.le
  obtain ⟨ϱ, hϱ1, hϱε⟩ := choose_rho (T₂ := (k.Cpos + k.CK) * √k.Cf) (T₅ := 2 * k.Cosc * (k.Cpos + k.CK) * k.Cm)
    (ϑ := k.ϑ) hϑ0 hε
  set D := 51 * Cqr * (√k.Cf * Real.exp ((k.Cpos * k.Cf + 1 + k.Cc) * ϱ ^ 2)) +
    (ϱ ^ 2 * (k.Cpos * √k.Cf * k.Cc) + (1 + k.Cpos * k.Cf) / k.c₀ * (k.CK * √k.Cf)) with hD
  have hD0 : 0 ≤ D := by positivity
  have hδ : 0 < min (min R₀ 1) (ε / 4 / (D + 1)) := lt_min (lt_min hR₀ one_pos) (by positivity)
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.1 (eventually_small hδ)
  refine ⟨max (max M₁ M₀r) (max M₀T M₀2), fun M hM n hn Λ hΛ cd hcd hdeg E hE1 hE2 η hη Ω mΩ P ℱ W hW gp => ?_⟩
  obtain ⟨hM1, hMδ⟩ := hM₁ M ((le_max_left _ _).trans ((le_max_left _ _).trans hM))
  have hMr : M₀r ≤ M := (le_max_right _ _).trans ((le_max_left _ _).trans hM)
  have hMT : M₀T ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans hM)
  have hM2 : M₀2 ≤ M := (le_max_right _ _).trans ((le_max_right _ _).trans hM)
  have hMpos : 0 < M := by exact_mod_cast (show (0 : ℝ) < M by linarith)
  have hb' := bnd_small k hCqr.le hM1 hϱε (small_mul hD0 hε hMδ (min_le_right _ _))
  have hη0 : 0 ≤ η := by
    rcases hη with h | h
    · exact h.ge
    · exact (Real.rpow_nonneg (Nat.cast_nonneg n) _).trans h.1
  have hη1 : η ≤ 1 := by
    rcases hη with h | h
    · rw [h]; exact zero_le_one
    · exact h.2
  have hEA : |E| ≤ max |a| |b'| := abs_le.2 ⟨by linarith [neg_abs_le a, le_max_left |a| |b'|],
    by linarith [le_abs_self b', le_max_right |a| |b'|]⟩
  have hTS2' := hTS2 M hM2 n hn Λ hΛ cd hcd hdeg E hE1 hE2 η hη
  intro S z m H G h Live
  refine measure_le_of_subset (ae_good (Λ := Λ) hW) ?_
    (hRep'' M hMr n hn Λ hΛ cd hcd hdeg E hE1 hE2 η hη Ω mΩ P ℱ W hW gp)
  intro ω hω
  rw [Set.mem_union]
  by_contra hcon
  rw [not_or, Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_not, not_not] at hcon
  obtain ⟨h1, h2⟩ := hcon
  apply hω
  intro s hl x y
  obtain ⟨lo, hi, hlohi, hΛbox, hside1, hside2⟩ := cube_data hΛ x
  have hbox : IsBox Λ := ⟨lo, hi, hlohi, hΛbox⟩
  exact omega_rows (k := k) (Bh := min ((M : ℝ) ^ b) (A * n)) hStab hcs hcs' hbox hcd hdeg hMpos hA₁ hEA hη0 hη1 rfl
    rfl hc₀ hCpr1 (by linarith) hCf'.le rfl k1 k2 k3 k4 hCosc.le hϑ0.le (by change ϑ ≤ 1; linarith)
    (fun t ht0 ht1 hτ hh => ⟨(hRef' n Λ hΛ cd hcd hdeg E hE1 hE2 η hη0 hη1 t ht0 ht1 hτ (hh.trans (min_le_right _ _))).1,
      fun x y => ⟨((hRef' n Λ hΛ cd hcd hdeg E hE1 hE2 η hη0 hη1 t ht0 ht1 hτ (hh.trans (min_le_right _ _))).2.1 x y).1,
        ((hRef' n Λ hΛ cd hcd hdeg E hE1 hE2 η hη0 hη1 t ht0 ht1 hτ (hh.trans (min_le_right _ _))).2.1 x y).2.1,
        (hRef' n Λ hΛ cd hcd hdeg E hE1 hE2 η hη0 hη1 t ht0 ht1 hτ (hh.trans (min_le_right _ _))).2.2 Cpr hCprR q
          (by linarith) x y⟩⟩)
    (fun t ht0 ht1 hτ hh x y => by
      have h := hOsc'' Λ lo hi n hlohi hΛbox hside1 hside2 cd hcd hdeg E η ⟨hE1, hE2⟩ hη0 hη1 t ht0 ht1 hτ
        (hh.trans (min_le_right _ _)) x y
      rwa [QD.Lib.ConjStart.lower_value_eq] at h)
    (fun h' hh x => ⟨((hPq' Λ h' hh).1 x).1, ((hPq' Λ h' hh).1 x).2.1⟩)
    (fun h' hh x => ((hPm' Λ h' hh).1 x).1)
    (contA_of (QD.Lib.ConjStart.lower_value_eq E η)
      ((hCont' Λ hbox cd hcd hdeg (M6.singletonGrid Λ)).1 E E η ⟨hE1, hE2⟩ ⟨hE1, hE2⟩ hη0 hη1).1)
    (hMδ.trans ((min_le_left _ _).trans (min_le_left _ _)))
    (hMδ.trans ((min_le_left _ _).trans (min_le_right _ _)))
    (fun t ht0 ht1 htη hh H' hH hR g hbr hsb =>
      (hTS1'' M hMT n hn Λ hΛ cd hcd hdeg E hE1 hE2 η hη t ht0 ht1 htη hh H' hH hR g hbr hsb).2.2.2.2.1)
    ⟨hTS2'.1.1, hTS2'.1.2.1⟩ hTS2'.2 (fun ι => (h2 ι).1) (fun ι => (h2 ι).2)
    (fun s' hl' sa hsa x y => ((h1 s' hl').2 sa hsa true x y).2) hCqr.le hϱ1 hb' s hl x y

end QD.M6Rows
