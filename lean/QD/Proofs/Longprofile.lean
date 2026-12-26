module

public import QD.Statements.M7.FContinuation
public import QD.Statements.M7.Propagation
public import QD.Statements.M7.Longprofile
public import QD.Proofs.Longprofile.Det

/-!
# Proposition 11.6 (Blocks and profiles at long lengths)

## Plan

The event of Proposition 11.6 is the event of Proposition 11.1 with further clauses, so it is enough to derive the
further
clauses from it on each path on which the initial estimate holds (no further probability is spent).

* The block changes (proof of Proposition 11.6, Proposition 11.5 (a) summed) are already clauses of
  `QD.Propagation.Stmt`, so
  `QD.FContinuation.Stmt` is not used.
* The initial trace field `g_{s_J}` is taken to be the solution given by the initial estimate, which is a branch of
  Proposition 5.1; no uniqueness is needed, since the clauses of Proposition 11.1 hold for every choice of branch
  solutions.
* (11.17) (`QD.Longprofile.profile_bound`), for `h = h(s) ≥ J^40` and `r = |x-y|_∞`, with `h(s_J) ≤ J`, so that
  `J^8 (h(s_J)/h)^{1/4} ≤ 1` and the displacement length of the further family `(q, C_fam)` is `C_fam h`:
  - `r ≥ h`: the block test with `k = q eᵢ` at a largest coordinate `i`, and `2q ≥ q₁ + 2`;
  - `J^40 ≤ r < h`: the same test at the earlier time of length `r`, then the block change from that time;
  - `r < J^40`: the initial crude bound `R = J^{ν₀}`, the block change `J^{-1/4}`, and `p_h ≥ c J^{-20}`.

The constants are those of Proposition 11.1, with `J₀` enlarged by `2 C_fam^q 2^{q₁+1}`.
-/

public section

open MeasureTheory
open scoped Matrix ComplexConjugate NNReal ENNReal

theorem QD.Longprofile.proof : QD.FContinuation.Stmt → QD.Propagation.Stmt → QD.Longprofile.Stmt := by
  intro _ hP cstar hc0 hc1 a b ha hab hb Cpr hCpr Cgrid hCgrid Cemp hCemp
  obtain ⟨Cdist, hCdist, qs0, h1⟩ := hP cstar hc0 hc1 a b ha hab hb Cpr hCpr Cgrid hCgrid Cemp hCemp
  refine ⟨Cdist, hCdist, qs0, fun qStar hq hq8 => ?_⟩
  obtain ⟨Cd0, h2⟩ := h1 qStar hq hq8
  refine ⟨Cd0, fun Cd hCd hCd100 q₀ hq₀ => ?_⟩
  obtain ⟨μ₀, hμ0, hμ1, Cfam0, h3⟩ := h2 Cd hCd hCd100 q₀ hq₀
  refine ⟨μ₀, hμ0, hμ1, Cfam0, fun further hfur ν₀ hν0 hν1 => ?_⟩
  obtain ⟨C, hC, δ, M₁, hδ, M₀, J₀, h4⟩ := h3 further hfur ν₀ hν0 hν1
  refine ⟨C, hC, δ, M₁, hδ, fun q₁ hq₁ q Cfam hmem hqq => ?_⟩
  refine ⟨M₀, max J₀ (2 * Cfam ^ q * 2 ^ (q₁ + 1)), fun M hM J hJ n hn Λ _ hΛ c hcl hcd 𝒢 h𝒢 η U hU hUre μ hμ hμμ
    Ω mΩ P ℱ W hW sJ sF hsJ hsF H' hH' hr sa hsa hsa' => ?_⟩
  intro S 𝒬 R msc mscLow hgt Gof Br Init Good₁ Good₂ Good A hA
  have hmain := h4 M hM J ((le_max_left _ _).trans hJ) n hn Λ hΛ c hcl hcd 𝒢 h𝒢 η U hU hUre μ hμ hμμ Ω mΩ P ℱ W hW
    sJ sF hsJ hsF H' hH' hr sa hsa hsa' A hA
  refine le_trans (measure_mono ?_) hmain
  rintro ω ⟨hωA, hInit, hnot⟩
  refine ⟨hωA, hInit, fun hG => hnot ⟨hG, ?_⟩⟩
  -- from here on the path is fixed
  obtain ⟨hex, -, hblock, hall⟩ := hG
  refine ⟨hex, fun s₁ s₂ hs₁ hs₁₂ hs₂ g₁ g₂ hg₁ hg₂ z hz x y => ?_⟩
  obtain ⟨hb1, hb2⟩ := hblock s₁ s₂ hs₁ hs₁₂ hs₂ g₁ g₂ hg₁ hg₂ z hz x y
  refine ⟨hb1, hb2, fun hh => ?_⟩
  obtain ⟨hJ2, -, -, hJn, -⟩ := hn
  have hJ1 : (1 : ℝ) ≤ J := one_le_two.trans hJ2
  have hJ0 : 0 < J := one_pos.trans_le hJ1
  have hη : 0 ≤ η := by
    rcases hU with ⟨h, -⟩ | ⟨h, -⟩
    exacts [h.ge, h.le]
  have hpos : ∀ s : ℝ≥0, s ≤ sF → 0 < 1 - (s : ℝ) + η := by
    intro s hs
    have hs' : (s : ℝ) ≤ M7.finalTime n η := hsF ▸ NNReal.coe_le_coe.2 hs
    unfold M7.finalTime at hs'
    split_ifs at hs' with h0
    · have hn0 : (0 : ℝ) < n := (Real.rpow_pos_of_pos hJ0 _).trans_le hJn
      have := Real.rpow_pos_of_pos hn0 (-2 : ℝ)
      linarith
    · have := lt_of_le_of_ne hη (Ne.symm h0)
      linarith
  have hR : R ≤ J := by
    refine (Real.rpow_le_rpow_of_exponent_le hJ1 (hν1.trans ?_)).trans_eq (Real.rpow_one J)
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
  have hR0 : 0 ≤ R := Real.rpow_nonneg hJ0.le _
  -- the initial estimate gives branches at `s_J` with the crude bound
  have hinit : ∃ g₀ : ℂ → Λ → ℂ, (∀ z ∈ U, M4.IsStabilityBranch (H' sJ ω) S sJ z (g₀ z)) ∧
      ∀ z ∈ U, ∀ x y : Λ, matOpNorm (block (shiftedResolvent (H' sJ ω) S sJ z (g₀ z)) x y) ≤
        R * profile Cpr q₀ J x.1 y.1 := by
    simp only [Init] at hInit
    split_ifs at hInit with h0
    · obtain ⟨E, rfl, -, -, g, hg, hcr, -⟩ := hInit
      refine ⟨fun _ => g, fun z hz => ?_, fun z hz x y => ?_⟩
      · obtain rfl := List.mem_singleton.1 hz
        refine Or.inr ⟨Complex.ofReal_im E, ?_⟩
        rw [Complex.ofReal_re, hsJ]
        exact hg
      · obtain rfl := List.mem_singleton.1 hz
        rw [hsJ]
        exact hcr.2.2 x y
    · obtain ⟨-, -, gU, hg, hcr, -⟩ := hInit
      exact ⟨gU, fun z hz => Or.inl (hsJ ▸ hg z hz), fun z hz x y => hsJ ▸ (hcr z hz).2.2 x y⟩
  obtain ⟨g₀, h₀, hcrude⟩ := hinit
  have htest : ∀ s : ℝ≥0, sJ ≤ s → s ≤ sF → ∀ gs : ℂ → Λ → ℂ, (∀ z ∈ U, M4.IsStabilityBranch (H' s ω) S s z (gs z)) →
      ∀ z ∈ U, M4.ContinuationTests 1 S (g₀ z) (shiftedResolvent (H' sJ ω) S sJ z (g₀ z))
        (shiftedResolvent (H' s ω) S s z (gs z)) n J η s sJ sF qStar Cd further := by
    intro s hs hs' gs hgs
    choose! ga hga using hex sa hsa hsa'
    exact (hall s hs hs' g₀ gs ga h₀ hgs hga).2.2.2.2.2.1
  have h40 : J ^ (40 : ℕ) ≤ heightLength (1 - s₂) η := by
    exact_mod_cast hh
  have h25 : J ^ (25 : ℝ) = J ^ (25 : ℕ) := by exact_mod_cast Real.rpow_natCast J 25
  rw [h25]
  exact QD.Longprofile.profile_bound (H := fun s => H' s ω) g₀ hCpr hq₁ hqq hmem
    (le_trans (by norm_num) (hCd100.trans (hfur _ hmem).2.1)) hJ2 ((le_max_right _ _).trans hJ) hη hsJ hpos hR hex h₀
    hcrude hR0 hblock htest (hs₁.trans hs₁₂) hs₂ g₂ hg₂ hz x y h40
