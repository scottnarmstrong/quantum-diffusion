module

public import QD.Statements.M13.RowsEventConfClaim
public import QD.Statements.M7.Columns
public import QD.Statements.M7.Longprofile
public import QD.Statements.M9.Induction
public import QD.Statements.M9.M9UsesClaim
public import QD.Statements.Exist.ExistLevel
import QD.Lib.RowsEventCore
import QD.Lib.AdmissibleB

/-!
# Proof of `RowsEventConfClaim` (§18.1)

"We increase `D₀` in Theorem 3.3 for the sizes of the lists and the desired confidence". The union bound
of `RowsEventClaim` for a given `D₀` (`QD.Lib.RowsEventCore.union_bound`: Theorem 3.3, `M9UsesClaim`, Proposition 11.6,
Proposition 11.7) bounds the failure by `|𝓛| (n^{-D₀} + (|T_a| + 3) exp(-J^{0.00003}))`. For the size exponent `k` and the
confidence `D` take `D₀ = max D₀min (k + D)`; then `|𝓛|, |T_a| ≤ r^k`, `n ≥ r` and `exp(J^{0.00003}) ≥ 4 r^{2k + ⌈D⌉}` (as
`r < J^{200B}`, for `M` large) give `2 r^{-D}`. The level `j` is given in the statement, so `ExistLevel` is not used.
-/

public section

open MeasureTheory Filter
open scoped NNReal ENNReal

namespace QD.RowsEventConfClaim

/-- The conditions on the length `J` for the confidence: `J ≥ 4` and `(200 B m + 1) log J ≤ J^{0.00003}`. -/
private lemma eventually_conf_length (B : ℝ) (m : ℕ) :
    ∀ᶠ J : ℝ in atTop, 4 ≤ J ∧ (200 * B * m + 1) * Real.log J ≤ J ^ (0.00003 : ℝ) :=
  (eventually_ge_atTop 4).and (QD.Lib.LengthLarge.eventually_const_mul_log_le_rpow _ (by norm_num))

/-- "These probabilities and the initial exceptions sum to at most `Cr^{-D}`", once `D₀ ≥ k + D`. -/
private lemma conf_sum_le {r n x D D₀ N t : ℝ} {k : ℕ} (hr : 1 ≤ r) (hN : N ≤ r ^ k) (ht : t ≤ r ^ k)
    (ht0 : 0 ≤ t) (hrn : r ≤ n) (hD : 0 < D) (hD₀ : (k : ℝ) + D ≤ D₀)
    (hx : 4 * r ^ (2 * k + ⌈D⌉₊) ≤ Real.exp x) :
    N * (n ^ (-D₀) + (t + 3) * Real.exp (-x)) ≤ 2 * r ^ (-D) := by
  have hr0 : 0 < r := one_pos.trans_le hr
  have hrk : 1 ≤ r ^ k := one_le_pow₀ hr
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hrD : r ^ D * r ^ (-D) = 1 := by
    rw [← Real.rpow_add hr0, add_neg_cancel, Real.rpow_zero]
  have hA : r ^ k * n ^ (-D₀) ≤ r ^ (-D) := by
    have h1 : n ^ (-D₀) ≤ r ^ (-((k : ℝ) + D)) :=
      (Real.rpow_le_rpow_of_nonpos hr0 hrn (by linarith)).trans
        (Real.rpow_le_rpow_of_exponent_le hr (by linarith))
    calc r ^ k * n ^ (-D₀) ≤ r ^ k * r ^ (-((k : ℝ) + D)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = r ^ (-D) := by
        rw [← Real.rpow_natCast r k, ← Real.rpow_add hr0]
        congr 1
        ring
  have hB : r ^ k * ((t + 3) * Real.exp (-x)) ≤ r ^ (-D) := by
    have hpow : 4 * r ^ (2 * k) * r ^ D ≤ Real.exp x := by
      refine le_trans ?_ hx
      rw [pow_add, ← mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc r ^ D ≤ r ^ (⌈D⌉₊ : ℝ) := Real.rpow_le_rpow_of_exponent_le hr (Nat.le_ceil D)
        _ = r ^ ⌈D⌉₊ := Real.rpow_natCast r _
    have ht3 : t + 3 ≤ 4 * r ^ k := by linarith
    have he : r ^ k * (4 * r ^ k * Real.exp (-x)) = 4 * r ^ (2 * k) * r ^ D * Real.exp (-x) * r ^ (-D) := by
      rw [two_mul, pow_add]
      linear_combination (-(4 * r ^ k * r ^ k * Real.exp (-x))) * hrD
    calc r ^ k * ((t + 3) * Real.exp (-x)) ≤ r ^ k * (4 * r ^ k * Real.exp (-x)) := by gcongr
      _ = 4 * r ^ (2 * k) * r ^ D * Real.exp (-x) * r ^ (-D) := he
      _ ≤ Real.exp x * Real.exp (-x) * r ^ (-D) := by gcongr
      _ = r ^ (-D) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have hN0 : 0 ≤ n ^ (-D₀) + (t + 3) * Real.exp (-x) :=
    add_nonneg (Real.rpow_nonneg (by linarith) _) (mul_nonneg (by linarith) (Real.exp_pos _).le)
  calc N * (n ^ (-D₀) + (t + 3) * Real.exp (-x)) ≤ r ^ k * (n ^ (-D₀) + (t + 3) * Real.exp (-x)) :=
        mul_le_mul_of_nonneg_right hN hN0
    _ = r ^ k * n ^ (-D₀) + r ^ k * ((t + 3) * Real.exp (-x)) := mul_add _ _ _
    _ ≤ r ^ (-D) + r ^ (-D) := add_le_add hA hB
    _ = 2 * r ^ (-D) := (two_mul _).symm

/-- **`RowsEventConfClaim`** (§18.1): the event of §18 fails with probability at most `C r^{-D}`, for every
confidence `D > 0`. -/
theorem proof : QD.Columns.Stmt → QD.Longprofile.Stmt → QD.Induction.Stmt → QD.M9UsesClaim.Stmt → QD.ExistLevel.Stmt →
    QD.RowsEventConfClaim.Stmt := by
  intro hCol hLP hInd hUses _ a₀ b₀ ha hab hb cstar hc0 hc1
  obtain ⟨Cpr₀, Cbulk₀, h1⟩ :=
    QD.Lib.RowsEventCore.union_bound hCol hLP hInd hUses a₀ b₀ ha hab hb cstar hc0 hc1
  refine ⟨Cpr₀, Cbulk₀, fun Cpr Cbulk hCpr hCbulk => ?_⟩
  obtain ⟨ν₀max, γ₂max, hν, hγ, Cemp₀, qStar₀, m₀, h2⟩ := h1 Cpr Cbulk hCpr hCbulk
  refine ⟨ν₀max, γ₂max, hν, hγ, Cemp₀, qStar₀, m₀,
    fun p hp hqi hmi hq₀i hqmi hpν hpγ Cemp hCemp hqs hqm hm qN q₀N hqN hq₀N => ?_⟩
  obtain ⟨CG₀, h3⟩ := h2 p hp hqi hmi hq₀i hqmi hpν hpγ Cemp hCemp hqs hqm hm qN q₀N hqN hq₀N
  refine ⟨CG₀, fun CG hCG => ?_⟩
  obtain ⟨Cd, further, q₁, Cprop, Cdist, δ, M₁, Cm, Csh, μ₀, hμ₀, D₀min, h4⟩ := h3 CG hCG
  refine ⟨Cd, further, q₁, Cprop, Cdist, δ, M₁, Cm, Csh, μ₀, hμ₀, fun k D hD => ?_⟩
  -- "We increase `D₀` … for the sizes of the lists and the desired confidence"
  obtain ⟨Ca, Ce, h5⟩ := h4 (max D₀min (k + D)) (le_max_left _ _)
  refine ⟨Ca, Ce, fun μ hμ hμμ => ?_⟩
  obtain ⟨M₀U, h6⟩ := h5 μ hμ hμμ
  have hB1 : 1 ≤ p.B := (QD.Lib.AdmissibleB.one_lt_B hp).le
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 ((eventually_ge_atTop M₀U).and
    (QD.Lib.LengthLarge.eventually_forall_lengthJ hB1 (eventually_conf_length p.B (2 * k + ⌈D⌉₊))))
  refine ⟨M₀, 2, fun M hM c hc hdeg j r hlev ν₁ hν₁ => ?_⟩
  intro J n Λ _ hΛ 𝒢 E 𝓛 Ta h𝓛len hTalen hTa h𝓛 Ω mΩ P ℱ W hW κ
  obtain ⟨hMU, hMJ⟩ := hM₀ M hM
  obtain ⟨hJ4, hJlog⟩ := hMJ j
  have hr1 : 1 ≤ r := (Real.one_le_rpow (by linarith) (by norm_num)).trans hlev.1
  have hrn : r ≤ (n : ℝ) := (le_self_pow₀ hr1 (by norm_num)).trans (Nat.le_ceil _)
  refine (h6 M hMU c hc hdeg j r hlev ν₁ hν₁ Λ hΛ 𝒢 E 𝓛 Ta hTa h𝓛 Ω mΩ P ℱ W hW).trans ?_
  exact ENNReal.ofReal_le_ofReal (conf_sum_le hr1 h𝓛len hTalen (Nat.cast_nonneg _) hrn hD (le_max_right _ _)
    (QD.Lib.RowsEventCore.four_pow_le_exp hJ4 hr1 hlev.2 hJlog))

end QD.RowsEventConfClaim
