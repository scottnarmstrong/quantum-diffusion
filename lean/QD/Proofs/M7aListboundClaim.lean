module

public import QD.Statements.M7.M7aListboundClaim
public import QD.Statements.M7.Propagation

/-!
# Proof of claim `M7aListboundClaim`: prescribed lists in the continuation estimate

§11.1, proved proof of Proposition 11.1. Each member of the list is an instance of Proposition 11.1 at its own start; an
event of the information at an earlier time belongs to the information at every start. The union bound then has at most
`(n + M) ^ deg` terms, and `log (n + M) ≤ J ^ ν₀` at every member lets `exp (-J ^ 0.00003)` absorb their number.
-/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace QD.M7aListboundClaim

/-- A union bound over a finite list, relative to an event `A`, when the number of members times each bound is at most `b`. -/
private lemma measure_inter_exists_le {Ω ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} (P : Measure Ω) (A : Set Ω)
    (E : ι → Ω → Prop) (e : ι → ℝ) (b : ℝ) (h : ∀ i, P (A ∩ {ω | E i ω}) ≤ ENNReal.ofReal (e i) * P A)
    (he : ∀ i, (Fintype.card ι : ℝ) * e i ≤ b) :
    P (A ∩ {ω | ∃ i, E i ω}) ≤ ENNReal.ofReal b * P A := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  have hcard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hset : A ∩ {ω | ∃ i, E i ω} = ⋃ i, A ∩ {ω | E i ω} := by
    ext ω
    simp
  have hterm : ∀ i, P (A ∩ {ω | E i ω}) ≤ ENNReal.ofReal (b / Fintype.card ι) * P A := fun i =>
    (h i).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ((le_div_iff₀' hcard).2 (he i))) _)
  rw [hset]
  refine (measure_iUnion_fintype_le P _).trans ((Finset.sum_le_sum fun i _ => hterm i).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul hcard.le, mul_div_cancel₀ b hcard.ne']

/-- `K ≤ N ^ deg` members with `log N ≤ J ^ ν` are absorbed by the decay `exp (-J ^ 0.00003)` at a large scale `L ≤ J`. -/
private lemma count_mul_exp_le {K N deg ν J L : ℝ} (hdeg : 0 ≤ deg) (hN : 0 < N) (hK : K ≤ N ^ deg)
    (hlog : Real.log N ≤ J ^ ν) (hν : ν ≤ 0.00001) (hL1 : 1 ≤ L) (hLdeg : deg + 1 ≤ L ^ (0.00001 : ℝ))
    (hLJ : L ≤ J) : K * Real.exp (-(J ^ (0.00003 : ℝ))) ≤ Real.exp (-(L ^ (0.00002 : ℝ))) := by
  have hJ1 : 1 ≤ J := hL1.trans hLJ
  have hJ0 : 0 ≤ J := zero_le_one.trans hJ1
  have hpow : ∀ m : ℕ, (J ^ (0.00001 : ℝ)) ^ m = J ^ ((0.00001 : ℝ) * m) := fun m => by
    rw [Real.rpow_mul hJ0, Real.rpow_natCast]
  have h2 : J ^ (0.00002 : ℝ) = (J ^ (0.00001 : ℝ)) ^ 2 := by
    rw [hpow]
    exact congrArg _ (by norm_num)
  have h3 : J ^ (0.00003 : ℝ) = (J ^ (0.00001 : ℝ)) ^ 3 := by
    rw [hpow]
    exact congrArg _ (by norm_num)
  have hdx : deg + 1 ≤ J ^ (0.00001 : ℝ) :=
    hLdeg.trans (Real.rpow_le_rpow (zero_le_one.trans hL1) hLJ (by norm_num))
  have hνx : J ^ ν ≤ J ^ (0.00001 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 hν
  have hL2 : L ^ (0.00002 : ℝ) ≤ (J ^ (0.00001 : ℝ)) ^ 2 :=
    h2 ▸ Real.rpow_le_rpow (zero_le_one.trans hL1) hLJ (by norm_num)
  rw [h3]
  generalize J ^ (0.00001 : ℝ) = x at hdx hνx hL2 ⊢
  have hx1 : 1 ≤ x := by linarith
  have hKexp : K ≤ Real.exp (x * deg) := by
    refine hK.trans ?_
    rw [Real.rpow_def_of_pos hN]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (hlog.trans hνx) hdeg)
  have hcube : x * deg + x ^ 2 ≤ x ^ 3 :=
    calc x * deg + x ^ 2 ≤ x ^ 2 * deg + x ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_right (le_self_pow₀ hx1 two_ne_zero) hdeg) le_rfl
      _ = x ^ 2 * (deg + 1) := by ring
      _ ≤ x ^ 2 * x := mul_le_mul_of_nonneg_left hdx (sq_nonneg x)
      _ = x ^ 3 := by ring
  refine (mul_le_mul_of_nonneg_right hKexp (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith)

/-- **Claim `M7aListboundClaim`** (§11.1, proved proof of Proposition 11.1), from Proposition 11.1. -/
theorem proof : QD.Propagation.Stmt → QD.M7aListboundClaim.Stmt := by
  intro hP cstar hc0 hc1 a b ha hab hb Cpr hCpr Cgrid hCgrid Cemp hCemp
  obtain ⟨Cdist, hCdist, qStar₀, h⟩ := hP cstar hc0 hc1 a b ha hab hb Cpr hCpr Cgrid hCgrid Cemp hCemp
  refine ⟨Cdist, hCdist, qStar₀, fun qStar hq hq' => ?_⟩
  obtain ⟨Cd₀, h⟩ := h qStar hq hq'
  refine ⟨Cd₀, fun Cd hCd hCd' q₀ hq₀ => ?_⟩
  obtain ⟨μ₀, hμ0, hμ1, Cfam₀, h⟩ := h Cd hCd hCd' q₀ hq₀
  refine ⟨μ₀, hμ0, hμ1, Cfam₀, fun further hf ν₀ hν0 hν1 => ?_⟩
  obtain ⟨C, hC, δ, M₁, hδ, M₀, J₀, h⟩ := h further hf ν₀ hν0 hν1
  refine ⟨C, hC, δ, M₁, hδ, fun deg hdeg => ⟨M₀, max J₀ (max 1 ((deg + 1) ^ (100000 : ℝ))), ?_⟩⟩
  intro M hM L hL n Λ _ hΛ c hcl hcu Ω mΩ P ℱ W hW K hK Jk 𝒢k ηk μk Uk sJk sFk sak H'k hmem S msc mscLow Gof
    Init Good s₀ hs₀ A hA
  have hν : ν₀ ≤ 0.00001 := by
    have h10 : (10 : ℝ) ^ (-16 : ℝ) ≤ (10 : ℝ) ^ ((-5 : ℤ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    rw [Real.rpow_intCast] at h10
    exact (hν1.trans h10).trans (by norm_num)
  have hJ₀L : J₀ ≤ L := (le_max_left _ _).trans hL
  have hL1 : 1 ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hLdeg : deg + 1 ≤ L ^ (0.00001 : ℝ) := by
    have hd : (0 : ℝ) ≤ deg + 1 := add_nonneg hdeg zero_le_one
    have hroot : ((deg + 1) ^ (100000 : ℝ)) ^ (0.00001 : ℝ) = deg + 1 := by
      have hinv : (0.00001 : ℝ) = (100000 : ℝ)⁻¹ := by norm_num
      rw [hinv]
      exact Real.rpow_rpow_inv hd (by norm_num)
    exact hroot ▸ Real.rpow_le_rpow (Real.rpow_nonneg hd _) ((le_max_right _ _).trans ((le_max_right _ _).trans hL))
      (by norm_num)
  refine measure_inter_exists_le P A _ (fun k => Real.exp (-(Jk k ^ (0.00003 : ℝ)))) _ (fun k => ?_) (fun k => ?_)
  · obtain ⟨hLJ, hset, hgrid, hpar, hre, hμ, hμle, hsJ, hsF, hpath, hrange, hsa, hsa'⟩ := hmem k
    exact h M hM (Jk k) (hJ₀L.trans hLJ) n hset Λ hΛ c hcl hcu (𝒢k k) hgrid (ηk k) (Uk k) hpar hre (μk k) hμ hμle
      Ω mΩ P ℱ W hW (sJk k) (sFk k) hsJ hsF (H'k k) hpath hrange (sak k) hsa hsa' A (ℱ.mono (hs₀ k) _ hA)
  · obtain ⟨hLJ, ⟨-, -, -, hn, hlog⟩, -⟩ := hmem k
    have hn0 : (0 : ℝ) < n :=
      (Real.rpow_pos_of_pos (zero_lt_one.trans_le (hL1.trans hLJ)) _).trans_le hn
    rw [Fintype.card_fin]
    exact count_mul_exp_le hdeg (add_pos_of_pos_of_nonneg hn0 (Nat.cast_nonneg M)) hK
      ((le_max_right _ _).trans hlog) hν hL1 hLdeg hLJ

end QD.M7aListboundClaim
