module

public import QD.Statements.M10.M10Strip
public import QD.Statements.M10.M10Finite
public import QD.Statements.M10.PCut
public import QD.Statements.M7.Everylength
public import QD.Statements.M6.Initial
public import QD.Statements.M7.Longprofile
public import QD.Statements.M7.Propagation
public import QD.Statements.M6.Short
public import QD.Statements.M1.Stability
public import QD.Statements.M9.Induction
public import QD.Statements.M7.M7bEveryJ0Claim
public import UnboundedSpectral.Statements.SelfAdjointResolvent
public import QD.Proofs.M10Strip.Events
public import QD.Proofs.M10Strip.Path
public import QD.Proofs.M10Strip.Sizes
public import QD.Lib.GoodInitial
public import QD.Lib.LengthLarge
public import QD.Lib.LevelGrid
public import QD.Lib.GridDiameter
public import QD.Lib.GridBoxCells
public import QD.Lib.SiteFacts
public import QD.Lib.ProfileBounds
public import QD.Lib.CubeBox
public import QD.Lib.M6Path

/-!
# Proof of Lemma 15.5 (one interval) 

The cube of side `⌈J^{100B}⌉` about `x` and a product mesh of the rectangle `I' × [η_{J^B}, η_J]`. At the mesh points
Lemma 15.4 compares the finite resolvent with the positive branch at `s_J`; at the height `η_{J^B}` the distant blocks come from
Theorem 3.3 (G5) and Proposition 11.6 (`Events.lean`, `far_event`). The resolvent identity of the finite cube and (15.1) of
Proposition 15.1 give the estimates on the whole rectangle (`Path.lean`). At `J = J₀` the fixed bounds come from Proposition 10.1 at
`L₀ = M^b`,
carried to `s_{J₀}` from the initial estimate of Proposition 10.3 by the block changes of Proposition 11.6 (`Events.lean`,
`carry_event`; the paper cites Proposition 11.1, whose block changes are part of Proposition 11.6), and the trace from
`M7bEveryJ0Claim`. The hypotheses Proposition 12.4 (used through `M7bEveryJ0Claim`), Proposition 11.1 and the resolvent of a
self-adjoint operator are not used.
-/

public section

open MeasureTheory Filter Topology UnboundedSpectral
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate ComplexOrder ENNReal NNReal

namespace QD.M10Strip

/-- The conditions on the length `J` used in the proof. -/
lemma eventually_length {ν₀ c₁ cc : ℝ} (hν : 0 < ν₀) (B K J₀ CD Cc Lm : ℝ) : ∀ᶠ J : ℝ in atTop,
    57 ≤ J ∧ J₀ ≤ J ∧ 6 * J ^ (0.6 : ℝ) ≤ J ∧ Real.log 2 + 101 * B * Real.log J ≤ J ^ ν₀ ∧
      K * Real.log J ≤ J ^ (0.00003 : ℝ) ∧ 2 * |CD| ≤ J ∧ (424 * B + 33) * Real.log J ≤ J ∧ 16 * Cc ≤ J ∧
      3 / cc ≤ J ∧ 16 / c₁ ≤ J ^ (1 / 4 : ℝ) ∧ 8 ≤ J ^ (1 / 5 : ℝ) ∧ Lm ≤ J ∧ 101 * B * Real.log J ≤ J := by
  have hrp : ∀ (C e : ℝ), 0 < e → ∀ᶠ J : ℝ in atTop, C ≤ J ^ e := fun C e he =>
    (tendsto_rpow_atTop he).eventually_ge_atTop C
  have hlog1 : ∀ a : ℝ, ∀ᶠ J : ℝ in atTop, a * Real.log J ≤ J := by
    intro a
    filter_upwards [QD.Lib.LengthLarge.eventually_const_mul_log_le_rpow a one_pos] with J hJ
    rwa [Real.rpow_one] at hJ
  filter_upwards [eventually_ge_atTop (57 : ℝ), eventually_ge_atTop J₀, hrp 6 0.4 (by norm_num),
    hrp (2 * Real.log 2) ν₀ hν, QD.Lib.LengthLarge.eventually_const_mul_log_le_rpow (2 * (101 * B)) hν,
    QD.Lib.LengthLarge.eventually_const_mul_log_le_rpow K (by norm_num : (0 : ℝ) < 0.00003),
    eventually_ge_atTop (2 * |CD|), hlog1 (424 * B + 33), eventually_ge_atTop (16 * Cc), eventually_ge_atTop (3 / cc),
    hrp (16 / c₁) (1 / 4) (by norm_num), hrp 8 (1 / 5) (by norm_num), eventually_ge_atTop Lm, hlog1 (101 * B)]
    with J h57 hJ h6 hl2 hlog hprob hCD hexp hCc hcc hc1 h8 hLm h101
  have hJ0 : 0 < J := lt_of_lt_of_le (by norm_num) h57
  refine ⟨h57, hJ, ?_, by linarith only [hl2, hlog], hprob, hCD, hexp, hCc, hcc, hc1, h8, hLm, h101⟩
  refine (mul_le_mul_of_nonneg_right h6 (Real.rpow_nonneg hJ0.le _)).trans_eq ?_
  rw [← Real.rpow_add hJ0]
  norm_num

/-- The inequalities between the errors at the length `J`: `δ = J^{-30}`, `ε = J^{-7} + J^{-1/4}` and the mesh error
`κ = 2 J^{-40B} η_{J^B}^{-2}`. -/
lemma error_sizes {J B ν₀ : ℝ} (hJ : 57 ≤ J) (hB : 2 ≤ B) (hν' : ν₀ ≤ 10 ^ (-16 : ℝ))
    (h8 : 8 ≤ J ^ (1 / 5 : ℝ)) :
    let κ := 2 * J ^ (-(40 * B)) * (etaOf (J ^ B))⁻¹ * (etaOf (J ^ B))⁻¹
    let e := J ^ (-30 : ℝ) + (J ^ (-7 : ℝ) + J ^ (-(1 / 4 : ℝ)) + κ)
    e ≤ 4 * J ^ (-(1 / 4 : ℝ)) ∧ 4 * J ^ (-(1 / 4 : ℝ)) ≤ 1 ∧ 4 * J ^ (-(1 / 4 : ℝ)) ≤ (1 / 2) * J ^ (-ν₀) ∧
      J ^ (-30 : ℝ) + κ ≤ J ^ (-25 : ℝ) ∧ etaOf (J ^ B) = J ^ (-(12 * B)) := by
  intro κ e
  have hJ0 : 0 < J := lt_of_lt_of_le (by norm_num) hJ
  have hJ1 : 1 ≤ J := le_trans (by norm_num) hJ
  have heta : etaOf (J ^ B) = J ^ (-(12 * B)) := by
    rw [etaOf, ← Real.rpow_mul hJ0.le]
    ring_nf
  have hκ : κ = 2 * J ^ (-(16 * B)) := by
    change 2 * J ^ (-(40 * B)) * (etaOf (J ^ B))⁻¹ * (etaOf (J ^ B))⁻¹ = _
    rw [heta, ← Real.rpow_neg hJ0.le, neg_neg, mul_assoc, mul_assoc, ← Real.rpow_add hJ0, ← Real.rpow_add hJ0]
    ring_nf
  have hmono : ∀ s t : ℝ, s ≤ t → J ^ s ≤ J ^ t := fun s t h => Real.rpow_le_rpow_of_exponent_le hJ1 h
  have hκ30 : κ ≤ 2 * J ^ (-30 : ℝ) := by
    rw [hκ]
    exact mul_le_mul_of_nonneg_left (hmono _ _ (by linarith only [hB])) zero_le_two
  have hJk : ∀ (k : ℕ) (s t : ℝ), (k : ℝ) ≤ J → s + 1 ≤ t → (k : ℝ) * J ^ s ≤ J ^ t := by
    intro k s t hk hst
    refine (mul_le_mul_of_nonneg_right hk (Real.rpow_nonneg hJ0.le _)).trans ?_
    refine le_trans (le_of_eq ?_) (hmono _ _ hst)
    rw [add_comm, Real.rpow_add hJ0, Real.rpow_one]
  have h30 : J ^ (-30 : ℝ) ≤ J ^ (-(1 / 4 : ℝ)) := hmono _ _ (by norm_num)
  have h7 : J ^ (-7 : ℝ) ≤ J ^ (-(1 / 4 : ℝ)) := hmono _ _ (by norm_num)
  have hκq : κ ≤ J ^ (-(1 / 4 : ℝ)) := by
    refine hκ30.trans ?_
    exact_mod_cast hJk 2 (-30) (-(1 / 4)) (by exact_mod_cast le_trans (by norm_num) hJ) (by norm_num)
  have h15 : J ^ (-(1 / 4 : ℝ)) * J ^ (1 / 5 : ℝ) ≤ 1 := by
    rw [← Real.rpow_add hJ0]
    exact Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num)
  have h8q : 8 * J ^ (-(1 / 4 : ℝ)) ≤ 1 := by
    refine le_trans ?_ h15
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left h8 (Real.rpow_nonneg hJ0.le _)
  have hν16 : ν₀ ≤ 1 / 20 := hν'.trans (by
    rw [Real.rpow_neg (by norm_num)]
    norm_num)
  have h8ν : 8 * J ^ (-(1 / 4 : ℝ)) ≤ J ^ (-ν₀) := by
    have h1 : J ^ (-(1 / 4 : ℝ)) * J ^ (1 / 5 : ℝ) ≤ J ^ (-ν₀) := by
      rw [← Real.rpow_add hJ0]
      exact hmono _ _ (by linarith only [hν16])
    refine le_trans ?_ h1
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left h8 (Real.rpow_nonneg hJ0.le _)
  have hq0 : 0 ≤ J ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg hJ0.le _
  refine ⟨?_, by linarith only [h8q, hq0], by linarith only [h8ν], ?_, heta⟩
  · change J ^ (-30 : ℝ) + (J ^ (-7 : ℝ) + J ^ (-(1 / 4 : ℝ)) + κ) ≤ _
    linarith only [h30, h7, hκq]
  · have h3 : (3 : ℝ) * J ^ (-30 : ℝ) ≤ J ^ (-25 : ℝ) := by
      exact_mod_cast hJk 3 (-30) (-25) (by exact_mod_cast le_trans (by norm_num) hJ) (by norm_num)
    linarith only [h3, hκ30]

/-- **Lemma 15.5**. -/
theorem proof : QD.M10Finite.Stmt → QD.PCut.Stmt → QD.Everylength.Stmt → QD.Initial.Stmt → QD.Longprofile.Stmt →
    QD.Propagation.Stmt → QD.Short.Stmt → QD.Stability.Stmt → QD.Induction.Stmt → QD.M7bEveryJ0Claim.Stmt →
    UnboundedSpectral.SelfAdjointResolvent.Stmt → QD.M10Strip.Stmt := by
  intro hFin hPC _ hIn hLP _ hSh hStab hInd hM7b _ cstar hc0 hc12 a b ha hab hb
  obtain ⟨Cc, cc, hCc, hcc, CD, hPC⟩ := hPC
  obtain ⟨CprF, hF⟩ := hFin cstar hc0 hc12 a b ha hab hb
  obtain ⟨CprI, CbI, hI⟩ := hInd a b ha hab hb cstar hc0 hc12
  obtain ⟨CprE, hE⟩ := hM7b cstar hc0 hc12 a b ha hab hb
  obtain ⟨CprC, hC⟩ := carry_event hSh hIn hLP hc0 hc12 ha hab hb
  obtain ⟨Lm, hLm0, hLm⟩ := msc_lipschitz ha hb
  obtain ⟨Cpr, hCpr⟩ : ∃ C : ℝ, C = max (max CprF CprI) (max (max CprC CprE) 1) := ⟨_, rfl⟩
  have hCprF : CprF ≤ Cpr := hCpr ▸ (le_max_left _ _).trans (le_max_left _ _)
  have hCprI : CprI ≤ Cpr := hCpr ▸ (le_max_right _ _).trans (le_max_left _ _)
  have hCprC : CprC ≤ Cpr := hCpr ▸ ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hCprE : CprE ≤ Cpr := hCpr ▸ ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hCpr1 : 1 ≤ Cpr := hCpr ▸ (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨Cbulk, hCbulk⟩ : ∃ C : ℝ, C = max CbI 0 := ⟨_, rfl⟩
  have hCb0 : 0 ≤ Cbulk := hCbulk ▸ le_max_right _ _
  obtain ⟨νF, γF, hνF, hγF, CempF, qF, mF, hF⟩ := hF Cpr hCprF
  obtain ⟨νI, γI, hνI, hγI, CempI, qI, mI, hI⟩ := hI Cpr Cbulk hCprI (hCbulk ▸ le_max_left _ _)
  obtain ⟨CempE, hE⟩ := hE Cpr hCprE
  obtain ⟨c₁, hc₁, qc, hC⟩ := hC Cpr hCprC
  have hbL : ∀ ν : ℝ, 0 < ν → 10 ^ (3 : ℕ) / ν < 2 * 10 ^ (3 : ℕ) / ν := fun ν hν =>
    div_lt_div_of_pos_right (by norm_num) hν
  refine ⟨min νF νI, min γF γI, lt_min hνF hνI, lt_min hγF hγI,
    fun ν b' b₃ => max (max (CempF ν b' b₃) (CempI ν b' b₃)) (max CempE (max 1
      (if h : 0 < ν ∧ ν ≤ 10 ^ (-16 : ℝ) then
        (hC ν h.1 h.2 (2 * 10 ^ (3 : ℕ) / ν) (hbL ν h.1)).choose_spec.2.choose else 0))),
    fun Cemp => max (max (qF Cemp) (qI Cemp)) (max (max
      (if h : 0 < Cemp then ((far_event hLP hc0 hc12 ha hab hb hCpr1 h).choose : ℝ) else 0)
      (if h : CempE ≤ Cemp then ((hE Cemp h).choose : ℝ) else 0)) (max (qc Cemp : ℝ) (10 ^ 15))),
    fun q => max (mF q) (mI q), fun p hp hk₁ hk₂ hk₃ hk₄ hν hγ Cemp hCemp hqS hqm hm => ?_⟩
  intro ν₀ B
  have hp' := hp
  obtain ⟨hν0, hν16, -, hb₃, hq₀, -, -, -, -, -, -, -, hB, -, -⟩ := hp'
  have hν16' : p.ν₀ ≤ 10 ^ (-16 : ℝ) := hν16.trans_eq (by
    rw [← Real.rpow_intCast]
    norm_num)
  have hCempF : CempF p.ν₀ p.b p.b₃ ≤ Cemp := ((le_max_left _ _).trans (le_max_left _ _)).trans hCemp
  have hCempI : CempI p.ν₀ p.b p.b₃ ≤ Cemp := ((le_max_right _ _).trans (le_max_left _ _)).trans hCemp
  have hCempE : CempE ≤ Cemp := ((le_max_left _ _).trans (le_max_right _ _)).trans hCemp
  have hCemp0 : 0 < Cemp :=
    one_pos.trans_le (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hCemp)
  obtain ⟨bL, hbLdef⟩ : ∃ t : ℝ, t = 2 * 10 ^ (3 : ℕ) / p.ν₀ := ⟨_, rfl⟩
  have hpc : 0 < p.ν₀ ∧ p.ν₀ ≤ 10 ^ (-16 : ℝ) := ⟨hν0, hν16'⟩
  have hCempC := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hCemp
  rw [dite_eq_left hpc] at hCempC
  have hCspec := (hC p.ν₀ hpc.1 hpc.2 (2 * 10 ^ (3 : ℕ) / p.ν₀) (hbL p.ν₀ hpc.1)).choose_spec
  have hcarry := hCspec.2.choose_spec Cemp hCempC hCemp0
  obtain ⟨Cq, hCqdef⟩ : ∃ t : ℝ, t = (hC p.ν₀ hpc.1 hpc.2 (2 * 10 ^ (3 : ℕ) / p.ν₀) (hbL p.ν₀ hpc.1)).choose :=
    ⟨_, rfl⟩
  rw [← hCqdef] at hCspec hcarry
  have hCq : 0 < Cq := hCspec.1
  rw [← hbLdef] at hcarry
  refine ⟨8, Cq + 2, c₁ / 4, 3, by positivity, fun D hD => ?_⟩
  have hB6 : 10 ^ 6 ≤ B := by
    have h := (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hB)
    change (10 : ℝ) ^ 6 ≤ p.B
    linarith only [h, hb₃]
  have hB2 : 2 ≤ B := le_trans (by norm_num) hB6
  have hB1 : 1 ≤ B := one_le_two.trans hB2
  have hB0 : 0 < B := one_pos.trans_le hB1
  -- the thresholds of the orders
  obtain ⟨kk, hkk⟩ := hk₁
  obtain ⟨kq, hkq⟩ := hk₃
  have hqSF : qF Cemp ≤ p.qStar := ((le_max_left _ _).trans (le_max_left _ _)).trans hqS
  have hqSI : qI Cemp ≤ p.qStar := ((le_max_right _ _).trans (le_max_left _ _)).trans hqS
  have hqSfar := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hqS
  have hqSE := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hqS
  have hqSc := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hqS
  have hqS15 := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hqS
  rw [dite_eq_left hCemp0, hkk] at hqSfar
  rw [dite_eq_left hCempE, hkk] at hqSE
  rw [hkk] at hqSc hqS15
  have hfarS : (far_event hLP hc0 hc12 ha hab hb hCpr1 hCemp0).choose ≤ kk := by exact_mod_cast hqSfar
  have hES : (hE Cemp hCempE).choose ≤ kk := by exact_mod_cast hqSE
  have hcS : qc Cemp ≤ kk := by exact_mod_cast hqSc
  have hk8 : (10 : ℝ) ^ (8 : ℕ) < (10 : ℝ) ^ (-6 : ℤ) * kk := by
    rw [zpow_neg, lt_inv_mul_iff₀ (by positivity)]
    norm_num at hqS15 ⊢
    linarith only [hqS15]
  have hkq' : (10 : ℝ) ^ (13 : ℕ) * ((kk : ℝ) + 1) < kq := by
    rw [← hkq, ← hkk, add_comm]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith only [le_max_left p.qStar p.m]) (by positivity)) hq₀
  have hkkq : kk ≤ kq := by
    have h1 : (kk : ℝ) ≤ kq := by
      refine le_trans ?_ hkq'.le
      have h13 : (1 : ℝ) ≤ 10 ^ (13 : ℕ) := one_le_pow₀ (by norm_num)
      exact (le_add_of_nonneg_right zero_le_one).trans (le_mul_of_one_le_left (by positivity) h13)
    exact_mod_cast h1
  have hkq0 : (0 : ℝ) ≤ kq := Nat.cast_nonneg _
  obtain ⟨μ, hμ, hfar⟩ := (far_event hLP hc0 hc12 ha hab hb hCpr1 hCemp0).choose_spec kk hfarS hk8 kq hkq'
  obtain ⟨M₀P, J₀P, hfar⟩ := hfar p.ν₀ hν0 hν16'
  have hD1 : 0 < D + 1 := by linarith only [hD]
  obtain ⟨M₀F, hF⟩ := hF p hp ⟨kk, hkk⟩ hk₂ ⟨kq, hkq⟩ hk₄ (hν.trans (min_le_left _ _)) (hγ.trans (min_le_left _ _))
    Cemp hCempF hqSF hqm ((le_max_left _ _).trans hm) 1 (D + 1) hD1
  obtain ⟨CG, hI⟩ := hI p hp ⟨kk, hkk⟩ hk₂ ⟨kq, hkq⟩ hk₄ (hν.trans (min_le_right _ _)) (hγ.trans (min_le_right _ _))
    Cemp hCempI hqSI hqm ((le_max_right _ _).trans hm)
  obtain ⟨D₀min, hI⟩ := hI CG le_rfl
  obtain ⟨Ca, Ce, M₀I, hI⟩ := hI (max D₀min (D + 1)) (le_max_left _ _)
  obtain ⟨M₀E, hE⟩ := (hE Cemp hCempE).choose_spec kq (hES.trans hkkq) p.ν₀ hν0 hν16' B hB1 (D + 1) hD1 6
    (by norm_num)
  obtain ⟨M₀C, hcarry⟩ := hcarry kq (hcS.trans hkkq) (D + 1) hD1
  have hbL0 : 0 < bL := by
    rw [hbLdef]
    positivity
  have hbLbig : 100000 ≤ bL := by
    have h16 : (10 : ℝ) ^ (-16 : ℝ) ≤ 10 ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h2 : (10 : ℝ) ^ (-2 : ℝ) = 1 / 100 := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_two]
      norm_num
    have hν100 : p.ν₀ ≤ 1 / 100 := hν16'.trans (h16.trans_eq h2)
    rw [hbLdef, le_div_iff₀ hν0]
    linarith only [hν100]
  have hlen := QD.Lib.LengthLarge.eventually_forall_lengthJ hB1
    (eventually_length (c₁ := c₁) (cc := cc) hν0 B (D + 100 * B) J₀P (CD (D + 1)) Cc Lm)
  have hsmall : ∀ c : ℝ, 0 < c → ∀ᶠ M : ℕ in atTop, CG * (M : ℝ) ^ (-c) ≤ μ := fun c hc => by
    have h := ((tendsto_rpow_neg_atTop hc).comp tendsto_natCast_atTop_atTop).const_mul CG
    rw [mul_zero] at h
    exact h.eventually_le_const hμ
  have hnat : ∀ {P : ℝ → Prop}, (∀ᶠ x : ℝ in atTop, P x) → ∀ᶠ M : ℕ in atTop, P M := fun h =>
    tendsto_natCast_atTop_atTop.eventually h
  have hsize : ∀ᶠ M : ℕ in atTop, 4 ≤ (M : ℝ) ∧ 202 * B ≤ (M : ℝ) ^ (0.05 : ℝ) ∧ 2 * Real.log 2 ≤ (M : ℝ) ^ (0.95 : ℝ) ∧
      bL * Real.log M ≤ (M : ℝ) ^ (0.9 : ℝ) ∧ D + 100 * B ≤ (M : ℝ) ^ (0.1 : ℝ) ∧ 2 / c₁ ≤ (M : ℝ) ^ (1 / 4 : ℝ) := by
    have hrp : ∀ (C e : ℝ), 0 < e → ∀ᶠ J : ℝ in atTop, C ≤ J ^ e := fun C e he =>
      (tendsto_rpow_atTop he).eventually_ge_atTop C
    exact hnat ((eventually_ge_atTop (4 : ℝ)).and <| (hrp (202 * B) 0.05 (by norm_num)).and <|
      (hrp (2 * Real.log 2) 0.95 (by norm_num)).and <|
      (QD.Lib.LengthLarge.eventually_const_mul_log_le_rpow bL (by norm_num : (0 : ℝ) < 0.9)).and <|
      (hrp (D + 100 * B) 0.1 (by norm_num)).and <| hrp (2 / c₁) (1 / 4) (by norm_num))
  have hev := (eventually_ge_atTop M₀F).and <| (eventually_ge_atTop M₀I).and <| (eventually_ge_atTop M₀C).and <|
    (hnat (eventually_ge_atTop M₀E)).and <| (hnat (eventually_ge_atTop M₀P)).and <|
    (hsmall Numbers.formBoundExp (by unfold Numbers.formBoundExp; norm_num)).and <|
    (hsmall Numbers.sameSignExp (by unfold Numbers.sameSignExp; norm_num)).and <|
    (QD.Lib.LengthLarge.eventually_natCast_le_lengthJ_rpow hB1 hν0).and <|
    (QD.Lib.LengthLarge.eventually_natCast_le_lengthJ_rpow hB1 (by norm_num : (0 : ℝ) < 1 / 8)).and <| hsize.and hlen
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 hev
  refine ⟨M₀, fun M hM cf hc hdeg Ω mΩ P ℱ W hW j x => ?_⟩
  intro J
  obtain ⟨hMF, hMI, hMC, hME, hMP, h41, h43, hMν, hM8, ⟨hM4, hM05, hM95, hMlog, hM01, hMc⟩, hlen⟩ := hM₀ M hM
  obtain ⟨hJ57, hJP, hJgrid, hJside, hJprob, hJCD, hJexp, hJCc, hJcc, hJc1, hJ8, hJLm, hJlog⟩ := hlen j
  have hMr0 : (0 : ℝ) < M := lt_of_lt_of_le (by norm_num) hM4
  have hM0 : 0 < M := Nat.cast_pos.1 hMr0
  have hM1 : (1 : ℝ) ≤ M := le_trans (by norm_num) hM4
  have hJ0 : 0 < J := lt_of_lt_of_le (by norm_num) hJ57
  have hJ1 : 1 ≤ J := le_trans (by norm_num) hJ57
  have hJ2 : 2 ≤ J := le_trans (by norm_num) hJ57
  have hmono : ∀ s t : ℝ, s ≤ t → J ^ s ≤ J ^ t := fun s t h => Real.rpow_le_rpow_of_exponent_le hJ1 h
  have hJle : ∀ t : ℝ, 1 ≤ t → J ≤ J ^ t := fun t ht => by simpa using hmono 1 t ht
  have hMJ : (M : ℝ) ≤ J ^ p.ν₀ := hMν j
  have hMJ8 : (M : ℝ) ≤ J ^ (1 / 8 : ℝ) := hM8 j
  -- the cube
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌈J ^ (100 * B)⌉₊ := ⟨_, rfl⟩
  have hX1 : 1 ≤ J ^ (100 * B) := Real.one_le_rpow hJ1 (by positivity)
  have hn1 : J ^ (100 * B) ≤ n := hn ▸ Nat.le_ceil _
  have hn2 : (n : ℝ) ≤ 2 * J ^ (100 * B) := by
    have := Nat.ceil_lt_add_one (zero_le_one.trans hX1)
    rw [← hn] at this
    linarith only [this, hX1]
  have hn0 : (0 : ℝ) < n := (Real.rpow_pos_of_pos hJ0 _).trans_le hn1
  have hJn : J ≤ (n : ℝ) := (hJle _ (by linarith only [hB1])).trans hn1
  have hn1' : 1 ≤ n := by exact_mod_cast hJ1.trans hJn
  have hn90 : J ^ (90 : ℝ) ≤ n := (hmono _ _ (by linarith only [hB1])).trans hn1
  have hnB : (n : ℝ) ≤ J ^ (101 * B) := by
    refine hn2.trans ?_
    rw [show 101 * B = B + 100 * B by ring, Real.rpow_add hJ0]
    exact mul_le_mul_of_nonneg_right (hJ2.trans (hJle _ hB1)) (Real.rpow_nonneg hJ0.le _)
  have hnB3 : (n : ℝ) ≤ J ^ (B ^ 3) := by
    refine hnB.trans (hmono _ _ ?_)
    have h101 : 101 ≤ B ^ 2 := by
      have h := pow_le_pow_left₀ (by norm_num) hB6 2
      exact le_trans (by norm_num) h
    have e : B ^ 3 = B ^ 2 * B := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right h101 hB0.le
  obtain ⟨Λ, hΛdef⟩ : ∃ Λ : Finset Site, Λ = cube (fun i => x i - (n / 2 : ℕ)) n := ⟨_, rfl⟩
  have hΛ : IsCubeOfSide Λ n := ⟨_, hΛdef⟩
  have : Nonempty Λ := by
    rw [← Fintype.card_pos_iff, QD.Lib.SiteFacts.card_of_isCubeOfSide hΛ]
    exact pow_pos hn1' 3
  have hbox : ∀ x' ∈ boxAround x (J ^ (120 : ℝ)), x' ∈ Λ ∧ ∀ y : Site, y ∉ Λ → (n : ℝ) / 3 ≤ supDist x' y := by
    intro x' hx'
    rw [hΛdef]
    refine cube_about x x' ?_ hx'
    have h120 : 1 ≤ J ^ (120 : ℝ) := Real.one_le_rpow hJ1 (by norm_num)
    have h12 : 12 * J ^ (120 : ℝ) ≤ J ^ (121 : ℝ) := by
      rw [show (121 : ℝ) = 1 + 120 by norm_num, Real.rpow_add hJ0, Real.rpow_one]
      exact mul_le_mul_of_nonneg_right (le_trans (by norm_num) hJ57) (Real.rpow_nonneg hJ0.le _)
    have h121 : J ^ (121 : ℝ) ≤ n := (hmono _ _ (by linarith only [hB2])).trans hn1
    linarith only [h120, h12, h121]
  -- the grid
  have h06 : J ^ (0.6 : ℝ) ≤ J := by simpa using hmono 0.6 1 (by norm_num)
  have hellpos : 0 < ellOf J := Nat.ceil_pos.2 (Real.rpow_pos_of_pos hJ0 _)
  obtain ⟨𝒢, h𝒢⟩ : ∃ 𝒢 : Finpartition Λ, IsGridOfLevel (ellOf J) Λ 𝒢 := by
    have hle : ellOf J ≤ n := Nat.ceil_le.2 (h06.trans hJn)
    rw [hΛdef]
    exact QD.Lib.LevelGrid.exists_isGridOfLevel _ hellpos hle
  have hell : (ellOf J : ℝ) < J ^ (0.6 : ℝ) + 1 := Nat.ceil_lt_add_one (Real.rpow_nonneg hJ0.le _)
  have h106 : 1 ≤ J ^ (0.6 : ℝ) := Real.one_le_rpow hJ1 (by norm_num)
  have hdiam : (M3.gridDiameter 𝒢 : ℝ) ≤ 3 * (ellOf J : ℝ) := by
    exact_mod_cast QD.Lib.GridDiameter.gridDiameter_le h𝒢
  have hgrid1 : (M3.gridDiameter 𝒢 : ℝ) ≤ 1 * J := by linarith only [hJgrid, hdiam, hell, h106]
  have hgrid6 : (M3.gridDiameter 𝒢 : ℝ) ≤ 6 * J ^ (0.6 : ℝ) := by linarith only [hdiam, hell, h106]
  have hsides : ∀ Q ∈ 𝒢.parts, IsBoxWithSidesAtLeast (6⁻¹ * J ^ (0.6 : ℝ)) Q := by
    intro Q hQ
    obtain ⟨lo, hi, hle, hQe, hs⟩ := QD.Lib.GridBoxCells.isBoxWithSidesAtLeast_of_mem_parts hellpos h𝒢 hQ
    refine ⟨lo, hi, hle, hQe, fun i => le_trans ?_ (hs i)⟩
    have h1 : J ^ (0.6 : ℝ) ≤ (ellOf J : ℝ) := Nat.le_ceil _
    linarith only [h1, h106]
  -- the mesh
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌈4 * J ^ (40 * B)⌉₊ := ⟨_, rfl⟩
  have hY : J ≤ J ^ (40 * B) := hJle _ (by linarith only [hB1])
  have hY0 : 0 < J ^ (40 * B) := Real.rpow_pos_of_pos hJ0 _
  have hN1 : 4 * J ^ (40 * B) ≤ N := hN ▸ Nat.le_ceil _
  have hN2 : (N : ℝ) + 1 ≤ 5 * J ^ (40 * B) := by
    have := Nat.ceil_lt_add_one (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hY0.le)
    rw [← hN] at this
    linarith only [this, hY, hJ57]
  have hN0r : (0 : ℝ) < N := lt_of_lt_of_le (mul_pos (by norm_num) hY0) hN1
  have hN0 : 0 < N := Nat.cast_pos.1 hN0r
  obtain ⟨hetaJ, hlow1, hlowν, hsum25, hetaB⟩ := error_sizes hJ57 hB2 hν16' hJ8
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = J ^ (-(40 * B)) := ⟨_, rfl⟩
  rw [← hh] at hetaJ hsum25
  have hh0 : 0 < h := hh ▸ Real.rpow_pos_of_pos hJ0 _
  have hspace : ∀ w : ℝ, w ≤ 4 → w / N ≤ h := by
    intro w hw
    rw [div_le_iff₀ hN0r, hh, Real.rpow_neg hJ0.le]
    refine hw.trans ?_
    rw [inv_mul_eq_div, le_div_iff₀ hY0]
    exact hN1
  have hηu : etaOf J = J ^ (-12 : ℝ) := rfl
  have hηu1 : etaOf J ≤ 1 := hηu ▸ Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num)
  have hηl0 : 0 < etaOf (J ^ B) := hetaB ▸ Real.rpow_pos_of_pos hJ0 _
  have hηlu : etaOf (J ^ B) ≤ etaOf J := by
    rw [hetaB, hηu]
    exact hmono _ _ (by linarith only [hB1])
  have hEsp : (b - a) / N ≤ h := hspace _ (by linarith only [ha, hb])
  have hηsp : (etaOf J - etaOf (J ^ B)) / N ≤ h := hspace _ (by linarith only [hηu1, hηl0])
  have hn2m : (n : ℝ) ^ (-2 : ℝ) ≤ etaOf (J ^ B) := by
    have h1 : (n : ℝ) ^ (-2 : ℝ) ≤ (J ^ (100 * B)) ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hJ0 _) hn1 (by norm_num)
    refine h1.trans ?_
    rw [← Real.rpow_mul hJ0.le, hetaB]
    exact hmono _ _ (by linarith only [hB1])
  have hηu10 : etaOf J ≤ J ^ (-10 : ℝ) := hηu ▸ hmono _ _ (by norm_num)
  -- the times
  have htime : 0 ≤ timeOf J := sub_nonneg.2 (Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num))
  obtain ⟨sJ, hsJ⟩ : ∃ s : ℝ≥0, s = (timeOf J).toNNReal := ⟨_, rfl⟩
  have hsJr : (sJ : ℝ) = timeOf J := hsJ ▸ Real.coe_toNNReal _ htime
  have hsJlt : (sJ : ℝ) < 1 := by
    rw [hsJr]
    exact sub_lt_self _ (Real.rpow_pos_of_pos hJ0 _)
  have hsJ1 : sJ ≤ 1 := NNReal.coe_le_coe.1 (by rw [NNReal.coe_one]; exact hsJlt.le)
  -- the exceptional probabilities
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = J ^ (-(D + 100 * B)) := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := hq ▸ Real.rpow_nonneg hJ0.le _
  have hnq : ∀ t : ℝ, D + 1 ≤ t → (n : ℝ) ^ (-t) ≤ q := by
    intro t ht
    have h1 : (n : ℝ) ^ (-t) ≤ (J ^ (100 * B)) ^ (-t) :=
      Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hJ0 _) hn1 (by linarith only [ht, hD])
    refine h1.trans ?_
    rw [← Real.rpow_mul hJ0.le, hq]
    refine hmono _ _ ?_
    have h2 := mul_le_mul_of_nonneg_left ht (show (0 : ℝ) ≤ 100 * B by positivity)
    have h3 : D ≤ 100 * B * D := le_mul_of_one_le_left hD.le (by linarith only [hB1])
    linarith only [h2, h3]
  have hnMq : ((n : ℝ) + M) ^ (-(D + 1)) ≤ q :=
    (Real.rpow_le_rpow_of_nonpos hn0 (le_add_of_nonneg_right (Nat.cast_nonneg _))
      (by linarith only [hD])).trans (hnq _ le_rfl)
  have hexpq : Real.exp (-(J ^ (0.00003 : ℝ))) ≤ q := by
    rw [hq, Real.rpow_def_of_pos hJ0 (-(D + 100 * B)), Real.exp_le_exp]
    linarith only [hJprob]
  have hsetup : M6.IsInitialSetup p.ν₀ J n M := by
    refine ⟨hJ2, hν0, hν16', hn90, max_le hMJ (le_trans ?_ hJside)⟩
    have hexp : p.ν₀ ≤ 101 * B :=
      (hν16'.trans (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num))).trans (by linarith only [hB1])
    have hMB : (M : ℝ) ≤ J ^ (101 * B) := hMJ.trans (hmono _ _ hexp)
    rw [← Real.log_rpow hJ0, ← Real.log_mul two_ne_zero (Real.rpow_pos_of_pos hJ0 _).ne']
    refine Real.log_le_log (add_pos_of_pos_of_nonneg hn0 (Nat.cast_nonneg _)) ?_
    linarith only [hnB, hMB]
  -- the list of Lemma 15.4
  obtain ⟨L, hL⟩ : ∃ L : Finset (ℝ × ℝ × ℝ), L = (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).image
      fun ik => (meshPt a b N ik.1, meshPt a b N ik.1, meshPt (etaOf (J ^ B)) (etaOf J) N ik.2) := ⟨_, rfl⟩
  have hLcard : (L.card : ℝ) ≤ (n : ℝ) ^ 1 := by
    rw [pow_one]
    have h1 : L.card ≤ (N + 1) * (N + 1) := by
      rw [hL]
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, Finset.card_range]
    have h2 : (L.card : ℝ) ≤ ((N : ℝ) + 1) * ((N : ℝ) + 1) := by exact_mod_cast h1
    have h3 := mul_le_mul hN2 hN2 (by positivity) (mul_nonneg (by norm_num) hY0.le)
    have h4 : 5 * J ^ (40 * B) * (5 * J ^ (40 * B)) ≤ J ^ (100 * B) := by
      have e : J ^ (100 * B) = J ^ (20 * B) * (J ^ (40 * B) * J ^ (40 * B)) := by
        rw [← Real.rpow_add hJ0, ← Real.rpow_add hJ0]
        ring_nf
      have h25 : 25 ≤ J ^ (20 * B) := (le_trans (by norm_num) hJ57).trans (hJle _ (by linarith only [hB1]))
      have e2 : 5 * J ^ (40 * B) * (5 * J ^ (40 * B)) = 25 * (J ^ (40 * B) * J ^ (40 * B)) := by ring
      rw [e, e2]
      exact mul_le_mul_of_nonneg_right h25 (mul_nonneg hY0.le hY0.le)
    exact h2.trans (h3.trans (h4.trans hn1))
  have hLmem : ∀ e ∈ L, e.1 ∈ Set.Icc a b ∧ e.2.1 ∈ Set.Icc a b ∧ |e.2.1 - e.1| ≤ J ^ (-10 : ℝ) ∧
      (n : ℝ) ^ (-2 : ℝ) ≤ e.2.2 ∧ e.2.2 ≤ J ^ (-10 : ℝ) := by
    intro e he
    rw [hL, Finset.mem_image] at he
    obtain ⟨⟨i, k⟩, hik, rfl⟩ := he
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hik
    have hEi := meshPt_mem hab hN0 (Nat.lt_succ_iff.1 hik.1)
    have hηk := meshPt_mem hηlu hN0 (Nat.lt_succ_iff.1 hik.2)
    refine ⟨hEi, hEi, ?_, hn2m.trans hηk.1, hηk.2.trans hηu10⟩
    dsimp only
    rw [sub_self, abs_zero]
    exact Real.rpow_nonneg hJ0.le _
  have hFinP := hF M hMF cf hc hdeg Ω mΩ P ℱ W hW j n Λ hΛ hn90 hnB3 L hLcard hLmem
  have hCutP := (hPC cstar hc0 hc12 cf hc hdeg M hM0 Ω mΩ P ℱ W hW).2.2 (D + 1) hD1 n Λ hn1' hΛ
  dsimp only at hFinP hCutP
  -- one event for each mesh energy
  have hmeshP : ∀ i : Fin (N + 1), ∃ T : Set Ω, P T ≤ ENNReal.ofReal (11 * q) ∧ ∀ ω, ω ∉ T →
      (∀ u v : Λ, J ^ (100 : ℝ) ≤ supDist u.1 v.1 →
        matOpNorm (block (hermitianBM (walkMatrix cf Λ) W 1 ω -
          (⟨meshPt a b N i, etaOf (J ^ B)⟩ : ℂ) • 1)⁻¹ u v) ≤ J ^ (-25 : ℝ)) ∧
      (j = 0 → BaseBounds (walkMatrix cf Λ) sJ (meshPt a b N i) (Cq + 1) (c₁ / 2) ((M : ℝ) ^ (-(0.47 : ℝ)))
        (hermitianBM (walkMatrix cf Λ) W sJ ω)) := by
    intro i
    obtain ⟨E, hEdef⟩ : ∃ E : ℝ, E = meshPt a b N i := ⟨_, rfl⟩
    have hE' : E ∈ Set.Icc a b := hEdef ▸ meshPt_mem hab hN0 (Nat.lt_succ_iff.1 i.2)
    rw [← hEdef]
    -- the distant blocks
    have hfarT : ∃ T : Set Ω, P T ≤ ENNReal.ofReal (2 * q) ∧ ∀ ω, ω ∉ T → ∀ u v : Λ,
        J ^ (100 : ℝ) ≤ supDist u.1 v.1 → matOpNorm (block (hermitianBM (walkMatrix cf Λ) W 1 ω -
          (⟨E, etaOf (J ^ B)⟩ : ℂ) • 1)⁻¹ u v) ≤ J ^ (-25 : ℝ) := by
      have hηl10 : etaOf (J ^ B) ≤ J ^ (-10 : ℝ) := hηlu.trans hηu10
      have hdatum : IsDatumAtLevel (Set.Icc a b) M p.B Cbulk j Λ n E 𝒢 [⟨E, etaOf (J ^ B)⟩] := by
        refine ⟨hΛ, hn90, hnB3, QD.Lib.LengthLarge.mem_intervalJ_of_mem_Icc ha hb hCb0 M j hE', h𝒢, by simp,
          etaOf (J ^ B), hn2m, hηl10, fun z hz => ?_⟩
        rw [List.mem_singleton.1 hz]
        refine ⟨rfl, ?_⟩
        dsimp only
        rw [sub_self, abs_zero]
        exact Real.rpow_nonneg hJ0.le _
      have hind := (hI M hMI cf hc hdeg Ω mΩ P ℱ W hW j Λ n E 𝒢 _ hdatum).1
      have h40 : J ^ (40 : ℝ) ≤ heightLength 0 (etaOf (J ^ B)) := by
        rw [heightLength, zero_add, hetaB, ← Real.rpow_mul hJ0.le]
        exact hmono _ _ (by linarith only [hB6])
      have hfb := hfar M hMP J hJP n hsetup Λ hΛ cf hc hdeg 𝒢 hgrid1 E (etaOf (J ^ B)) hE' hηl0 hn2m hηl10 h40 Ω mΩ P
        ℱ W hW
      refine ⟨_, (measure_union_le _ _).trans ((add_le_add hind hfb).trans ?_), fun ω hω => ?_⟩
      · rw [two_mul, ENNReal.ofReal_add hq0 hq0]
        exact add_le_add (ENNReal.ofReal_le_ofReal (hnq _ (le_max_right _ _))) (ENNReal.ofReal_le_ofReal hexpq)
      rw [Set.mem_union, not_or] at hω
      have hG := not_not.1 hω.1
      unfold GoodAtLevel at hG
      obtain ⟨hH, hr, g, -, -, gZ, hsol, hcl⟩ := hG
      have hinit := QD.Lib.GoodInitial.initialEstimateUpper_of_goodClauses (μ := μ) hH hr hsol hcl hJ1 hν0.le
        (zero_le_one.trans hCpr1) (hkq ▸ hkq0) h41 h43
      rw [hkq] at hinit
      exact not_not.1 fun hbad => hω.2 ⟨hinit, hbad⟩
    -- the bounds at `J₀`
    have hbaseT : ∃ T : Set Ω, P T ≤ ENNReal.ofReal (9 * q) ∧ ∀ ω, ω ∉ T → j = 0 →
        BaseBounds (walkMatrix cf Λ) sJ E (Cq + 1) (c₁ / 2) ((M : ℝ) ^ (-(0.47 : ℝ)))
          (hermitianBM (walkMatrix cf Λ) W sJ ω) := by
      by_cases hj : j = 0
      swap
      · exact ⟨∅, by rw [measure_empty]; exact zero_le, fun _ _ h => absurd h hj⟩
      have hJexp0 : J = Real.exp ((M : ℝ) ^ (0.9 : ℝ)) := by
        change lengthJ M p.B j = _
        rw [hj]
        rfl
      have hlogJ : Real.log J = (M : ℝ) ^ (0.9 : ℝ) := by rw [hJexp0, Real.log_exp]
      have hMbLJ : (M : ℝ) ^ bL ≤ J := by
        rw [Real.rpow_def_of_pos hMr0, hJexp0, Real.exp_le_exp, mul_comm]
        exact hMlog
      have hMbL0 : 0 < (M : ℝ) ^ bL := Real.rpow_pos_of_pos hMr0 _
      have hMbL1 : 1 ≤ (M : ℝ) ^ bL := Real.one_le_rpow hM1 hbL0.le
      have hn90' : ((M : ℝ) ^ bL) ^ (90 : ℝ) ≤ n :=
        (Real.rpow_le_rpow hMbL0.le hMbLJ (by norm_num)).trans hn90
      have hlog1 : Real.log ((n : ℝ) + 1) ≤ (M : ℝ) ^ (0.95 : ℝ) := by
        have h1 : (n : ℝ) + 1 ≤ 2 * J ^ (101 * B) := by
          have : 1 ≤ J ^ (101 * B) := Real.one_le_rpow hJ1 (by positivity)
          linarith only [this, hnB]
        have h2 := Real.log_le_log (add_pos hn0 one_pos) h1
        rw [Real.log_mul two_ne_zero (Real.rpow_pos_of_pos hJ0 _).ne', Real.log_rpow hJ0, hlogJ] at h2
        have h3 : 101 * B * (M : ℝ) ^ (0.9 : ℝ) ≤ (M : ℝ) ^ (0.95 : ℝ) / 2 := by
          have e : (M : ℝ) ^ (0.95 : ℝ) = (M : ℝ) ^ (0.05 : ℝ) * (M : ℝ) ^ (0.9 : ℝ) := by
            rw [← Real.rpow_add hMr0]
            norm_num
          rw [e, le_div_iff₀ two_pos, mul_comm, ← mul_assoc]
          refine mul_le_mul_of_nonneg_right (le_trans ?_ hM05) (Real.rpow_nonneg hMr0.le _)
          linarith only [hB0]
        linarith only [h2, h3, hM95]
      have hlog2 : Real.log ((n : ℝ) + M) ≤ (M : ℝ) ^ (2 : ℝ) := by
        have h1 : (n : ℝ) + M ≤ ((n : ℝ) + 1) * M := by
          have h2 : (n : ℝ) ≤ n * M := le_mul_of_one_le_right hn0.le hM1
          linarith only [h2]
        have h3 := Real.log_le_log (add_pos_of_pos_of_nonneg hn0 (Nat.cast_nonneg _)) h1
        rw [Real.log_mul (add_pos hn0 one_pos).ne' hMr0.ne'] at h3
        have h4 : (M : ℝ) ^ (0.95 : ℝ) ≤ M := by
          simpa using Real.rpow_le_rpow_of_exponent_le hM1 (show (0.95 : ℝ) ≤ 1 by norm_num)
        have h5 := Real.log_le_self hMr0.le
        rw [Real.rpow_two]
        nlinarith only [h3, h4, h5, hlog1, hM4]
      have hsT : timeOf ((M : ℝ) ^ bL) ≤ sJ := by
        rw [hsJr]
        exact sub_le_sub_left (Real.rpow_le_rpow_of_nonpos hMbL0 hMbLJ (by norm_num)) _
      have hsn : (sJ : ℝ) ≤ 1 - (n : ℝ) ^ (-2 : ℝ) := by
        rw [hsJr]
        exact sub_le_sub_left (Real.rpow_le_rpow_of_nonpos hJ0 hJn (by norm_num)) _
      have hexpL : Real.exp (-(((M : ℝ) ^ bL) ^ (0.00003 : ℝ))) ≤ q := by
        rw [hq, Real.rpow_def_of_pos hJ0 (-(D + 100 * B)), Real.exp_le_exp, hlogJ, ← Real.rpow_mul hMr0.le, mul_neg,
          neg_le_neg_iff, mul_comm]
        have h1 : (M : ℝ) ^ (1 : ℝ) ≤ (M : ℝ) ^ (bL * 0.00003) :=
          Real.rpow_le_rpow_of_exponent_le hM1 (by linarith only [hbLbig])
        refine le_trans ?_ h1
        have e : (M : ℝ) ^ (1 : ℝ) = (M : ℝ) ^ (0.1 : ℝ) * (M : ℝ) ^ (0.9 : ℝ) := by
          rw [← Real.rpow_add hMr0]
          norm_num
        rw [e]
        exact mul_le_mul_of_nonneg_right hM01 (Real.rpow_nonneg hMr0.le _)
      have hcarryb := hcarry M hMC n hn90' hlog2 hlog1 Λ hΛ cf hc hdeg E hE' Ω mΩ P ℱ W hW sJ hsT hsn
      have htr := (hE M hME J hJexp0 n hn90 hnB3 Λ hΛ cf hc hdeg Ω mΩ P ℱ W hW sJ hsJr).2 E hE' 𝒢 hsides hgrid6
      refine ⟨_, (measure_union_le _ _).trans ((add_le_add hcarryb htr).trans ?_), fun ω hω _ => ?_⟩
      · have h8 : 4 * (((n : ℝ) + M) ^ (-(D + 1)) + Real.exp (-(((M : ℝ) ^ bL) ^ (0.00003 : ℝ)))) ≤ 8 * q := by
          linarith only [hnMq, hexpL]
        rw [show (9 : ℝ) * q = 8 * q + q by ring, ENNReal.ofReal_add (mul_nonneg (by norm_num) hq0) hq0]
        exact add_le_add (ENNReal.ofReal_le_ofReal h8) (ENNReal.ofReal_le_ofReal hnMq)
      rw [Set.mem_union, not_or] at hω
      have h1 := not_not.1 hω.1
      have h2 := (not_not.1 hω.2).2
      intro g hg
      obtain ⟨hup, him⟩ := h1 g hg
      have hL4 : ((M : ℝ) ^ bL) ^ (-(1 / 4 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hMbL1 (by norm_num)
      have hLc : ((M : ℝ) ^ bL) ^ (-(1 / 4 : ℝ)) ≤ c₁ / 2 := by
        have h4 : (M : ℝ) ^ (1 : ℝ) ≤ (M : ℝ) ^ bL := Real.rpow_le_rpow_of_exponent_le hM1 (by linarith only [hbLbig])
        rw [Real.rpow_one] at h4
        have h5 : ((M : ℝ) ^ bL) ^ (-(1 / 4 : ℝ)) ≤ (M : ℝ) ^ (-(1 / 4 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hMr0 h4 (by norm_num)
        refine h5.trans ?_
        rw [Real.rpow_neg hMr0.le]
        refine (inv_anti₀ (div_pos two_pos hc₁) hMc).trans_eq ?_
        rw [inv_div]
      refine ⟨fun x y => (hup x y).trans (add_le_add le_rfl hL4), fun x => ?_⟩
      obtain ⟨herr, -, -⟩ := h2 g hg
      refine ⟨?_, herr x⟩
      have hgap : ((((c₁ - ((M : ℝ) ^ bL) ^ (-(1 / 4 : ℝ))) - c₁ / 2 : ℝ)) : ℂ) •
          (1 : Matrix (Fin M) (Fin M) ℂ) |>.PosSemidef :=
        Matrix.PosSemidef.one.smul (by exact_mod_cast (by linarith only [hLc] :
          (0 : ℝ) ≤ (c₁ - ((M : ℝ) ^ bL) ^ (-(1 / 4 : ℝ))) - c₁ / 2))
      convert (him x).add hgap using 1
      simp only [Complex.ofReal_sub, sub_smul]
      abel
    obtain ⟨T1, hT1, hT1g⟩ := hfarT
    obtain ⟨T2, hT2, hT2g⟩ := hbaseT
    refine ⟨T1 ∪ T2, (measure_union_le _ _).trans ((add_le_add hT1 hT2).trans_eq ?_), fun ω hω => ?_⟩
    · rw [← ENNReal.ofReal_add (mul_nonneg zero_le_two hq0) (mul_nonneg (by norm_num) hq0)]
      ring_nf
    rw [Set.mem_union, not_or] at hω
    exact ⟨hT1g ω hω.1, hT2g ω hω.2⟩
  choose T hT hTg using hmeshP
  -- the union
  have htotal : (n : ℝ) ^ (-(D + 1)) + (n : ℝ) ^ (-(D + 1)) + ((N + 1 : ℕ) : ℝ) * (11 * q) ≤ J ^ (-D) := by
    have h1 := hnq (D + 1) le_rfl
    have h2 : ((N + 1 : ℕ) : ℝ) * (11 * q) ≤ 5 * J ^ (40 * B) * (11 * q) := by
      push_cast
      exact mul_le_mul_of_nonneg_right hN2 (mul_nonneg (by norm_num) hq0)
    have h3 : 57 * J ^ (40 * B) ≤ J ^ (100 * B) := by
      have e : J ^ (100 * B) = J ^ (60 * B) * J ^ (40 * B) := by
        rw [← Real.rpow_add hJ0]
        ring_nf
      rw [e]
      exact mul_le_mul_of_nonneg_right (hJ57.trans (hJle _ (by linarith only [hB1]))) hY0.le
    have h4 : J ^ (100 * B) * q = J ^ (-D) := by
      rw [hq, ← Real.rpow_add hJ0]
      ring_nf
    have h5 := mul_le_mul_of_nonneg_right h3 hq0
    rw [h4] at h5
    have h6 : q ≤ J ^ (40 * B) * q := le_mul_of_one_le_left hq0 (hJ1.trans hY)
    linarith only [h1, h2, h5, h6]
  refine (prob_cover P T (Real.rpow_nonneg hn0.le _) (Real.rpow_nonneg hn0.le _) (mul_nonneg (by norm_num) hq0)
    (fun ω hFω hCω hTω => ?_) hFinP hCutP hT).trans (ENNReal.ofReal_le_ofReal htotal)
  -- the estimates on one path
  refine fun hbad => hbad fun Φ hΦ => ?_
  have hfin := not_not.1 hFω
  have hcutω := (not_not.1 hCω).2.2 Φ hΦ
  have hH1 : (hermitianBM (walkMatrix cf Λ) W 1 ω).IsHermitian := by
    rw [QD.Lib.M6Path.hermitianBM_eq_input]
    exact QD.Lib.M6Path.isHermitian_input _ _
  have hHs : (hermitianBM (walkMatrix cf Λ) W sJ ω).IsHermitian := by
    rw [QD.Lib.M6Path.hermitianBM_eq_input]
    exact QD.Lib.M6Path.isHermitian_input _ _
  have hcut : ∀ E ∈ Set.Icc a b, ∀ η ∈ Set.Icc (etaOf (J ^ B)) (etaOf J), ∀ x' : Λ,
      x'.1 ∈ boxAround x (J ^ (120 : ℝ)) →
      CutNear Φ (hermitianBM (walkMatrix cf Λ) W 1 ω) E η (J ^ (-30 : ℝ)) x' := by
    intro E _ η hη x' hx'
    have hlogn : Real.log n ≤ J := by
      have := Real.log_le_log hn0 hnB
      rw [Real.log_rpow hJ0] at this
      exact this.trans hJlog
    refine cutNear_of x' (hbox x'.1 hx').2 (hηl0.trans_le hη.1) (hη.2.trans hηu1) (by positivity)
      (Real.rpow_nonneg hJ0.le _) ?_ hcutω
    exact cut_small hCc hcc hM0 hJ2 hB1 hn1 hn2 (hetaB ▸ hη.1) hJCD hJCc hJcc hlogn hJexp
  have huniq : ∀ E : ℝ, ∀ g g' : Λ → ℂ,
      IsPositiveBranch (hermitianBM (walkMatrix cf Λ) W sJ ω) (walkMatrix cf Λ) sJ E g →
      IsPositiveBranch (hermitianBM (walkMatrix cf Λ) W sJ ω) (walkMatrix cf Λ) sJ E g' → g' = g := by
    intro E g g' hg hg'
    have h := hStab cstar hc0 hc12 Λ (QD.Lib.CubeBox.isBox_of_isCubeOfSide hΛ hn1') cf hc hdeg M hM0 _ hHs sJ
      sJ.2 hsJlt.le
    exact (h.2.2 (sub_pos.2 hsJlt) E g hg).1 g' hg'
  have hone : ((1 : ℝ≥0) : ℝ) = 1 := NNReal.coe_one
  have hres : ∀ (E η : ℝ) (g : Λ → ℂ), shiftedResolvent (hermitianBM (walkMatrix cf Λ) W 1 ω) (walkMatrix cf Λ) 1
      ((E : ℂ) + (η : ℂ) * Complex.I) g = finRes (hermitianBM (walkMatrix cf Λ) W 1 ω) E η := by
    intro E η g
    rw [shiftedResolvent, shiftedArg, finRes]
    simp
  have hmeshData : ∀ i ≤ N, ∃ g : Λ → ℂ,
      IsPositiveBranch (hermitianBM (walkMatrix cf Λ) W sJ ω) (walkMatrix cf Λ) sJ (meshPt a b N i) g ∧
      CrudeBoundsCore Cpr p.q₀ J (J ^ (p.ν₀ / 2)) (hermitianBM (walkMatrix cf Λ) W sJ ω)
        (shiftedResolvent (hermitianBM (walkMatrix cf Λ) W sJ ω) (walkMatrix cf Λ) sJ (meshPt a b N i : ℂ) g) ∧
      ∀ k ≤ N, ∀ u v : Λ, ‖block (finRes (hermitianBM (walkMatrix cf Λ) W 1 ω) (meshPt a b N i)
          (meshPt (etaOf (J ^ B)) (etaOf J) N k) -
        shiftedResolvent (hermitianBM (walkMatrix cf Λ) W sJ ω) (walkMatrix cf Λ) sJ (meshPt a b N i : ℂ) g) u v‖ ≤
          J ^ (-7 : ℝ) + J ^ (-(1 / 4 : ℝ)) := by
    intro i hi
    have hmemL : ∀ k ≤ N, (meshPt a b N i, meshPt a b N i, meshPt (etaOf (J ^ B)) (etaOf J) N k) ∈ L := by
      intro k hk
      rw [hL, Finset.mem_image]
      exact ⟨(i, k), Finset.mem_product.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hi),
        Finset.mem_range.2 (Nat.lt_succ_of_le hk)⟩, rfl⟩
    have h0 := hfin _ (hmemL 0 (Nat.zero_le _))
    dsimp only at h0
    rw [← hsJ] at h0
    obtain ⟨g, hg, hR1, -⟩ := h0
    refine ⟨g, hg, hR1, fun k hk u v => ?_⟩
    have hk' := hfin _ (hmemL k hk)
    dsimp only at hk'
    rw [← hsJ] at hk'
    obtain ⟨g', hg', -, hs⟩ := hk'
    obtain rfl := huniq _ _ _ hg hg'
    obtain ⟨⟨gu, hgu⟩, hbd⟩ := hs 1 hsJ1 le_rfl
    have h := hbd gu hgu u v
    rw [hone, hres] at h
    exact h
  have hUb : ∀ u v : Λ, J ^ (p.ν₀ / 2) * profile Cpr p.q₀ J u.1 v.1 ≤ J ^ (p.ν₀ / 2) := fun u v =>
    mul_le_of_le_one_right (Real.rpow_nonneg hJ0.le _)
      (QD.Lib.ProfileBounds.profile_le_one (zero_le_one.trans hCpr1) (hkq ▸ hkq0) hJ0.le _ _)
  have hhalf : J ^ (p.ν₀ / 2) ≤ J ^ p.ν₀ := hmono _ _ (by linarith only [hν0])
  have hhalfneg : J ^ (-p.ν₀) ≤ J ^ (-(p.ν₀ / 2)) := hmono _ _ (by linarith only [hν0])
  have hνge : 1 ≤ J ^ p.ν₀ := Real.one_le_rpow hJ1 hν0.le
  have hδ0 : 0 < J ^ (-30 : ℝ) := Real.rpow_pos_of_pos hJ0 _
  have hε0 : 0 ≤ J ^ (-7 : ℝ) + J ^ (-(1 / 4 : ℝ)) :=
    add_nonneg (Real.rpow_nonneg hJ0.le _) (Real.rpow_nonneg hJ0.le _)
  have hfarω : ∀ i ≤ N, ∀ u v : Λ, J ^ (100 : ℝ) ≤ supDist u.1 v.1 →
      ‖block (finRes (hermitianBM (walkMatrix cf Λ) W 1 ω) (meshPt a b N i) (etaOf (J ^ B))) u v‖ ≤
        J ^ (-25 : ℝ) := by
    intro i hi u v huv
    have h := (hTg ⟨i, Nat.lt_succ_of_le hi⟩ ω (hTω _)).1 u v huv
    rw [Complex.mk_eq_add_mul_I] at h
    exact h
  refine ⟨?_, fun hj => ?_⟩
  · refine strip_of hH1 (U := J ^ (p.ν₀ / 2)) (ρ := J ^ (-(p.ν₀ / 2))) (ε := J ^ (-7 : ℝ) + J ^ (-(1 / 4 : ℝ)))
      (δ := J ^ (-30 : ℝ)) (h := h) (N := N) hN0 hηl0 hηlu hEsp hηsp (fun i hi => ?_) hfarω
      (fun x' hx' => (hbox x' hx').1) hcut ?_ ?_ ?_ hsum25 hδ0 hε0
    · obtain ⟨g, -, hR1, hnear⟩ := hmeshData i hi
      refine ⟨_, fun u v => ?_, fun u => ?_, hnear⟩
      · exact (hR1.2.2 u v).trans (hUb u v)
      · have := (hR1.2.1 u).1
        rwa [← Real.rpow_neg hJ0.le] at this
    · linarith only [hetaJ]
    · change J ^ (p.ν₀ / 2) + _ ≤ 2 * J ^ p.ν₀
      linarith only [hetaJ, hlow1, hhalf, hνge]
    · change (1 / 2 : ℝ) * J ^ (-p.ν₀) ≤ _
      linarith only [hetaJ, hlowν, hhalfneg]
  · have hJq : 16 / c₁ ≤ J ^ (1 / 4 : ℝ) := hJc1
    have hq14 : 0 < J ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos hJ0 _
    have hqc : 4 * J ^ (-(1 / 4 : ℝ)) ≤ c₁ / 4 := by
      have h1 := mul_le_mul_of_nonneg_right hJq hq14.le
      rw [← Real.rpow_add hJ0, add_neg_cancel, Real.rpow_zero, div_mul_eq_mul_div, div_le_iff₀ hc₁] at h1
      linarith only [h1]
    have hJM : J ^ (-(1 / 4 : ℝ)) ≤ (M : ℝ) ^ (-2 : ℝ) := by
      have h1 := Real.rpow_le_rpow_of_nonpos hMr0 hMJ8 (show (-2 : ℝ) ≤ 0 by norm_num)
      rw [← Real.rpow_mul hJ0.le] at h1
      have e : (1 / 8 : ℝ) * -2 = -(1 / 4) := by norm_num
      rwa [e] at h1
    have h4M : 4 * J ^ (-(1 / 4 : ℝ)) ≤ (M : ℝ) ^ (-(0.47 : ℝ)) := by
      have h1 : (4 : ℝ) * (M : ℝ) ^ (-2 : ℝ) ≤ (M : ℝ) ^ (-1 : ℝ) := by
        have e : (M : ℝ) ^ (-1 : ℝ) = M * (M : ℝ) ^ (-2 : ℝ) := by
          rw [show (-1 : ℝ) = 1 + -2 by norm_num, Real.rpow_add hMr0, Real.rpow_one]
        rw [e]
        exact mul_le_mul_of_nonneg_right hM4 (Real.rpow_nonneg hMr0.le _)
      have h2 : (M : ℝ) ^ (-1 : ℝ) ≤ (M : ℝ) ^ (-(0.47 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
      exact (mul_le_mul_of_nonneg_left hJM (by norm_num)).trans (h1.trans h2)
    have hLh : Lm * h ≤ J ^ (-(1 / 4 : ℝ)) := by
      have h1 : Lm * h ≤ J * J ^ (-(40 * B)) := by
        rw [hh]
        exact mul_le_mul_of_nonneg_right hJLm (Real.rpow_nonneg hJ0.le _)
      refine h1.trans ?_
      have e : J * J ^ (-(40 * B)) = J ^ (1 + -(40 * B)) := by rw [Real.rpow_add hJ0, Real.rpow_one]
      rw [e]
      exact hmono _ _ (by linarith only [hB1])
    refine base_of hH1 (U := Cq + 1) (ρ := c₁ / 2) (ε := J ^ (-7 : ℝ) + J ^ (-(1 / 4 : ℝ)))
      (δ := J ^ (-30 : ℝ)) (h := h) (e := (M : ℝ) ^ (-(0.47 : ℝ))) (L := Lm) (N := N) hN0 hηl0 hηlu hEsp hηsp
      (fun i hi => ?_) (fun x' hx' => (hbox x' hx').1) hcut
      (fun E hE₁ E' hE₂ hEE => (hLm E hE₁ E' hE₂).trans (mul_le_mul_of_nonneg_left hEE hLm0)) ?_ ?_ ?_ hδ0 hε0
    · obtain ⟨g, hg, -, hnear⟩ := hmeshData i hi
      have hB' := (hTg ⟨i, Nat.lt_succ_of_le hi⟩ ω (hTω _)).2 hj g hg
      refine ⟨_, ⟨fun u v => hB'.1 u v, fun u => (hB'.2 u).1, hnear⟩, fun u => ?_⟩
      have htr := (hB'.2 u).2
      rw [hg.2.1.2 u] at htr
      exact htr
    · linarith only [hetaJ, hlow1]
    · linarith only [hetaJ, hqc]
    · have h5 : (M : ℝ) ^ (-(0.47 : ℝ)) ≤ (M : ℝ) ^ (-(0.46 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
      linarith only [hetaJ, h4M, hLh, hq14, h5]

end QD.M10Strip
