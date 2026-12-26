module

public import QD.Lib.RowsTestCore.Union
public import QD.Lib.RangeOne
public import QD.Lib.LengthLarge
public import QD.Lib.AdmissibleB
public import QD.Statements.M13.RowsTestConfClaim
public import QD.Statements.M13.RowsInitial
public import QD.Statements.M13.RowsEventConfClaim
public import QD.Statements.M7.Columns
public import QD.Statements.M7.M7aListboundClaim
public import QD.Statements.M7.Propagation
public import QD.Statements.M1.Continuation
public import QD.Statements.M9.Induction
public import QD.Statements.Exist.ExistLevel
public import QD.Statements.Background.ItoFormula
public import QD.Statements.Background.SupermartingaleMaximal

/-!
# Proof of the claim `RowsTestConfClaim` (Testing the row, with any prescribed confidence), Lemma 18.6 and its proof

The argument of Lemma 18.6 (`QD.Proofs.RowsTest`), whose general part is the library `QD.Lib.RowsTestCore` (moved there): at
each prescribed pair, test, pair of sites and pair of points of a `1/4`-net, the exponential martingale
inequality bounds the failure by `4 exp(-J^{38.6}/2)` (proof of Lemma 18.6), and `union_bound` sums these over an index set of
size
at most `1024 r^{4k+24} 9^{4M}`. The only step that depends on the confidence is the count: `count_conf` bounds the sum by
`4 r^{-D}` once `200 B (4k + 24 + D) log J ≤ J`, which holds for every level `j` once `M` is large (`r < J^{200B}`).

The hypotheses `RowsInitial`, `Columns`, `Continuation`, `Propagation`, `Induction`, `M7aListboundClaim`, `ExistLevel` and
`RowsEventConfClaim` are not used: the statement bounds the part of the failure inside the event of §18, whose own failure is
bounded by `RowsEventConfClaim`, and the content of the other inputs reaches the proof through `M13.RowsEvent`.
-/

public section

namespace QD.RowsTestConfClaim

open Real

/-- `9^{4M} ≤ e^{16 J}` for `M ≤ J`. -/
lemma nine_pow_le_exp {M : ℕ} {J : ℝ} (hM : (M : ℝ) ≤ J) : (9 : ℝ) ^ (4 * M) ≤ exp (16 * J) := by
  have h9 : (9 : ℝ) ≤ exp 4 := by
    have h := Real.add_one_le_exp (2 : ℝ)
    have e : exp 4 = exp 2 * exp 2 := by rw [← Real.exp_add]; norm_num
    nlinarith
  calc (9 : ℝ) ^ (4 * M) ≤ exp 4 ^ (4 * M) := pow_le_pow_left₀ (by norm_num) h9 _
    _ = exp (((4 * M : ℕ) : ℝ) * 4) := by rw [Real.exp_nat_mul]
    _ ≤ exp (16 * J) := Real.exp_le_exp.2 (by push_cast; linarith)

/-- The exponential martingale bound at `J ≥ 40`: `exp(-1/(2 (J^{-19.3})²)) ≤ e^{-20 J}`. -/
lemma exp_tail_le {J : ℝ} (hJ : 40 ≤ J) : exp (-(1 / (2 * (J ^ (-19.3 : ℝ)) ^ 2))) ≤ exp (-(20 * J)) := by
  have hJ0 : 0 < J := by linarith
  have hp : 0 < J ^ (-19.3 : ℝ) := Real.rpow_pos_of_pos hJ0 _
  have hle : J ^ (-19.3 : ℝ) ≤ J⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hsq : (J ^ (-19.3 : ℝ)) ^ 2 ≤ (J ^ 2)⁻¹ := by
    rw [← inv_pow]; exact pow_le_pow_left₀ hp.le hle 2
  have key : 20 * J ≤ 1 / (2 * (J ^ (-19.3 : ℝ)) ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    calc 20 * J * (2 * (J ^ (-19.3 : ℝ)) ^ 2) ≤ 20 * J * (2 * (J ^ 2)⁻¹) := by gcongr
      _ = 40 / J := by field_simp; norm_num
      _ ≤ 1 := by rw [div_le_one hJ0]; exact hJ
  exact Real.exp_le_exp.2 (by linarith)

/-- **The count, with confidence `r^{-D}`**: `1024 r^{4k+24} 9^{4M} · 4 exp(-1/(2 (J^{-19.3})²)) ≤ 4 r^{-D}`
once `200 B (4k + 24 + D) log J ≤ J`, for `1 ≤ r < J^{200B}`, `M ≤ J` and `J ≥ 40`. -/
lemma count_conf {J r B D : ℝ} {k M : ℕ} (hD : 0 < D) (hJ : 40 ≤ J)
    (hlog : 200 * B * (4 * k + 24 + D) * Real.log J ≤ J) (hr1 : 1 ≤ r) (hrB : r < J ^ (200 * B))
    (hM : (M : ℝ) ≤ J) :
    1024 * r ^ (4 * k + 24) * 9 ^ (4 * M) * (4 * exp (-(1 / (2 * (J ^ (-19.3 : ℝ)) ^ 2)))) ≤ 4 * r ^ (-D) := by
  have hJ0 : 0 < J := by linarith
  have hr0 : 0 < r := by linarith
  set L := Real.log r with hL
  have hL0 : 0 ≤ L := Real.log_nonneg hr1
  have hLB : L ≤ 200 * B * Real.log J := by
    have h := Real.log_lt_log hr0 hrB
    rw [Real.log_rpow hJ0] at h
    exact h.le
  -- the exponent of `r` in the count, with the confidence, is at most `J`
  have hexp : ((4 * k + 24 : ℕ) : ℝ) * L + D * L ≤ J := by
    have hn : (0 : ℝ) ≤ 4 * k + 24 + D := by positivity
    calc ((4 * k + 24 : ℕ) : ℝ) * L + D * L = (4 * k + 24 + D) * L := by push_cast; ring
      _ ≤ (4 * k + 24 + D) * (200 * B * Real.log J) := mul_le_mul_of_nonneg_left hLB hn
      _ = 200 * B * (4 * k + 24 + D) * Real.log J := by ring
      _ ≤ J := hlog
  have hrk : r ^ (4 * k + 24) = exp (((4 * k + 24 : ℕ) : ℝ) * L) := by
    rw [Real.exp_nat_mul, hL, Real.exp_log hr0]
  have hrD : r ^ (-D) = exp (-(D * L)) := by
    rw [Real.rpow_def_of_pos hr0, hL]; ring_nf
  have h1024 : (1024 : ℝ) ≤ exp 10 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    have e : exp 10 = exp 1 ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e]
    calc (1024 : ℝ) = 2 ^ 10 := by norm_num
      _ ≤ exp 1 ^ 10 := pow_le_pow_left₀ (by norm_num) (by linarith) 10
  rw [hrk, hrD]
  have h9 := nine_pow_le_exp hM
  have ht := exp_tail_le hJ
  calc 1024 * exp (((4 * k + 24 : ℕ) : ℝ) * L) * 9 ^ (4 * M) * (4 * exp (-(1 / (2 * (J ^ (-19.3 : ℝ)) ^ 2))))
      ≤ exp 10 * exp (((4 * k + 24 : ℕ) : ℝ) * L) * exp (16 * J) * (4 * exp (-(20 * J))) := by gcongr
    _ = 4 * exp (10 + ((4 * k + 24 : ℕ) : ℝ) * L + 16 * J - 20 * J) := by
        simp only [sub_eq_add_neg, Real.exp_add]; ring
    _ ≤ 4 * exp (-(D * L)) := by gcongr; linarith

theorem proof : QD.M1Majorization.Stmt → QD.RowsEvolution.Stmt → QD.RowsInitial.Stmt → QD.RowsRow.Stmt →
    QD.Columns.Stmt → QD.Continuation.Stmt → QD.Propagation.Stmt → QD.Induction.Stmt → QD.M7aListboundClaim.Stmt →
    QD.ExistLevel.Stmt → QD.RowsEventConfClaim.Stmt → QD.RowsLastIntervalClaim.Stmt → QD.ItoFormula.Stmt →
    QD.SupermartingaleMaximal.Stmt → QD.RowsTestConfClaim.Stmt := by
  intro hMaj hEv _ hRow _ _ _ _ _ _ _ hLI hItoF hVille cstar hc0 hc1 a₀ b₀ ha₀ hab₀ hb₀
  obtain ⟨ν₀max, γ₂max, hν, hγ, Cemp₀, qStar₀, m₀, HP⟩ :=
    QD.Lib.RowsTestCore.path_bounds hMaj hEv hRow hLI cstar hc0 hc1 a₀ b₀ ha₀ hab₀ hb₀
  refine ⟨ν₀max, γ₂max, hν, hγ, Cemp₀, qStar₀, m₀, fun p hp hq hm hq0 hqm hν₀ hγ₂ Cemp hCe hqS hqm' hm₀ cD ν ν₁ ν₂
    hcD hν' hRE k D hD a b ha hab hb κ hκ1 hκ2 hκ3 hκ4 => ?_⟩
  obtain ⟨C, μ₁, M₀, hC1, hμ₁, hM₀, HB⟩ :=
    HP p hp hq hm hq0 hqm hν₀ hγ₂ Cemp hCe hqS hqm' hm₀ cD ν ν₁ ν₂ hcD hν' hRE a b ha hab hb κ hκ1 hκ2 hκ3 hκ4
  have hB : 1 ≤ p.B := (QD.Lib.AdmissibleB.one_lt_B hp).le
  -- the size conditions on `J`, which hold at every level once `M` is large
  let Big : ℝ → Prop := fun J => 2 * Real.log C + 20 ≤ Real.log J ∧ 40 ≤ J ∧
    200 * p.B * (4 * k + 24 + D) * Real.log J ≤ J ∧ J ^ (-10 : ℝ) ≤ min (a - a₀) (b₀ - b)
  have hBig : ∀ᶠ J : ℝ in Filter.atTop, Big J := by
    have hmin : 0 < min (a - a₀) (b₀ - b) := lt_min (by linarith) (by linarith)
    have h4 : ∀ᶠ J : ℝ in Filter.atTop, J ^ (-10 : ℝ) ≤ min (a - a₀) (b₀ - b) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 10)).eventually (ge_mem_nhds hmin)
    have h3 := QD.Lib.LengthLarge.eventually_const_mul_log_le_rpow (200 * p.B * (4 * k + 24 + D)) one_pos
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (2 * Real.log C + 20), Filter.eventually_ge_atTop 40,
      h3, h4] with J hJ1 hJ2 hJ3 hJ4
    rw [Real.rpow_one] at hJ3
    exact ⟨hJ1, hJ2, hJ3, hJ4⟩
  obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.1 ((QD.Lib.LengthLarge.eventually_forall_lengthJ hB hBig).and
    (QD.Lib.LengthLarge.eventually_natCast_le_lengthJ_rpow hB one_pos))
  refine ⟨4, μ₁, max M₀ M₁, by norm_num, hμ₁, fun μ hμ hμ1 M hM c hc hdeg j r hlev Λ _ hΛ 𝒢 E hE 𝓛 Ta h0 hent => ?_⟩
  have hMM₀ : M₀ ≤ M := le_of_max_le_left hM
  have hMM₁ : M₁ ≤ M := le_of_max_le_right hM
  dsimp only
  intro hL hTa Lf hLf hf Ω mΩ P ℱ W hW
  obtain ⟨hlogC, hJ40, hlog, hmarg⟩ := (hM₁ M hMM₁).1 j
  have hMJ : (M : ℝ) ≤ lengthJ M p.B j := by simpa using (hM₁ M hMM₁).2 j
  obtain ⟨hν₂0, hν₂1, hν₁0, -, -, hν₁₂⟩ := hRE
  have hν₂' : ν₂ ≤ 1 / 1000 := (hν₂1.trans_le (min_le_right _ _)).le.trans (by norm_num)
  have hJ1 : (1 : ℝ) ≤ lengthJ M p.B j := by linarith
  have hr1 : 1 ≤ r := (Real.one_le_rpow hJ1 (by norm_num)).trans hlev.1
  refine (QD.Lib.RowsTestCore.union_bound hEv hItoF hVille hc0 hc1 ha₀ hab₀ hb₀ hc hdeg (hM₀.trans hMM₀) rfl hΛ hE
    h0 hent hL hLf hlev.1 hC1 hlogC hJ40 hmarg hp.1.le (hp.2.1.trans (by norm_num)) hν₁0.le (by linarith) hν₂0.le
    hν₂' (by linarith) hW ?_).trans (ENNReal.ofReal_le_ofReal (count_conf hD hJ40 hlog hr1 hlev.2 hMJ))
  intro ω hev' e he hη hlo hhi z₁ hz₁ z₂ hz₂ hre up₁ up₂ f hf' x₀ y v₂ v₁ hv₂ hv₁
  exact HB μ hμ hμ1 M hMM₀ c hc hdeg j r hlev Λ hΛ 𝒢 E hE 𝓛 Ta h0 hent hTa
    (fun s => hermitianBM (walkMatrix c Λ) W s ω)
    (fun s => ⟨QD.Lib.M6Path.isHermitian_input _ _, QD.Lib.RangeOne.isRangeOne_sum_direction _ _⟩) hev' e he hη
    hlo hhi z₁ hz₁ z₂ hz₂ hre up₁ up₂ f (hf f hf') x₀ y v₂ v₁ hv₂ hv₁

end QD.RowsTestConfClaim
