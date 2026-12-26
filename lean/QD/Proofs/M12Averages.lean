module

public import QD.Proofs.M12Averages.Change
public import QD.Proofs.M12Averages.Facts
public import QD.Statements.M12.M12Averages
public import QD.Statements.M9.Endnorm
public import QD.Statements.M1.M1Recover
public import QD.Statements.M1.M1Sums
public import QD.Statements.M1.M1Variational
public import QD.Statements.M1.M1Ward
public import QD.Statements.M2.M2Range
public import QD.Statements.M7.Paramchange
public import QD.Lib.ParamEvent
public import QD.Lib.BulkStay
public import QD.Lib.PhiEnergy
public import QD.Lib.BulkInterval
public import QD.Lib.M9CellsShared
public import QD.Lib.PositiveUnique
public import QD.Lib.UpperUniqueHermitian
public import QD.Lib.CrudeMono
public import QD.Lib.ProfileBounds
public import QD.Lib.SmoothFacts
public import QD.Lib.RealSliding
public import QD.Lib.CubeBox
public import QD.Lib.Walk
public import QD.Lib.RpowEventually

/-!
# Lemma 17.3 (change of averages)

Proposition 12.1 gives `‖v - Im g‖_∞ ≤ J^{-7}`; the grid transforms `T₀` (real)
and `T̂` (of the pair) come with `(G3)` and `(G6)`; the change of variables `Υ = T̂⁻¹T'`, `Υ₀ = T₀⁻¹T` moves both mixed forms to
the sliding average. `‖𝒞⁰‖` is bounded through Lemma 5.11 and `(G3)`. The unused inputs are Lemma 5.13, Lemma 5.8
and Lemma 5.2.
-/

public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator ENNReal

open QD.Lib.RelNormForms QD.Lib.Smooth Filter

namespace QD.M12Averages

/-- The thresholds on `M`: `J = J_j` is large and the errors are small. -/
lemma eventually_sizes (Jm v : ℝ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
    1 ≤ (M : ℝ) ∧ Jm ≤ Real.exp ((M : ℝ) ^ Numbers.lengthExp) ∧ (M : ℝ) ^ (-(0.45 : ℝ)) / v ≤ 1 / 28 ∧
      (M : ℝ) ^ (-(0.41 : ℝ)) ≤ 1 / 28 := by
  have h9 : (0 : ℝ) < Numbers.lengthExp := by norm_num [Numbers.lengthExp]
  have h1 : ∀ᶠ x : ℝ in atTop, Jm ≤ Real.exp (x ^ Numbers.lengthExp) :=
    (Real.tendsto_exp_atTop.comp (tendsto_rpow_atTop h9)).eventually_ge_atTop Jm
  have h2 : ∀ᶠ x : ℝ in atTop, v⁻¹ * x ^ (-(0.45 : ℝ)) < 1 / 28 :=
    QD.Lib.RpowEventually.eventually_const_mul_rpow_lt _ (by norm_num) (by norm_num)
  have h3 : ∀ᶠ x : ℝ in atTop, 1 * x ^ (-(0.41 : ℝ)) < 1 / 28 :=
    QD.Lib.RpowEventually.eventually_const_mul_rpow_lt _ (by norm_num) (by norm_num)
  have h := tendsto_natCast_atTop_atTop.eventually ((((eventually_ge_atTop (1 : ℝ)).and h1).and h2).and h3)
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 h
  refine ⟨M₀, fun M hM => ?_⟩
  obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := hM₀ M hM
  refine ⟨a, b, ?_, ?_⟩
  · rw [div_eq_inv_mul]
    exact c.le
  · rw [one_mul] at d
    exact d.le

/-- `8ℓ_J ≤ J` and `ℓ_J + 1 ≤ n`. -/
lemma cell_sizes {J : ℝ} {n : ℕ} (hJ : 2000 ≤ J) (hn : J ^ Numbers.minSideExp ≤ n) :
    8 * (ellOf J : ℝ) ≤ J ∧ ellOf J + 1 ≤ n ∧ 1 ≤ n := by
  have hJ0 : 0 < J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  have h4 : 16 ≤ J ^ (0.4 : ℝ) := by
    refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (Real.rpow_nonneg hJ0.le _) ?_
    have e : (J ^ (0.4 : ℝ)) ^ 5 = J ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hJ0.le, ← Real.rpow_natCast J 2]
      norm_num
    rw [e]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hJ 2)
  have h6 : 16 * J ^ (0.6 : ℝ) ≤ J := by
    refine (mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hJ0.le _)).trans_eq ?_
    rw [← Real.rpow_add hJ0]
    norm_num
  have hℓ : (ellOf J : ℝ) ≤ J ^ (0.6 : ℝ) + 1 := by
    have h := Nat.ceil_lt_add_one (Real.rpow_nonneg hJ0.le Numbers.cellExp)
    unfold ellOf
    exact h.le
  have h8 : 8 * (ellOf J : ℝ) ≤ J := by linarith
  have hJn : J ≤ n := by
    refine le_trans ?_ hn
    nth_rewrite 1 [← Real.rpow_one J]
    exact Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num [Numbers.minSideExp])
  have h9 : ((ellOf J + 1 : ℕ) : ℝ) ≤ n := by
    push_cast
    linarith
  have h1 : (1 : ℝ) ≤ n := hJ1.trans hJn
  exact ⟨h8, by exact_mod_cast h9, by exact_mod_cast h1⟩

/-- `J^ν r^{-2} ≤ J^{-399}` for `r ≥ J^{200}`. -/
lemma window_le {J ν r : ℝ} (hJ : 1 ≤ J) (hν : ν ≤ 1) (hr : J ^ (200 : ℝ) ≤ r) :
    J ^ ν * r ^ (-2 : ℝ) ≤ J ^ (-399 : ℝ) := by
  have hJ0 : 0 < J := by linarith
  have h : r ^ (-2 : ℝ) ≤ J ^ (-400 : ℝ) := by
    refine (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hJ0 _) hr (by norm_num)).trans_eq ?_
    rw [← Real.rpow_mul hJ0.le]
    norm_num
  refine (mul_le_mul (Real.rpow_le_rpow_of_exponent_le hJ hν) h (Real.rpow_nonneg
    ((Real.rpow_nonneg hJ0.le _).trans hr) _) (Real.rpow_nonneg hJ0.le _)).trans_eq ?_
  rw [← Real.rpow_add hJ0]
  norm_num

/-- `QD.M12Averages.Stmt` (Lemma 17.3) from its inputs. -/
theorem proof : QD.Endnorm.Stmt → QD.M1Recover.Stmt → QD.M1Sums.Stmt → QD.M1Variational.Stmt → QD.M1Ward.Stmt →
    QD.M2Range.Stmt → QD.Paramchange.Stmt → QD.M12Averages.Stmt := by
  intro hEN _ _ hVar _ hM2 hPC cstar hc0 hc12 lo hi hlo hlohi hhi
  have hA0 : max |lo| |hi| < 2 := max_lt (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ⟨by linarith, by linarith⟩)
  have hA00 : 0 ≤ max |lo| |hi| := (abs_nonneg lo).trans (le_max_left _ _)
  obtain ⟨A, hAd⟩ : ∃ A : ℝ, A = 3 / 2 + max |lo| |hi| / 4 := ⟨_, rfl⟩
  have hA2 : A < 2 := by linarith
  have hA' : 0 ≤ A := by linarith
  have hκ := floorOf_pos hA' hA2
  obtain ⟨hv0, -, -⟩ := QD.Lib.RealFactors.msc_im_lower (E := 0) (by rwa [abs_zero]) hA2
  obtain ⟨Cpr₁, Cbulk₁, h2⟩ := hEN.2 lo hi hlo hlohi hhi cstar hc0 hc12
  obtain ⟨CR, hCR, hRange⟩ := hM2 cstar (1 / 2) hc0 hc12 (by norm_num)
  obtain ⟨h₀, hpar⟩ := QD.Lib.ParamEvent.param_facts hPC
  refine ⟨max Cpr₁ 0, max Cbulk₁ 0, fun Cpr Cbulk hCpr hCbulk => ?_⟩
  obtain ⟨ν₁, γ₁, hν₁, hγ₁, Cemp₀, qStar₀, m₀, h3⟩ :=
    h2 Cpr Cbulk ((le_max_left _ _).trans hCpr) ((le_max_left _ _).trans hCbulk)
  refine ⟨ν₁, γ₁, hν₁, hγ₁, Cemp₀, qStar₀, m₀, fun p hp hqS hpm hq0n hqM hν hγ Cemp hCemp hqs hqm hmm => ?_⟩
  intro ν₀ q₀ B γ₃
  refine ⟨0, fun CG hCG ν hν0 hν3 => ?_⟩
  obtain ⟨M₁, h4⟩ := h3 p hp hqS hpm hq0n hqM hν hγ Cemp hCemp hqs hqm hmm CG
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = weightConst (floorOf A) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    rw [hK, weightConst]
    positivity
  obtain ⟨Jm, hJm⟩ : ∃ Jm : ℝ, Jm = max 2000 (max (max 100 (8 * Cbulk / (2 - max |lo| |hi|)))
      (max h₀ (max (2 / (2 - A)) (112 * K)))) := ⟨_, rfl⟩
  obtain ⟨M₂, hM₂⟩ := eventually_sizes Jm (√(4 - A ^ 2) / 2)
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = CG * (2 + CR * 6) ^ 2 + 72 * K * (1 + 2 * CR) * (2 + CR * 6) +
      108 * CR / floorOf A + 16 * K := ⟨_, rfl⟩
  refine ⟨C, max M₁ M₂, fun M hM cf hcf hdeg j r a₀ E z₁ z₂ => ?_⟩
  intro J n Λ hr1 _ _ hpair 𝒢 hdat a e ha0 ha he0 he H' hgood S τ s vs g g₁ g₂ hbr hup1 hup2 G X v Δ 𝒬 T T' ϖ ϖ' 𝒞 𝒞'
  have hB : 2 ≤ p.B := (QD.Lib.M9CellsShared.parameter_bounds hp hqS).2.2.2.1
  obtain ⟨hM1, hJmin, hsm45, hsm41⟩ := hM₂ M ((le_max_right _ _).trans hM)
  have hJmJ : Jm ≤ J := hJmin.trans (QD.Lib.BulkInterval.lengthJ_zero_le (le_trans one_le_two hB) j)
  have hJ : 2000 ≤ J := (hJm ▸ le_max_left _ _ : 2000 ≤ Jm).trans hJmJ
  have hJb : max 100 (8 * Cbulk / (2 - max |lo| |hi|)) ≤ Jm := by
    rw [hJm]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hJrest : max h₀ (max (2 / (2 - A)) (112 * K)) ≤ J := by
    refine le_trans ?_ hJmJ
    rw [hJm]
    exact (le_max_right _ _).trans (le_max_right _ _)
  have hJh : h₀ ≤ J := (le_max_left _ _).trans hJrest
  have hJA : 2 / (2 - A) ≤ J := (le_max_left _ _).trans ((le_max_right _ _).trans hJrest)
  have hJK : 112 * weightConst (floorOf A) ≤ J := hK ▸ (le_max_right _ _).trans ((le_max_right _ _).trans hJrest)
  have hJ0 : 0 < J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  obtain ⟨hcube, hnJ, -, hEI, hgrid, -, -⟩ := id hdat
  have hE : |E| ≤ A := by
    rw [hAd]
    exact QD.Lib.BulkStay.energy_le hB ((le_max_right _ _).trans hCbulk) hlohi hEI hA0 (hJb.trans hJmin)
  obtain ⟨h8ℓ, hℓn, hn1⟩ := cell_sizes (J := J) (n := n) hJ hnJ
  replace hgrid : IsGridOfLevel (ellOf J) (cube a₀ n) 𝒢 := hgrid
  have hne : Nonempty Λ := by
    refine ⟨⟨fun i => a₀ i + 1, ?_⟩⟩
    change _ ∈ cube a₀ n
    unfold cube box
    refine Finset.mem_Icc.2 ⟨le_rfl, fun i => ?_⟩
    have : (1 : ℤ) ≤ n := by exact_mod_cast hn1
    change a₀ i + 1 ≤ a₀ i + (n : ℤ)
    omega
  have hcf0 : ∀ x i, 0 ≤ cf x i := fun x i => hc0.le.trans (hcf x i)
  -- the pair
  obtain ⟨E₁, E₂, η, hz1, hz2, hsum, hlow, hup⟩ := hpair
  have hν1 : ν ≤ 1 := hν3.le.trans (by norm_num)
  have hr0 : 0 < r := (Real.rpow_pos_of_pos hJ0 _).trans_le hr1
  have hwin := window_le hJ1 hν1 hr1
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = J ^ ν * r ^ (-2 : ℝ) := ⟨_, rfl⟩
  have hδ399 : δ ≤ J ^ (-399 : ℝ) := hδ ▸ hwin
  have hpos : 0 < η := by
    have h : 0 < r ^ 2 * η := (Real.rpow_pos_of_pos hJ0 _).trans_le hlow
    exact pos_of_mul_pos_right h (sq_nonneg r)
  have hηδ : η ≤ δ := by
    have e : r ^ (-2 : ℝ) = (r ^ 2)⁻¹ := by
      rw [Real.rpow_neg hr0.le, Real.rpow_two]
    rw [hδ, e, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hr0 2), mul_comm]
    exact hup
  have hE1 : |E₁ - E| ≤ δ := hδ ▸ (le_add_of_nonneg_right (abs_nonneg _)).trans hsum
  have hE2 : |E₂ - E| ≤ δ := hδ ▸ (le_add_of_nonneg_left (abs_nonneg _)).trans hsum
  have hz1' : z₁ = ⟨E₁, η⟩ := by
    rw [hz1]
    apply Complex.ext <;> simp
  have hz2' : z₂ = conj (⟨E₂, η⟩ : ℂ) := by
    rw [hz2]
    apply Complex.ext <;> simp
  -- the event
  obtain ⟨hH, hR1, g₀, hbr₀, hReg, gZ, hupZ, hgc⟩ := id hgood
  have hMpos : 0 < M := by
    have : (0 : ℝ) < M := lt_of_lt_of_le one_pos hM1
    exact_mod_cast this
  have hτ1 : J ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num)
  have hτ0 : 0 < J ^ (-2 : ℝ) := Real.rpow_pos_of_pos hJ0 _
  have hs0 : 0 ≤ s := sub_nonneg.2 hτ1
  have hs1 : s < 1 := sub_lt_self 1 hτ0
  have hgg : g = g₀ := QD.Lib.PositiveUnique.positiveBranch_unique hMpos hH hcf0 hdeg hs0 hbr hbr₀
  subst hgg
  have hz1Z : z₁ ∈ [z₁, conj z₂] := List.mem_cons_self
  have hz2Z : conj z₂ ∈ [z₁, conj z₂] := List.mem_cons_of_mem _ List.mem_cons_self
  have hg1 : g₁ = gZ z₁ :=
    QD.Lib.UpperUniqueHermitian.upperSolution_unique hMpos hH hcf0 hdeg hs0 hs1.le hup1 (hupZ _ hz1Z)
  have hg2 : g₂ = gZ (conj z₂) :=
    QD.Lib.UpperUniqueHermitian.upperSolution_unique hMpos hH hcf0 hdeg hs0 hs1.le hup2 (hupZ _ hz2Z)
  have hEN4 := h4 M ((le_max_left _ _).trans hM) cf hcf hdeg j Λ n E 𝒢 [z₁, conj z₂] hdat a e H' g gZ hH hR1 hbr hReg
    hupZ hgc
  have htr : normInfInf (1 - ((tauOf J : ℝ) : ℂ) • (twoRes G G * cplx S))⁻¹ < J ^ (0.001 : ℝ) := hEN4.1.2
  have hG6 := hgc.2.2.2.2 z₁ hz1Z (conj z₂) hz2Z
  rw [← hg1, ← hg2] at hG6
  simp only [Complex.conj_conj] at hG6
  -- crude bounds at `E`
  have hν₀16 : p.ν₀ ≤ 10 ^ (-16 : ℤ) := hp.2.1
  have hν₀0 : 0 < p.ν₀ := hp.1
  have hcr := hReg.1.1
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = J ^ (p.ν₀ / 2) := ⟨_, rfl⟩
  have hR0 : 0 < R := hR ▸ Real.rpow_pos_of_pos hJ0 _
  have hν₀small : p.ν₀ / 2 < 0.001 := by
    have h16 : (10 : ℝ) ^ (-16 : ℤ) < 0.001 := by norm_num
    exact lt_of_le_of_lt (by linarith : p.ν₀ / 2 ≤ p.ν₀) (lt_of_le_of_lt hν₀16 h16)
  have hRlt : R < J ^ (0.001 : ℝ) := hR ▸ Real.rpow_lt_rpow_of_exponent_lt (by linarith) hν₀small
  have hRJ : R ≤ J :=
    (hR ▸ Real.rpow_le_rpow_of_exponent_le hJ1 (hν₀small.le.trans (by norm_num : (0.001 : ℝ) ≤ 1))).trans_eq
      (Real.rpow_one J)
  have hq0 : 0 ≤ p.q₀ := by
    obtain ⟨k, hk⟩ := hq0n
    rw [hk]
    exact Nat.cast_nonneg k
  have hblock : ∀ x y, matOpNorm (block G x y) ≤ R := by
    intro x y
    refine (hcr.2.2 x y).trans ?_
    rw [← hR]
    exact mul_le_of_le_one_right hR0.le
      (QD.Lib.ProfileBounds.profile_le_one ((le_max_right _ _).trans hCpr) hq0 hJ0.le _ _)
  have hinv : ∀ x, matOpNorm (matImPart (block G x x))⁻¹ ≤ R := by
    intro x
    have h := QD.Lib.CrudeMono.norm_inv_le_of_posSemidef_sub (inv_pos.2 hR0) (hR ▸ (hcr.2.1 x).1)
    rw [inv_inv] at h
    rwa [QD.Lib.BranchRegularity.matOpNorm_eq_norm]
  have hst : 1 - timeOf J = tauOf J := sub_sub_cancel 1 _
  have htrace : normInfInf (traceSolve S s G) < J ^ (0.001 : ℝ) := by
    unfold traceSolve
    rw [show 1 - s = tauOf J from hst]
    exact htr
  have hZ : ∀ z ∈ [z₁, conj z₂], 0 < z.im ∧ z.im ≤ 2 * J ^ (-10 : ℝ) ∧ ‖z - E‖ ≤ 2 * J ^ (-10 : ℝ) := by
    have h10 : δ ≤ J ^ (-10 : ℝ) := hδ399.trans (Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num))
    have key : ∀ E' : ℝ, |E' - E| ≤ δ → 0 < (⟨E', η⟩ : ℂ).im ∧ (⟨E', η⟩ : ℂ).im ≤ 2 * J ^ (-10 : ℝ) ∧
        ‖(⟨E', η⟩ : ℂ) - E‖ ≤ 2 * J ^ (-10 : ℝ) := by
      intro E' h
      have h100 : 0 ≤ J ^ (-10 : ℝ) := Real.rpow_nonneg hJ0.le _
      refine ⟨hpos, by change η ≤ _; linarith, ?_⟩
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      rw [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero, abs_of_pos hpos]
      linarith
    intro z hz
    rcases List.mem_pair.1 hz with rfl | rfl
    · rw [hz1']
      exact key E₁ hE1
    · rw [hz2', Complex.conj_conj]
      exact key E₂ hE2
  obtain ⟨gZ', hgZ', hclose, -⟩ := hpar J hJh hJ0.le hc0 hc12 hcube hcf hdeg hMpos hH hbr
    (fun x y => (hblock x y).trans_lt hRlt) (fun x => (hinv x).trans_lt hRlt) htrace hZ
  have hnear : ∀ z ∈ [z₁, conj z₂], ∀ x, ‖gZ z x - g x‖ ≤ J ^ (-7 : ℝ) := by
    intro z hz x
    have e : gZ' z = gZ z := QD.Lib.UpperUniqueHermitian.upperSolution_unique hMpos hH hcf0 hdeg hs0 hs1.le
      (hgZ' z hz).1 (hupZ z hz)
    exact e ▸ (hclose z hz).1 x
  have hn1x : ∀ x, ‖g₁ x - g x‖ ≤ J ^ (-7 : ℝ) := hg1 ▸ hnear _ hz1Z
  have hn2x : ∀ x, ‖g₂ x - g x‖ ≤ J ^ (-7 : ℝ) := hg2 ▸ hnear _ hz2Z
  have hgJ : ∀ x, ‖g x‖ ≤ J := by
    intro x
    rw [hbr.2.1.2 x]
    exact (QD.Lib.BranchRegularity.norm_siteTrace_le hMpos G x).trans ((hblock x x).trans hRJ)
  -- the four transforms
  have hG2 : ∀ Q ⊆ cube a₀ n, IsBoxWithSidesAtLeast (ellOf J : ℝ) Q → rmsDeviation Q g (mscBoundary E) ≤ a :=
    fun Q hQ hQb => (hReg.2.1 Q hQ hQb).1
  have had : a / (√(4 - A ^ 2) / 2) ≤ 1 / 14 :=
    ((div_le_div_of_nonneg_right ha hv0.le).trans hsm45).trans (by norm_num)
  obtain ⟨ι, αh, F⟩ := facts 𝒢 hJ hℓn hgrid hE hA2 hE1 hE2 hpos hηδ hδ399 hJA hz1' hz2' hG2 had hgJ hn1x hn2x hJK
  have hvpos : 0 < vStarReal E := by
    obtain ⟨h0, h1, -⟩ := QD.Lib.RealFactors.msc_im_lower hE hA2
    exact h0.trans_le h1
  have hT₀ : realT (cellAverage 𝒢) s E g = slidingTransform (cellAverage 𝒢) (massRatio g (vStarReal E)) :=
    QD.Lib.RealSliding.realT_eq_slidingTransform_of_pos _ hs1 hvpos g
  -- the real grid form
  have hS : IsWalk S := isWalk_walkMatrix cf hcf0 hdeg
  obtain ⟨-, -, -, -, -, hL, -⟩ := QD.Lib.Walk.walkMatrix_facts (Λ := Λ) hcf0 hdeg
  have hΦ : RangeForm (phi J S) CR J := by
    have hfl : IsEnergyFloor S (phi J S) J (1 / 2) := QD.Lib.PhiEnergy.isEnergyFloor_phi hS hL hJ0
    have hr := fun Z => hRange n Λ hcube cf hcf hdeg (phi J S) J hJ0 hfl J Z le_rfl
    have hJJ : CR * (J / J) = CR := by rw [div_self hJ0.ne', mul_one]
    refine ⟨phi_posSemidef hS J, QD.Lib.PhiEnergy.formLen_phi_le hS J, formLen_phi_star hS J,
      fun Z hZr hZ1 f g' => ?_, fun Z hZr hZ1 hZs => ?_⟩
    · have h := (hr Z hZr hZ1).1 f g'
      rw [hJJ, QD.Lib.BranchRegularity.matOpNorm_eq_norm] at h
      exact h
    · have h := (hr Z hZr hZ1).2 hZs
      rw [div_self hJ0.ne', one_pow, mul_one, QD.Lib.BranchRegularity.matOpNorm_eq_norm] at h
      exact h
  have hbox : IsBox Λ := QD.Lib.CubeBox.isBox_of_isCubeOfSide hcube hn1
  have hGU : IsUnit (1 + ((tauOf J : ℝ) : ℂ) • (twoRes G Gᴴ * (1 - cplx S))) := hReg.2.2.1
  have hrel := hReg.2.2.2.1
  have hT01 : matOpNorm (realT (cellAverage 𝒢) s E g - 1) ≤ a / (√(4 - A ^ 2) / 2) := by
    rw [QD.Lib.BranchRegularity.matOpNorm_eq_norm]
    refine QD.Lib.RealFactors.norm_realT_sub_one_le 𝒢 hs1 hE hA2 ha0 fun Q hQ => ?_
    have hℓ0 : 0 < ellOf J := Nat.ceil_pos.2 (Real.rpow_pos_of_pos hJ0 _)
    exact hG2 Q (𝒢.le hQ) (QD.Lib.GridBoxCells.isBoxWithSidesAtLeast_of_mem_parts hℓ0 hgrid hQ)
  have hC0 : ∀ f w : Λ → ℂ, ‖star f ⬝ᵥ (realC S (cellAverage 𝒢) s E g G *ᵥ w)‖ ≤
      3 / 2 * formLen (phi J S) f * formLen (phi J S) w := by
    have hvE0 : 0 < √(4 - E ^ 2) / 2 := by
      have h := hvpos
      rwa [vStarReal, QD.Lib.BranchRegularity.mscBoundary_im] at h
    have hsmall : (relNorm (realU S (cellAverage 𝒢) s E g)
        (realC S (cellAverage 𝒢) s E g G - realU S (cellAverage 𝒢) s E g)).toReal +
          matOpNorm (realT (cellAverage 𝒢) s E g - 1) ≤ 1 / 14 := by
      have h1 := ENNReal.toReal_le_of_le_ofReal he0 hrel
      have h2 : a / (√(4 - A ^ 2) / 2) ≤ 1 / 28 := (div_le_div_of_nonneg_right ha hv0.le).trans hsm45
      have h3 : e ≤ 1 / 28 := he.trans hsm41
      linarith
    have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hrel
    obtain ⟨-, -, hform, -⟩ := realForms_facts hVar hc0 hc12 hbox hcf hdeg hJ0 hH hvE0 hbr 𝒢 (ε := 1 / 14)
      (by norm_num) le_rfl hGU hsmall hfin
    intro f w
    have e1 : realC S (cellAverage 𝒢) s E g G = phi J S + (realC S (cellAverage 𝒢) s E g G - phi J S) := by
      rw [add_sub_cancel]
    rw [e1, Matrix.add_mulVec, dotProduct_add]
    refine (norm_add_le _ _).trans ((add_le_add (QD.Lib.DirichletForms.norm_form_le_of_posSemidef
      (phi_posSemidef hS J) f w) (hform f w)).trans_eq ?_)
    ring
  have hC0' : realC S (cellAverage 𝒢) s E g G =
      comparisonC (slidingTransform (cellAverage 𝒢) (massRatio g (vStarReal E))) (transfer S τ (twoRes G Gᴴ)) := by
    rw [realC, hT₀, show 1 - s = τ from hst]
  rw [hC0'] at hC0
  have hτ' : energyForm S (tauOf J) 0 = phi J S := energyForm_eq_phi hS hJ0
  obtain ⟨hXu, hG6rel⟩ := hG6
  change IsUnit (1 + (τ : ℂ) • (X * (1 - cplx S))) at hXu
  have hρ0 : 0 ≤ CG * J ^ (-4 : ℝ) := mul_nonneg hCG (Real.rpow_nonneg hJ0.le _)
  have hR6 := norm_form_le_of_relNorm_le hρ0 (show relNorm (phi J S)
      (comparisonC (transformT (cellAverage 𝒢) τ (specGap z₁ z₂) (vStarPair (scStieltjes z₁) (scStieltjes z₂))
          (traceGap g₁ (fun x => conj (g₂ x)))) (transfer S τ X) -
        alphaTau τ (specGap z₁ z₂) (vStarPair (scStieltjes z₁) (scStieltjes z₂)) • Matrix.diagonal
          ((transformT (cellAverage 𝒢) τ (specGap z₁ z₂) (vStarPair (scStieltjes z₁) (scStieltjes z₂))
            (traceGap g₁ (fun x => conj (g₂ x))))ᵀ *ᵥ fun _ => 1) -
        comparisonC (slidingTransform (cellAverage 𝒢) (massRatio g (vStarReal E))) (transfer S τ (twoRes G Gᴴ))) ≤
      ENNReal.ofReal (CG * J ^ (-4 : ℝ)) from by
    rw [← hC0', ← hτ']
    have h := hG6rel
    rw [pairT, show 1 - timeOf J = τ from hst] at h
    exact h)
  -- the change of variables
  have h8 : 2 * (4 * (ellOf J : ℝ)) ≤ J := by linarith
  have h4J : 4 * (ellOf J : ℝ) ≤ J := by
    have : (0 : ℝ) ≤ ellOf J := Nat.cast_nonneg _
    linarith
  have halpha : alphaTau τ (specGap z₁ z₂) (vStarPair (scStieltjes z₁) (scStieltjes z₂)) = αh := F.alphaHat_eq.symm
  refine ⟨hXu, hGU, ?_, ?_⟩
  · refine F.first.trans ?_
    have h75 : J ^ (-7 : ℝ) ≤ J ^ (-5 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
    rw [← hK]
    refine mul_le_mul ?_ h75 (Real.rpow_nonneg hJ0.le _) ?_
    all_goals
      have t1 : 0 ≤ CG * (2 + CR * 6) ^ 2 := mul_nonneg hCG (sq_nonneg _)
      have t2 : 0 ≤ 72 * K * (1 + 2 * CR) * (2 + CR * 6) := by
        have := hCR.le
        positivity
      have t3 : 0 ≤ 108 * CR / floorOf A := div_nonneg (by linarith) hκ.le
      linarith
  · rw [halpha] at hR6
    have hmain := change_bound hCR.le hJ0.le hΦ (T' := T') (T := T) (F := transfer S τ X)
      (F₀ := transfer S τ (twoRes G Gᴴ)) F.alpha F.unit F.unit0 F.row F.row0 h8 h4J hρ0
      (by norm_num : (0 : ℝ) ≤ 3 / 2) F.range F.range0 F.norm F.norm0 F.diff F.iota_sub F.iota F.alphaHat F.mass F.mass'
      hR6 hC0
    rw [hτ']
    refine hmain.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← hK]
    have h43 : J ^ (-4 : ℝ) ≤ J ^ (-3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
    have h73 : J ^ (-7 : ℝ) ≤ J ^ (-3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
    have h30 : 0 ≤ J ^ (-3 : ℝ) := Real.rpow_nonneg hJ0.le _
    have e1 : CG * J ^ (-4 : ℝ) * (2 + CR * (4 + 2)) ^ 2 ≤ CG * (2 + CR * 6) ^ 2 * J ^ (-3 : ℝ) := by
      have e : CG * J ^ (-4 : ℝ) * (2 + CR * (4 + 2)) ^ 2 = CG * (2 + CR * 6) ^ 2 * J ^ (-4 : ℝ) := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_left h43 (mul_nonneg hCG (sq_nonneg _))
    have e2 : 2 * (3 / 2 * ((1 + 2 * CR) * (24 * K * J ^ (-7 : ℝ))) * (2 + CR * (4 + 2))) ≤
        72 * K * (1 + 2 * CR) * (2 + CR * 6) * J ^ (-3 : ℝ) := by
      have e : 2 * (3 / 2 * ((1 + 2 * CR) * (24 * K * J ^ (-7 : ℝ))) * (2 + CR * (4 + 2))) =
          72 * K * (1 + 2 * CR) * (2 + CR * 6) * J ^ (-7 : ℝ) := by ring
      rw [e]
      refine mul_le_mul_of_nonneg_left h73 ?_
      have := hCR.le
      positivity
    have e3 : 2 / floorOf A * J ^ (-3 : ℝ) * (CR * (4 * 3 * 4 + 2 * 3)) = 108 * CR / floorOf A * J ^ (-3 : ℝ) := by
      ring
    have e4 : 0 ≤ 16 * K * J ^ (-3 : ℝ) := mul_nonneg (mul_nonneg (by norm_num) hK0) h30
    rw [hC, e3, add_mul, add_mul, add_mul]
    linarith

end QD.M12Averages
