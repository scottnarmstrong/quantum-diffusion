module

public import QD.Statements.M10.PCut
public import QD.Proofs.PLimit.Limit
public import QD.Lib.LatticeSupport
public import QD.Lib.LatticeSelfAdjoint

/-!
# Proposition 17.2: two energies, Hölder continuity, two ratios, and the mass

(17.7); the Hölder exponent `min(c/(801 B), 1/801)`; two ratios `B`, `B'` give the
same limit on the common bulk interval; `ρ_M = 𝔼Tr[Im G]_00(E+i0)/(M v_*)` and `|ρ_J - ρ_M| ≤ C J^{-1/4}` from Lemma 17.5.
-/

@[expose] public section

open MeasureTheory Filter Topology UnboundedSpectral
open scoped Matrix ContDiff NNReal ENNReal

namespace QD.PLimit

variable {cstar v₀ lo hi R CR Cr c Cd Cr' c' Cd' B B' K E E' : ℝ} {M : ℕ} {μ : Measure Cond}
  {f₀ : EuclideanSpace ℝ (Fin 3) → ℝ} {aM aM' : Matrix (Fin 3) (Fin 3) ℝ} {ρM ρM' : ℝ}

/-- `v_*` is Lipschitz on the bulk: `|v_*(E) - v_*(E')| ≤ |E - E'| / v₀`. -/
lemma abs_vStarReal_sub_le (hv₀ : 0 < v₀) (hE : |E| ≤ 2) (hE' : |E'| ≤ 2) (h : v₀ ≤ vStarReal E)
    (h' : v₀ ≤ vStarReal E') : |vStarReal E - vStarReal E'| ≤ |E - E'| / v₀ := by
  have hv : ∀ x : ℝ, vStarReal x = √(4 - x ^ 2) / 2 := by
    intro x
    simp [vStarReal, mscBoundary]
    ring
  have hsq : ∀ x : ℝ, |x| ≤ 2 → vStarReal x ^ 2 = (4 - x ^ 2) / 4 := by
    intro x hx
    have h4 : x ^ 2 ≤ 4 := by
      have := pow_le_pow_left₀ (abs_nonneg x) hx 2
      rw [sq_abs] at this
      linarith
    rw [hv, div_pow, Real.sq_sqrt (by linarith)]
    norm_num
  have e : (vStarReal E - vStarReal E') * (vStarReal E + vStarReal E') = (E' - E) * (E' + E) / 4 := by
    have := hsq E hE
    have := hsq E' hE'
    linear_combination hsq E hE - hsq E' hE'
  have hs : 2 * v₀ ≤ vStarReal E + vStarReal E' := by linarith
  have h4 : |E' + E| ≤ 4 := (abs_add_le _ _).trans (by linarith)
  have h1 : |vStarReal E - vStarReal E'| * (2 * v₀) ≤ |E - E'| := by
    refine (mul_le_mul_of_nonneg_left hs (abs_nonneg _)).trans ?_
    have e2 : |vStarReal E - vStarReal E'| * (vStarReal E + vStarReal E') = |E - E'| * |E' + E| / 4 := by
      rw [← abs_of_nonneg (show 0 ≤ vStarReal E + vStarReal E' by linarith), ← abs_mul, e, abs_div, abs_mul,
        abs_sub_comm, abs_of_pos (four_pos : (0 : ℝ) < 4)]
    rw [e2, div_le_iff₀ four_pos]
    exact mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
  rw [le_div_iff₀ hv₀]
  have h0 : 0 ≤ |vStarReal E - vStarReal E'| * v₀ := mul_nonneg (abs_nonneg _) hv₀.le
  linarith

/-- The rate of the limit along every choice of upper solutions. -/
def Rate (μ : Measure Cond) (M : ℕ) (B E C c : ℝ) (aM : Matrix (Fin 3) (Fin 3) ℝ) (ρM : ℝ) : Prop :=
  ∀ (j : ℕ) (sol : UpperSolMap M) (A : Matrix (Fin 3) (Fin 3) ℝ),
    IsUpperSolutionChoice (timeOf (lengthJ M B j)) (auxParam E (lengthJ M B j)) sol →
    IsCoeffMatrixJ (inputLaw μ) sol E (lengthJ M B j) A →
    matOpNorm (A - aM) + |massJ (inputLaw μ) sol E (lengthJ M B j) - ρM| ≤ C * lengthJ M B j ^ (-c)

/-- **(17.7)**. -/
lemma energy [IsProbabilityMeasure μ] (hDX : QD.DX1Claim.Stmt) (F : Facts cstar lo hi f₀ R μ M B Cr c Cd)
    (hrec : Rec cstar v₀ f₀ R CR) (hf : ContDiff ℝ ∞ f₀) (hs : tsupport f₀ ⊆ Metric.closedBall 0 1) (hCR : 0 ≤ CR)
    (hCr : 0 ≤ Cr) (hCd : 0 ≤ Cd) (hc0 : 0 ≤ cstar) (hv₀ : 0 < v₀) (hK0 : 0 ≤ K)
    (hK : ∀ (ξ : EuclideanSpace ℝ (Fin 3)) (r : ℝ), 1 ≤ r → ∀ Λ : Finset Site,
      ∑ x : Λ, ‖sampleScaled r (wavePacket f₀ ξ R) x.1‖ ^ 2 ≤ K * r ^ 3)
    (hv : ∀ x ∈ Set.Icc lo hi, v₀ ≤ vStarReal x ∧ vStarReal x ≤ 1) (hlo : -2 < lo) (hhi : hi < 2)
    (hE : E ∈ Set.Icc lo hi) (hE' : E' ∈ Set.Icc lo hi)
    (hr : Rate μ M B E (3 * (CR * (2 * Cr))) c aM ρM) (hr' : Rate μ M B E' (3 * (CR * (2 * Cr))) c aM' ρM') (j : ℕ) :
    matOpNorm (aM - aM') + |ρM - ρM'| ≤
      (7 * (CR * (2 * Cr)) + CR * (2 * K + 2 * weight f₀ / v₀)) *
        (lengthJ M B j ^ (-c) + lengthJ M B j ^ (800 : ℝ) * |E - E'|) := by
  have hB := F.two_le_B
  have hJ := two_le_lengthJ hB F.two_le j
  have hJ1 : 1 ≤ lengthJ M B j := one_le_two.trans hJ
  have hJ0 : 0 < lengthJ M B j := two_pos.trans_le hJ
  set J := lengthJ M B j with hJd
  set sol := solAt M (timeOf J) (auxParam E J) with hsold
  set sol' := solAt M (timeOf J) (auxParam E' J) with hsold'
  have hsol : IsUpperSolutionChoice (timeOf J) (auxParam E J) sol := isUpperSolutionChoice_solAt _ _ _
  have hsol' : IsUpperSolutionChoice (timeOf J) (auxParam E' J) sol' := isUpperSolutionChoice_solAt _ _ _
  obtain ⟨A, hA⟩ := (F.range E hE j sol hsol).1
  obtain ⟨A', hA'⟩ := (F.range E' hE' j sol' hsol').1
  have hR1 := (F.range E hE j sol hsol).2 A hA
  have hR2 := (F.range E' hE' j sol' hsol').2 A' hA'
  have h1 := hr j sol A hsol hA
  have h2 := hr' j sol' A' hsol' hA'
  rw [← hJd] at h1 h2 hR1 hR2
  set ρ := massJ (inputLaw μ) sol E J
  set ρ' := massJ (inputLaw μ) sol' E' J
  have hvE := hv E hE
  have hvE' := hv E' hE'
  have hvp : 0 < vStarReal E := hv₀.trans_le hvE.1
  have hvp' : 0 < vStarReal E' := hv₀.trans_le hvE'.1
  have hle : J ^ (200 : ℝ) ≤ J ^ (200 * B) := Real.rpow_le_rpow_of_exponent_le hJ1 (by linarith)
  have h800 : (J ^ (200 : ℝ)) ^ 4 = J ^ (800 : ℝ) := by
    rw [← Real.rpow_mul_natCast hJ0.le]
    norm_num
  have h8 : 1 ≤ J ^ (800 : ℝ) := Real.one_le_rpow hJ1 (by norm_num)
  have habs : ∀ x ∈ Set.Icc lo hi, |x| ≤ 2 := fun x hx =>
    abs_le.2 ⟨(hlo.trans_le hx.1).le, (hx.2.trans_lt hhi).le⟩
  have hΔv := abs_vStarReal_sub_le hv₀ (habs E hE) (habs E' hE') hvE.1 hvE'.1
  have hw := weight_nonneg f₀
  set ε : ℝ := 2 * Cr * J ^ (-c) + (2 * K + 2 * weight f₀ / v₀) * (J ^ (800 : ℝ) * |E - E'|) with hε
  have hclose : ∀ k : Fin 7, |packetAverage (vStarReal E) f₀ R ρ A (packetFrequency k) -
      packetAverage (vStarReal E) f₀ R ρ' A' (packetFrequency k)| ≤ ε := by
    intro k
    have h3 := packet_close hDX F F hCd hCd hc0 hK hE hE' hvp hvp' (r := J ^ (200 : ℝ)) le_rfl hle le_rfl hle
      hsol hsol' hA hA' k
    rw [← hJd, h800] at h3
    have hi := (hrec _ hvE.1 hvE.2 ρ' ρ' A' A' hR2 hR2).1 k
    have hi' := (hrec _ hvE'.1 hvE'.2 ρ' ρ' A' A' hR2 hR2).1 k
    have h4 := abs_packetAverage_sub_le hf hs hvp' hvp (pos_of_range hR2) (quad_nonneg_of_range hc0 hR2)
      (packetFrequency k) hi' hi
    have h5 : ρ' * |vStarReal E' - vStarReal E| * weight f₀ ≤
        2 * weight f₀ / v₀ * (J ^ (800 : ℝ) * |E - E'|) := by
      rw [abs_sub_comm]
      refine (mul_le_mul_of_nonneg_right (mul_le_mul hR2.2.1 hΔv (abs_nonneg _) zero_le_two) hw).trans ?_
      have e : 2 * (|E - E'| / v₀) * weight f₀ = 2 * weight f₀ / v₀ * |E - E'| := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (abs_nonneg _) h8)
        (div_nonneg (mul_nonneg zero_le_two hw) hv₀.le)
    have h6 := abs_sub_le (packetAverage (vStarReal E) f₀ R ρ A (packetFrequency k))
      (packetAverage (vStarReal E') f₀ R ρ' A' (packetFrequency k))
      (packetAverage (vStarReal E) f₀ R ρ' A' (packetFrequency k))
    have e2 : 2 * K * J ^ (800 : ℝ) * |E - E'| = 2 * K * (J ^ (800 : ℝ) * |E - E'|) := by ring
    rw [hε, add_mul]
    linarith only [h3, h4, h5, h6, e2]
  have h7 := hrec.le hCR hvE.1 hvE.2 hR1 hR2 hclose
  have h9 := matOpNorm_triangle aM A aM'
  have h10 := matOpNorm_triangle A A' aM'
  have h11 := abs_sub_le ρM ρ ρM'
  have h12 := abs_sub_le ρ ρ' ρM'
  rw [matOpNorm_sub_comm aM A, abs_sub_comm ρM ρ] at *
  have hJc : 0 ≤ J ^ (-c) := Real.rpow_nonneg hJ0.le _
  have hD : 0 ≤ J ^ (800 : ℝ) * |E - E'| := mul_nonneg (zero_le_one.trans h8) (abs_nonneg _)
  have hCc : 0 ≤ CR * (2 * Cr) := mul_nonneg hCR (mul_nonneg zero_le_two hCr)
  have hk : 0 ≤ CR * (2 * K + 2 * weight f₀ / v₀) :=
    mul_nonneg hCR (add_nonneg (mul_nonneg zero_le_two hK0) (div_nonneg (mul_nonneg zero_le_two hw) hv₀.le))
  have e3 : CR * ε = CR * (2 * Cr) * J ^ (-c) + CR * (2 * K + 2 * weight f₀ / v₀) * (J ^ (800 : ℝ) * |E - E'|) := by
    rw [hε]
    ring
  have h13 := mul_nonneg hCc hD
  have h14 := mul_nonneg hk hJc
  linarith only [h1, h2, h7, h9, h10, h11, h12, e3, h13, h14]

/-- **Hölder continuity from the estimates at all scales** (proof of Proposition 17.2). -/
lemma exists_holder (hB : 2 ≤ B) (h0 : 2 ≤ lengthJ M B 0) (hc : 0 < c) {Ke M₁ : ℝ} (hKe : 0 ≤ Ke) (hM₁ : 0 ≤ M₁) :
    ∃ Kh : ℝ, ∀ D d : ℝ, 0 ≤ d → D ≤ M₁ →
      (∀ j : ℕ, D ≤ Ke * (lengthJ M B j ^ (-c) + lengthJ M B j ^ (800 : ℝ) * d)) →
      D ≤ Kh * d ^ min (c / (801 * B)) (1 / 801) := by
  set α := min (c / (801 * B)) (1 / 801) with hα
  have hB0 : 0 < B := two_pos.trans_le hB
  have hα0 : 0 < α := lt_min (div_pos hc (by positivity)) (by norm_num)
  set J0 := lengthJ M B 0 with hJ0d
  have hJ00 : 0 < J0 := two_pos.trans_le h0
  set t0 : ℝ := J0 ^ (-801 : ℝ) with ht0
  have ht00 : 0 < t0 := Real.rpow_pos_of_pos hJ00 _
  refine ⟨2 * Ke + M₁ / t0 ^ α, fun D d hd hDM hD => ?_⟩
  have htp : 0 < t0 ^ α := Real.rpow_pos_of_pos ht00 _
  have hdα : 0 ≤ d ^ α := Real.rpow_nonneg hd _
  have hK1 : 0 ≤ M₁ / t0 ^ α := div_nonneg hM₁ htp.le
  rcases hd.eq_or_lt with h | hd0
  · have hlim : Tendsto (fun j => Ke * lengthJ M B j ^ (-c)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_lengthJ_rpow_neg hB h0 hc).const_mul Ke
    have : D ≤ 0 := ge_of_tendsto' hlim fun j => by simpa only [← h, mul_zero, add_zero] using hD j
    exact this.trans (mul_nonneg (add_nonneg (mul_nonneg zero_le_two hKe) hK1) hdα)
  rcases le_or_gt d t0 with hsmall | hbig
  swap
  · refine hDM.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (mul_nonneg zero_le_two hKe)) hdα))
    rw [div_mul_eq_mul_div, le_div_iff₀ htp]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht00.le hbig.le hα0.le) hM₁
  set t : ℝ := d ^ (-(1 / 801) : ℝ) with ht
  have hJt : J0 ≤ t := by
    have e : t0 ^ (-(1 / 801) : ℝ) = J0 := by
      rw [ht0, ← Real.rpow_mul hJ00.le]
      norm_num
    rw [← e]
    exact Real.rpow_le_rpow_of_nonpos hd0 hsmall (by norm_num)
  obtain ⟨j, hj1, hj2⟩ := exists_lengthJ_bracket hB h0 hJt
  have hJ := two_le_lengthJ hB h0 j
  have hJp : 0 < lengthJ M B j := two_pos.trans_le hJ
  have hd1 : d ≤ 1 :=
    hsmall.trans (Real.rpow_le_one_of_one_le_of_nonpos (one_le_two.trans h0) (by norm_num))
  have htp0 : 0 < t := Real.rpow_pos_of_pos hd0 _
  have h1 : lengthJ M B j ^ (-c) ≤ d ^ α := by
    have e : (lengthJ M B j ^ B) ^ (-(c / B)) = lengthJ M B j ^ (-c) := by
      rw [← Real.rpow_mul hJp.le]
      congr 1
      field_simp
    have h2 : (lengthJ M B j ^ B) ^ (-(c / B)) ≤ t ^ (-(c / B)) :=
      Real.rpow_le_rpow_of_nonpos htp0 hj2.le (neg_nonpos.2 (div_nonneg hc.le hB0.le))
    have e2 : t ^ (-(c / B)) = d ^ (c / (801 * B)) := by
      rw [ht, ← Real.rpow_mul hd]
      congr 1
      field_simp
    rw [e, e2] at h2
    exact h2.trans (Real.rpow_le_rpow_of_exponent_ge hd0 hd1 (min_le_left _ _))
  have h2 : lengthJ M B j ^ (800 : ℝ) * d ≤ d ^ α := by
    have h3 : lengthJ M B j ^ (800 : ℝ) ≤ t ^ (800 : ℝ) := Real.rpow_le_rpow hJp.le hj1 (by norm_num)
    have e : t ^ (800 : ℝ) * d = d ^ (1 / 801 : ℝ) := by
      rw [ht, ← Real.rpow_mul hd, ← Real.rpow_add_one hd0.ne']
      norm_num
    exact (mul_le_mul_of_nonneg_right h3 hd).trans (e.le.trans
      (Real.rpow_le_rpow_of_exponent_ge hd0 hd1 (min_le_right _ _)))
  refine (hD j).trans ((mul_le_mul_of_nonneg_left (add_le_add h1 h2) hKe).trans ?_)
  have h4 := mul_nonneg hK1 hdα
  rw [add_mul]
  linarith

/-- **Two ratios give the same limit** (proof of Proposition 17.2). -/
lemma limit_eq_limit [IsProbabilityMeasure μ] (hDX : QD.DX1Claim.Stmt) (F : Facts cstar lo hi f₀ R μ M B Cr c Cd)
    (F' : Facts cstar lo hi f₀ R μ M B' Cr' c' Cd') (hrec : Rec cstar v₀ f₀ R CR) (hCR : 0 ≤ CR)
    (hc : 0 < c) (hc' : 0 < c') (hCd : 0 ≤ Cd) (hCd' : 0 ≤ Cd') (hCr' : 0 ≤ Cr') (hc0 : 0 ≤ cstar)
    (hK : ∀ (ξ : EuclideanSpace ℝ (Fin 3)) (r : ℝ), 1 ≤ r → ∀ Λ : Finset Site,
      ∑ x : Λ, ‖sampleScaled r (wavePacket f₀ ξ R) x.1‖ ^ 2 ≤ K * r ^ 3)
    (hE : E ∈ Set.Icc lo hi) (hv : 0 < vStarReal E) (hv0 : v₀ ≤ vStarReal E) (hv1 : vStarReal E ≤ 1) {C C' : ℝ}
    (hC' : 0 ≤ C') (hr : Rate μ M B E C c aM ρM) (hr' : Rate μ M B' E C' c' aM' ρM') : aM = aM' ∧ ρM = ρM' := by
  have hB := F.two_le_B
  have hB' := F'.two_le_B
  have hB'0 : 0 < B' := two_pos.trans_le hB'
  have h00 : lengthJ M B' 0 = lengthJ M B 0 := rfl
  have hbr : ∀ n, ∃ k, lengthJ M B' k ≤ lengthJ M B n ∧ lengthJ M B n < lengthJ M B' k ^ B' := fun n =>
    exists_lengthJ_bracket hB' F'.two_le (h00 ▸ lengthJ_zero_le' hB n)
  choose k hk1 hk2 using hbr
  have hbound : ∀ n, matOpNorm (aM - aM') + |ρM - ρM'| ≤
      C * lengthJ M B n ^ (-c) + CR * (Cr * lengthJ M B n ^ (-c) + Cr' * lengthJ M B n ^ (-(c' / B'))) +
        C' * lengthJ M B n ^ (-(c' / B')) := by
    intro n
    have hJ := two_le_lengthJ hB F.two_le n
    have hJ1 : 1 ≤ lengthJ M B n := one_le_two.trans hJ
    have hJ0 : 0 < lengthJ M B n := two_pos.trans_le hJ
    have hI := two_le_lengthJ hB' F'.two_le (k n)
    have hI0 : 0 < lengthJ M B' (k n) := two_pos.trans_le hI
    have hdec : lengthJ M B' (k n) ^ (-c') ≤ lengthJ M B n ^ (-(c' / B')) := by
      have e : (lengthJ M B' (k n) ^ B') ^ (-(c' / B')) = lengthJ M B' (k n) ^ (-c') := by
        rw [← Real.rpow_mul hI0.le]
        congr 1
        field_simp
      rw [← e]
      exact Real.rpow_le_rpow_of_nonpos hJ0 (hk2 n).le (neg_nonpos.2 (div_nonneg hc'.le hB'0.le))
    have hle : lengthJ M B n ^ (200 : ℝ) ≤ lengthJ M B n ^ (200 * B) :=
      Real.rpow_le_rpow_of_exponent_le hJ1 (by linarith)
    have h1' : lengthJ M B' (k n) ^ (200 : ℝ) ≤ lengthJ M B n ^ (200 : ℝ) :=
      Real.rpow_le_rpow hI0.le (hk1 n) (by norm_num)
    have h2' : lengthJ M B n ^ (200 : ℝ) ≤ lengthJ M B' (k n) ^ (200 * B') := by
      rw [mul_comm, Real.rpow_mul hI0.le]
      exact Real.rpow_le_rpow hJ0.le (hk2 n).le (by norm_num)
    set sol := solAt M (timeOf (lengthJ M B n)) (auxParam E (lengthJ M B n))
    set sol' := solAt M (timeOf (lengthJ M B' (k n))) (auxParam E (lengthJ M B' (k n)))
    have hsol : IsUpperSolutionChoice (timeOf (lengthJ M B n)) (auxParam E (lengthJ M B n)) sol :=
      isUpperSolutionChoice_solAt _ _ _
    have hsol' : IsUpperSolutionChoice (timeOf (lengthJ M B' (k n))) (auxParam E (lengthJ M B' (k n))) sol' :=
      isUpperSolutionChoice_solAt _ _ _
    obtain ⟨A, hA⟩ := (F.range E hE n sol hsol).1
    obtain ⟨A', hA'⟩ := (F'.range E hE (k n) sol' hsol').1
    have hR1 := (F.range E hE n sol hsol).2 A hA
    have hR2 := (F'.range E hE (k n) sol' hsol').2 A' hA'
    have h1 := hr n sol A hsol hA
    have h2 := hr' (k n) sol' A' hsol' hA'
    have h7 := hrec.le hCR hv0 hv1 hR1 hR2 (ε := Cr * lengthJ M B n ^ (-c) + Cr' * lengthJ M B n ^ (-(c' / B')))
      fun i => by
        have h3 := packet_close hDX F F' hCd hCd' hc0 hK hE hE hv hv (r := lengthJ M B n ^ (200 : ℝ)) le_rfl hle
          h1' h2' hsol hsol' hA hA' i
        rw [sub_self, abs_zero, mul_zero, add_zero] at h3
        exact h3.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hdec hCr'))
    set ρ := massJ (inputLaw μ) sol E (lengthJ M B n)
    set ρ' := massJ (inputLaw μ) sol' E (lengthJ M B' (k n))
    have h9 := matOpNorm_triangle aM A aM'
    have h10 := matOpNorm_triangle A A' aM'
    have h11 := abs_sub_le ρM ρ ρM'
    have h12 := abs_sub_le ρ ρ' ρM'
    rw [matOpNorm_sub_comm aM A, abs_sub_comm ρM ρ] at *
    have h13 := h2.trans (mul_le_mul_of_nonneg_left hdec hC')
    linarith only [h1, h13, h7, h9, h10, h11, h12]
  have hlim : Tendsto (fun n => C * lengthJ M B n ^ (-c) +
      CR * (Cr * lengthJ M B n ^ (-c) + Cr' * lengthJ M B n ^ (-(c' / B'))) +
        C' * lengthJ M B n ^ (-(c' / B'))) atTop (𝓝 0) := by
    have h1 := tendsto_lengthJ_rpow_neg hB F.two_le hc
    have h2 := tendsto_lengthJ_rpow_neg hB F.two_le (div_pos hc' hB'0)
    simpa only [mul_zero, add_zero] using
      ((h1.const_mul C).add (((h1.const_mul Cr).add (h2.const_mul Cr')).const_mul CR)).add (h2.const_mul C')
  have h0 := ge_of_tendsto' hlim hbound
  have hn : 0 ≤ matOpNorm (aM - aM') := norm_nonneg _
  have ha := abs_nonneg (ρM - ρM')
  refine ⟨eq_of_matOpNorm_sub_le_zero (by linarith), ?_⟩
  exact sub_eq_zero.1 (abs_nonpos_iff.1 (by linarith))

/-- The limit of the coefficients is unique. -/
lemma isCoeffLimit_unique {a a' : Matrix (Fin 3) (Fin 3) ℝ} {ρ ρ' : ℝ} (h : IsCoeffLimit μ M B E a ρ)
    (h' : IsCoeffLimit μ M B E a' ρ') : a = a' ∧ ρ = ρ' := by
  set sol : ℕ → UpperSolMap M := fun j => solAt M (timeOf (lengthJ M B j)) (auxParam E (lengthJ M B j))
  have hsol : ∀ j, IsUpperSolutionChoice (timeOf (lengthJ M B j)) (auxParam E (lengthJ M B j)) (sol j) :=
    fun j => isUpperSolutionChoice_solAt _ _ _
  obtain ⟨hex, hl⟩ := h sol hsol
  choose A hA using hex
  obtain ⟨h1, h2⟩ := hl A hA
  obtain ⟨h3, h4⟩ := (h' sol hsol).2 A hA
  exact ⟨tendsto_nhds_unique h1 h3, tendsto_nhds_unique h2 h4⟩

/-- The entries of `G_00(E + iη)` have boundary values, for almost every conductance field and almost every `H`
(`BoundaryAsClaim`; essential self-adjointness from Proposition 15.1). -/
lemma ae_mem_boundarySet (hCut : QD.PCut.Stmt) (hc0 : 0 < cstar) (hc12 : cstar ≤ 1 / 12) (hM : 1 ≤ M)
    (hell : IsElliptic cstar μ)
    (hbd : ∀ cf : Cond, (∀ x j, cstar ≤ cf x j) → (∀ x, cf.degree x ≤ 1 / 2) →
      ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
        (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
        ∀ᵐ w ∂P, ∀ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, IsBorelCalculus (hamOp (latticeBM cf W 1 w)).closure Φ →
          ∃ B, IsBoundaryBlock Φ E 0 0 B) :
    ∀ᵐ cf ∂μ, ∀ᵐ h ∂(hamLaw M cf), h ∈ boundarySet M E := by
  obtain ⟨Ω, mΩ, P, ℱ, W, hW⟩ := QD.Lib.BrownianExists.exists_isBrownianFamily (LatticeDirection M)
  obtain ⟨C, c, -, -, CD, hcut⟩ := hCut
  filter_upwards [hell] with cf hcf
  have hsa := (hcut cstar hc0 hc12 cf hcf.1 hcf.2 M hM Ω mΩ P ℱ W hW).2.1
  have hWm : ∀ ι, Measurable (W ι 1) := fun ι => (hW.2.2.2.1 ι 1).mono (ℱ.le 1) le_rfl
  have hm : Measurable fun w => latticeBM cf W 1 w := by
    have e : (fun w => latticeBM cf W 1 w) = fun w => QD.Lib.LatticeNoise.noiseMatrix cf fun ι => W ι 1 w := rfl
    rw [e]
    exact (QD.Lib.LatticeNoise.measurable_noiseMatrix_right cf).comp (measurable_pi_iff.2 hWm)
  rw [QD.Lib.ResolventLimit.hamLaw_eq_map_latticeBM hW cf]
  refine (ae_map_iff hm.aemeasurable (measurableSet_boundarySet E)).2 ?_
  filter_upwards [hsa, hbd cf hcf.1 hcf.2 Ω mΩ P ℱ W hW] with w hw hB
  have hg : QD.Lib.ResolventLimit.Good (latticeBM cf W 1 w) :=
    QD.Lib.ResolventLimit.good_of_growth (fun a b => QD.Lib.LatticeSelfAdjoint.latticeBM_herm cf W 1 w a b)
      (fun a b hab => QD.Lib.LatticeSupport.latticeBM_eq_zero_of_notMem_starSites cf W 1 w hab) hw.2
  obtain ⟨Φ, hΦ⟩ := hg.exists_calculus
  obtain ⟨B, hB⟩ := hB Φ hΦ
  exact mem_boundarySet hg hΦ hB

end QD.PLimit
