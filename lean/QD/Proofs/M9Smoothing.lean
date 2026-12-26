module

public import QD.Statements.M9.M9Smoothing
public import QD.Statements.M1.M1Majorization
public import QD.Statements.M1.M1Variational
public import QD.Statements.M1.Stability
public import QD.Statements.M9.M9Energy
public import QD.Statements.M9.M9Locality
public import QD.Proofs.M9Smoothing.Conclude

/-!
# Lemma 14.12: the antisymmetric part of the continuation

Inputs: Lemma 5.7 (the continuation), Lemma 5.11 (the forms on the real
event), Lemma 14.11, Lemma 14.10(i) and Proposition 5.1 (the branch).

`Forms` has `Ψ`, the formula for the continued transfer and the transposition; `Replace` the estimate (14.17);
`Blocks` the partition into boxes; `Bound` the bound for `∑_Ω (Y - Y^{(Ω)})²`; `Variance`, `Trace`, `Moment` the variance
inequality for independent replacements and the trace moment; `Law` and `Event` the law of the coordinates, conjugation and
measurability; `Core` the matrix `Y`; `Numbers` the arithmetic; `Prob` the bad pairs and the tail of `‖Y‖`; `Det` the sizes
and the deterministic end; `Conclude` the probability of the exceptional set. This file chooses the constants and assembles.

The invariance of the event under conjugation and its initial estimate are not used: `Y` is supported on the coordinates whose
input and conjugated input both satisfy the real event, a set invariant under conjugation.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory QD.Lib.Smooth QD.Lib.CoordLaw QD.Lib.CubeBlocks
open scoped Matrix ComplexConjugate ComplexOrder NNReal ENNReal Matrix.Norms.L2Operator
open QD.Lib.Smooth hiding sq

namespace QD.M9Smoothing

/-- With no orbitals there is no positive branch. -/
lemma not_positiveBranch_of_zero {Λ : Finset (Fin 3 → ℤ)} [Nonempty Λ] {S : Matrix Λ Λ ℝ} {s E : ℝ}
    (H : Matrix (Λ × Fin 0) (Λ × Fin 0) ℂ) (g : Λ → ℂ) : ¬ IsPositiveBranch H S s E g := by
  intro h
  have hg : (fun y => (g y).im) = 0 := by
    funext y
    rw [h.2.1.2 y]
    simp [siteTrace]
  obtain ⟨x⟩ := (inferInstance : Nonempty Λ)
  have h2 := h.2.2.1 x
  rw [hg, mulVec_zero] at h2
  exact lt_irrefl _ h2

/-- The real event implies the bounds assumed by Lemma 14.10. -/
lemma real_bounds {Λ : Finset (Fin 3 → ℤ)} {M n : ℕ} {S : Matrix Λ Λ ℝ} {J E : ℝ} {𝒢 : Finpartition Λ}
    {Cpoly Cfac ε Cpoly' Cfac' : ℝ} {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : Λ → ℂ}
    (h : Real₀ S J E 𝒢 n Cpoly Cfac ε H g) (hn : 1 ≤ (n : ℝ)) (hJn : J ≤ n) (hJ3 : J ^ (3 : ℝ) ≤ n)
    (hp : Cpoly ≤ Cpoly') (hp1 : 1 ≤ Cpoly') (hc : Cfac ≤ Cfac') :
    M4.IsStabilityBranch H S (timeOf J) (E : ℂ) g ∧ matOpNorm H ≤ (n : ℝ) ^ Cpoly' ∧
      matOpNorm (shiftedResolvent H S (timeOf J) (E : ℂ) g) ≤ (n : ℝ) ^ Cpoly' ∧
      (∀ x, 0 < (g x).im ∧ ((g x).im)⁻¹ ≤ (n : ℝ) ^ Cpoly') ∧
      FactorBounds S (tauOf J) Cfac' (realT (cellAverage 𝒢) (timeOf J) E g)
        (twoRes (shiftedResolvent H S (timeOf J) (E : ℂ) g) (shiftedResolvent H S (timeOf J) (E : ℂ) g)ᴴ)
        (twoRes (shiftedResolvent H S (timeOf J) (E : ℂ) g) (shiftedResolvent H S (timeOf J) (E : ℂ) g)) ∧
      matOpNorm H ≤ J ∧ matOpNorm (shiftedResolvent H S (timeOf J) (E : ℂ) g) ≤ J ^ (3 : ℝ) := by
  obtain ⟨-, -, hbr, h1, h2, h3, ⟨⟨f1, f2, f3, f4⟩, f5, f6, f7⟩, -, -⟩ := h
  have hn1 : (n : ℝ) ≤ (n : ℝ) ^ Cpoly' := by
    have h := Real.rpow_le_rpow_of_exponent_le hn hp1
    rwa [Real.rpow_one] at h
  refine ⟨isStabilityBranch_of hbr, h1.trans (hJn.trans hn1), h2.trans (hJ3.trans hn1),
    fun x => ⟨(h3 x).1, (h3 x).2.trans (Real.rpow_le_rpow_of_exponent_le hn hp)⟩,
    ⟨⟨f1.trans hc, f2.trans hc, f3, f4.trans hc⟩, f5.trans hc, f6, f7.trans hc⟩, h1, h2⟩

/-- The bound `|τ/(Δ + τ v_*)| + |α_τ| ≤ C` at a real energy. -/
lemma alpha_bound {J E Eb C : ℝ} (hJ : 0 < J) (hE : |E| ≤ Eb) (hEb : Eb < 2) (hC : (√(4 - Eb ^ 2) / 2)⁻¹ ≤ C) :
    ‖((tauOf J : ℝ) : ℂ) / (specGap (E : ℂ) (conj (E : ℂ)) +
        (tauOf J : ℂ) * vStarPair (mscBoundary E) (conj (mscBoundary E)))‖ +
      ‖alphaTau (tauOf J) (specGap (E : ℂ) (conj (E : ℂ)))
        (vStarPair (mscBoundary E) (conj (mscBoundary E)))‖ ≤ C := by
  have hτ : (tauOf J : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]
    exact (Real.rpow_pos_of_pos hJ _).ne'
  have hΔ : specGap (E : ℂ) (conj (E : ℂ)) = 0 := by
    rw [specGap, Complex.conj_ofReal, sub_self, zero_div]
  have hv : vStarPair (mscBoundary E) (conj (mscBoundary E)) = ((√(4 - E ^ 2) / 2 : ℝ) : ℂ) := by
    have him : (mscBoundary E).im = √(4 - E ^ 2) / 2 := by
      simp [mscBoundary, Complex.add_im, Complex.mul_im, div_eq_inv_mul]
    rw [vStarPair, Complex.sub_conj, him]
    have : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    push_cast
    field_simp
  have hEb0 : 0 ≤ Eb := (abs_nonneg E).trans hE
  have hsq : E ^ 2 ≤ Eb ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hE 2
  have hv0 : 0 < √(4 - Eb ^ 2) / 2 := by
    refine div_pos (Real.sqrt_pos.2 ?_) two_pos
    nlinarith
  have hvv : √(4 - Eb ^ 2) / 2 ≤ √(4 - E ^ 2) / 2 :=
    div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) (by norm_num)
  rw [alphaTau, hΔ, zero_add, zero_div, norm_zero, add_zero, hv, div_mul_cancel_left₀ hτ, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (hv0.le.trans hvv)]
  exact (inv_anti₀ hv0 hvv).trans hC

theorem proof : QD.M1Majorization.Stmt → QD.M1Variational.Stmt → QD.M9Energy.Stmt → QD.M9Locality.Stmt →
    QD.Stability.Stmt → QD.M9Smoothing.Stmt := by
  intro hmaj hvar hen hloc hstab a b ha hab hb cstar hc0 hc12
  obtain ⟨Cpr₀, Cbulk₀, hloc1⟩ := hloc a b ha hab hb cstar hc0 hc12
  refine ⟨Cpr₀, Cbulk₀, fun Cpr Cbulk h1 h2 => ?_⟩
  obtain ⟨ν₀max, γloc, hν, hγloc, Cemp₀, qStar₀, m₀, hloc2⟩ := hloc1 Cpr Cbulk h1 h2
  obtain ⟨Eb, hEbdef⟩ : ∃ x : ℝ, x = (6 + max |a| |b|) / 4 := ⟨_, rfl⟩
  have hmax : max |a| |b| < 2 :=
    max_lt (abs_lt.2 ⟨ha, by linarith⟩) (abs_lt.2 ⟨by linarith, hb⟩)
  have hEb0 : 0 ≤ Eb := by
    have := (abs_nonneg a).trans (le_max_left |a| |b|)
    rw [hEbdef]
    linarith
  have hEb2 : Eb < 2 := by
    rw [hEbdef]
    linarith
  obtain ⟨γe, hγe, hen1⟩ := hen cstar hc0 hc12 Eb hEb0 hEb2
  refine ⟨ν₀max, min γloc (min γe 1), hν, lt_min hγloc (lt_min hγe one_pos), Cemp₀, qStar₀, m₀, ?_⟩
  intro p hp k1 k2 k3 k4 hν0 hγ2 Cemp hC1 hq1 hq2 hm Cgrid Cpoly Cfac b' hb' Dout
  obtain ⟨v0, hv0⟩ : ∃ x : ℝ, x = √(4 - Eb ^ 2) / 2 := ⟨_, rfl⟩
  obtain ⟨Cfac', hCfac'⟩ : ∃ x : ℝ, x = max Cfac v0⁻¹ := ⟨_, rfl⟩
  obtain ⟨Cpoly', hCpoly'⟩ : ∃ x : ℝ, x = max Cpoly 1 := ⟨_, rfl⟩
  obtain ⟨N₀, cN, Jl, hloc3⟩ := hloc2 p hp k1 k2 k3 k4 hν0 (hγ2.trans (min_le_left _ _)) Cemp hC1 hq1 hq2 hm Eb hEb0
    hEb2 Cgrid Cpoly' Cfac' 0 100
  obtain ⟨Cc, εe, Je, hεe, hen2⟩ := hen1 12 (by norm_num) Cgrid Cpoly Cfac b' hb'
  obtain ⟨γ, hγdef⟩ : ∃ x : ℝ, x = min γe 1 := ⟨_, rfl⟩
  have hγ0 : 0 < γ := by
    rw [hγdef]
    exact lt_min hγe one_pos
  have hγ1 : γ ≤ 1 := by
    rw [hγdef]
    exact min_le_right _ _
  have b'0 : 0 < b' := by linarith
  obtain ⟨q, hqodd, hq⟩ : ∃ q : ℕ, Odd q ∧ Dout + 4 < 5 * γ * q / (2 * b') := by
    obtain ⟨m, hm⟩ := exists_nat_gt ((Dout + 4) * (2 * b') / (5 * γ))
    refine ⟨2 * m + 1, odd_two_mul_add_one m, ?_⟩
    rw [div_lt_iff₀ (by positivity)] at hm
    rw [lt_div_iff₀ (by positivity)]
    have h0 : 0 ≤ 5 * γ * ((m : ℝ) + 1) := by positivity
    push_cast
    nlinarith only [hm, h0]
  have q0 : 0 < q := hqodd.pos
  obtain ⟨e0, he0⟩ : ∃ x : ℝ, x = max Cc 0 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ x : ℝ, x = 4 * (2 * (5 * 10 ^ 7) ^ 2 * e0 * (15 ^ 3 * (16 / cstar)) + 41472) := ⟨_, rfl⟩
  obtain ⟨A1, hA1⟩ : ∃ x : ℝ, x = (2 * (q : ℝ) ^ 2 * K) ^ q := ⟨_, rfl⟩
  obtain ⟨A2, hA2⟩ : ∃ x : ℝ, x = 2 * (q : ℝ) ^ 2 * (8 ^ (2 * q - 2) * 256) * 6 := ⟨_, rfl⟩
  have K0 : 0 ≤ K := by
    have : 0 ≤ e0 := by
      rw [he0]
      exact le_max_right _ _
    rw [hK]
    positivity
  have A10 : 0 ≤ A1 := by rw [hA1]; positivity
  have A20 : 0 ≤ A2 := by rw [hA2]; positivity
  refine ⟨7 + max 3 cN + q + |Dout|, min εe (1 / 14),
    max (max (max Je Jl) 2) (max ((5 : ℝ) ^ (4 / γ)) (A1 + A2 + 2)), lt_min hεe (by norm_num), ?_⟩
  intro D' hD' ε hε hεle μ0 hμ0 hμε Jm hJm Jp hJp n M hn1 hn2 hMJ hlog c hc hdeg Ω mΩ P ℱ W hW Λ _ hΛ 𝒢 h𝒢 E hE
    S s τ 𝒬 RealEv Ev hEv _ hprob
  replace hE : |E| ≤ Eb := by
    rw [hEbdef]
    exact hE
  -- sizes
  have hJe : Je ≤ Jm := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hJm
  have hJl : Jl ≤ Jm := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hJm
  have hJ2 : 2 ≤ Jm := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hJm
  have hJ5 : (5 : ℝ) ^ (4 / γ) ≤ Jm := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hJm
  have hJA : A1 + A2 + 2 ≤ Jm := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hJm
  have hz : Sizes Jm Jp n := sizes hJ2 hJp hn1
  have J1 := hz.J1
  have J0 : 0 < Jm := by linarith only [J1]
  have Jp1 := hz.Jp1
  have n1 := hz.n1
  have n0 : 0 < n := by exact_mod_cast lt_of_lt_of_le one_pos n1
  obtain ⟨a0, rfl⟩ := hΛ
  obtain ⟨hPm, -⟩ := id hW
  have hbox : IsBox (cube a0 n) := by
    refine ⟨fun i => a0 i + 1, fun i => a0 i + n, fun i => ?_, rfl⟩
    have : (1 : ℤ) ≤ n := by exact_mod_cast n0
    change a0 i + 1 ≤ a0 i + n
    omega
  rcases Nat.eq_zero_or_pos M with hM | hM
  · subst hM
    refine le_of_eq_of_le ?_ zero_le
    refine measure_mono_null (fun ω hω => ?_) measure_empty
    exact hω fun g hg => absurd hg (not_positiveBranch_of_zero _ _)
  -- the frame
  have hbp0 := hz.bp0
  have hbph := hz.bph
  have hε14 : ε ≤ 1 / 14 := hεle.trans (min_le_right _ _)
  have hE2 : E ^ 2 < 4 := by
    have h3 : |E| < 2 := lt_of_le_of_lt hE hEb2
    have h4 := pow_lt_pow_left₀ h3 (abs_nonneg _) (two_ne_zero)
    rw [sq_abs] at h4
    linarith only [h4]
  have hwalk : IsWalk (walkMatrix c (cube a0 n)) :=
    isWalk_walkMatrix c (fun x j => hc0.le.trans (hc x j)) hdeg
  have hrun : Run (walkMatrix c (cube a0 n)) M ⌈Jm ^ 10⌉₊ Jm E (smoothingRatio Jm Jp) ε cstar :=
    { ctx := ⟨hstab, ⟨cstar, hc0, hc12, hbox, c, hc, hdeg, rfl⟩, hM, J1⟩
      frame := ⟨hwalk, hc0, hc12.trans (by norm_num), fun q hq => walkMatrix_bond hc0.le hc hdeg hq, hbp0, hbph,
        by linarith only [hε14], hz.L0, hz.Ln⟩
      var := hvar
      energy := hE2
      eps0 := hε
      eps14 := hε14 }
  -- the energies (Lemma 14.11)
  have e00 : 0 ≤ e0 := by
    rw [he0]
    exact le_max_right _ _
  have henergy : Energy (walkMatrix c (cube a0 n)) M Jm E 𝒢 Cpoly Cfac ε (smoothingRatio Jm Jp)
      (e0 * Jp ^ (-(5 * γ))) := by
    intro H hg f w hf hw x
    have h := hen2 ε hε (hεle.trans (min_le_left _ _)) Jm hJe Jp hJp n M hn1 hn2 hMJ hlog c hc hdeg (cube a0 n)
      ⟨a0, rfl⟩ 𝒢 h𝒢 E hE H (gsel (walkMatrix c (cube a0 n)) Jm E H) hg f w hf hw.symm x
    have h3 : Cc ≤ e0 := by
      rw [he0]
      exact le_max_left _ _
    have h4 : Jp ^ (-5 * γe) ≤ Jp ^ (-(5 * γ)) := by
      refine Real.rpow_le_rpow_of_exponent_le Jp1 ?_
      have h5 : γ ≤ γe := by
        rw [hγdef]
        exact min_le_left _ _
      linarith only [h5]
    exact h.trans (mul_le_mul h3 h4 (Real.rpow_nonneg (by linarith only [Jp1]) _) e00)
  have := hW.1
  have hreal : P {ω | ¬ ∃ g, Real₀ (walkMatrix c (cube a0 n)) Jm E 𝒢 n Cpoly Cfac ε
        (coordMatrix (walkMatrix c (cube a0 n)) fun ι => W ι.toLattice (timeOf Jm).toNNReal ω) g} ≤
      ENNReal.ofReal ((n : ℝ) ^ (-D')) := by
    refine le_trans (measure_mono fun ω hω => ?_) hprob
    intro hev
    exact hω (hEv _ hev).1
  -- the locality of the replacements (Lemma 14.10)
  have hCp : Cpoly ≤ Cpoly' ∧ 1 ≤ Cpoly' := by
    rw [hCpoly']
    exact ⟨le_max_left _ _, le_max_right _ _⟩
  have hCf : Cfac ≤ Cfac' ∧ v0⁻¹ ≤ Cfac' := by
    rw [hCfac']
    exact ⟨le_max_left _ _, le_max_right _ _⟩
  have hbnd := fun (H : Matrix (cube a0 n × Fin M) (cube a0 n × Fin M) ℂ) (g : cube a0 n → ℂ)
      (hg : Real₀ (walkMatrix c (cube a0 n)) Jm E 𝒢 n Cpoly Cfac ε H g) =>
    real_bounds (Cpoly' := Cpoly') (Cfac' := Cfac') hg n1 hz.hJmn hz.hJ3 hCp.1 hCp.2 hCf.1
  have halpha := alpha_bound (C := Cfac') J0 hE hEb2 (hv0 ▸ hCf.2)
  have hL3 := hloc3 D' Jm hJl n M (by
      have e : Jm ^ (80 : ℝ) = Jm ^ 80 := by rw [← Real.rpow_natCast Jm 80, Nat.cast_ofNat]
      rw [e]
      exact hz.hJm80) hMJ hlog c hc hdeg Ω mΩ P ℱ W hW (cube a0 n) ⟨a0, rfl⟩ 𝒢 h𝒢 (blocks a0 n ⌈Jm ^ 10⌉₊)
    (isBox_blocks hz.L0 hz.Ln) true E (E : ℂ) (E : ℂ) hE (Or.inl ⟨rfl, rfl⟩) (fun _ => Complex.ofReal_im E) (by simp)
  simp only [Complex.ofReal_im, Complex.ofReal_re, ite_true, Complex.conj_ofReal] at hL3
  rw [Complex.conj_ofReal] at halpha
  have hL4 := hL3 (by
    refine le_trans (measure_mono fun ω hω => ?_) hreal
    rintro ⟨g, hg⟩
    have h := hbnd _ g hg
    exact hω ⟨g, g, ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun _ => h.2.2.2.2.2, fun hf => Bool.noConfusion hf⟩,
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun _ => h.2.2.2.2.2, fun hf => Bool.noConfusion hf⟩,
      h.2.2.2.2.1.1, halpha⟩)
  have hM0 : ∀ M0 : Set ((CubeDirection (cube a0 n) M → ℝ) × (CubeDirection (cube a0 n) M → ℝ)), MeasurableSet M0 →
      (∀ z ∈ M0, ¬ LocAll (walkMatrix c (cube a0 n)) ⌈Jm ^ 10⌉₊ Jm E 𝒢 Cpoly Cfac ε ((n : ℝ) ^ (-(100 : ℝ))) z) →
      ((coordLaw (cube a0 n) M (timeOf Jm).toNNReal).prod (coordLaw (cube a0 n) M (timeOf Jm).toNNReal)).real M0 ≤
        (n : ℝ) ^ (cN - D') + (n : ℝ) ^ (-D') := by
    intro M0 hM0m hM0
    refine ENNReal.toReal_le_of_le_ofReal
      (add_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) ?_
    have hwm := (map_coords (Λ := cube a0 n) hW (timeOf Jm).toNNReal).1
    rw [← (map_coords (Λ := cube a0 n) hW (timeOf Jm).toNNReal).2, Measure.map_prod_map P P hwm hwm,
      Measure.map_apply (hwm.prodMap hwm) hM0m]
    refine le_trans (measure_mono fun ω hω => ?_) hL4
    intro hall
    refine hM0 _ hω fun Q hQ hz1 hz2 => ?_
    have g1 := hbnd _ _ hz1
    have g2 := hbnd _ _ hz2
    have h := hall Q hQ _ _ _ _ ⟨⟨g1.1, g1.2.1, g1.2.2.1, g1.2.2.2.1, g1.2.2.2.2.1, fun _ => g1.2.2.2.2.2,
        fun hf => Bool.noConfusion hf⟩, ⟨g1.1, g1.2.1, g1.2.2.1, g1.2.2.2.1, g1.2.2.2.2.1, fun _ => g1.2.2.2.2.2,
        fun hf => Bool.noConfusion hf⟩, g1.2.2.2.2.1.1, halpha⟩
      ⟨⟨g2.1, g2.2.1, g2.2.2.1, g2.2.2.2.1, g2.2.2.2.2.1, fun _ => g2.2.2.2.2.2,
        fun hf => Bool.noConfusion hf⟩, ⟨g2.1, g2.2.1, g2.2.2.1, g2.2.2.2.1, g2.2.2.2.2.1, fun _ => g2.2.2.2.2.2,
        fun hf => Bool.noConfusion hf⟩, g2.2.2.2.2.1.1, halpha⟩
    refine ⟨h 1, ?_⟩
    rw [CofH_eq, CofH_eq]
    exact h 2
  exact instance_le hmaj hc0 hc12 hbox c hc hdeg hM hz hrun hW hγ0 hγ1
    (hγ2.trans ((min_le_right _ _).trans_eq hγdef.symm)) hJ5 hqodd e00 hK hA1 hA2 henergy hn2 b'0 hq hD'
    (hJA.trans hz.hJmn) hreal hM0

end QD.M9Smoothing
