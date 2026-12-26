module

public import QD.Statements.M9.M9Energy
public import QD.Statements.M1.M1Variational
public import QD.Statements.M9.M9Locality
public import QD.Proofs.M9Energy.Compare
public import QD.Proofs.M9Energy.Decay
public import QD.Proofs.M9Energy.Step
public import QD.Lib.SmoothFacts

/-!
# Lemma 14.11 (local energy decay)

Plan, with `Φ = (1 - S)(1 - S + τ)⁻¹ = Id - (1 + J_-²(1 - S))⁻¹`:

* `Y = 𝒞 - Φ` (`Compare`): zero row and column sums by the Ward identity, `|g^*Yh| ≤ 7ε ‖g‖_Φ ‖h‖_Φ` from the relative error to
  `𝒰` and (5.45) (Lemma 5.11).
* The entries of `Y` beyond the distance `J_-^{10}` are at most `n^{-30}` (`Conj`, `Weights`, `Decay`). The paper takes this from the
  band approximation of `𝒞` in the proof of Lemma 14.10, which is not part of that statement; it is proved here by
  exponential conjugation. The hypothesis Lemma 14.10 is therefore not used.
* Coercivity and the global bound `ℰ_w(Λ) ≤ 16/c_*`, local mass (14.15) (`Norms`, `Boxes`, `Global`).
* Poincaré on the annulus, the cutoffs and the Caccioppoli step `ℰ_w(Q_r) ≤ υ' ℰ_w(Q_{6r}) + C r/J₊` (`Annulus`, `Cutoff`,
  `Step`). Both equations are covered: `𝒲ᵗ = b₊𝒫 + (1 - b₊)(Φ + Yᵗ)`.
* Here: the iteration over the radii and the assembly.
-/

public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator ENNReal

open Filter QD.Lib.RelNormForms
open QD.Lib.Smooth hiding sq

namespace QD.M9Energy

variable {a : Fin 3 → ℤ} {n : ℕ} {Λ : Finset (Fin 3 → ℤ)} {cstar J Jp D η : ℝ} {S : Matrix Λ Λ ℝ}
  {T Y : Matrix Λ Λ ℂ} {f w : Λ → ℂ}

lemma localEnergy_mono {bp : ℝ} (hbp : 0 ≤ bp) {Q Q' : Finset (Fin 3 → ℤ)} (h : Q ⊆ Q') (J : ℝ) (S : Matrix Λ Λ ℝ)
    (w : Λ → ℂ) : localEnergy J bp S w Q ≤ localEnergy J bp S w Q' := by
  unfold localEnergy
  exact add_le_add (add_le_add (siteNormSqOn_mono h _) (mul_le_mul_of_nonneg_left (siteNormSqOn_mono h _) hbp))
    (mul_le_mul_of_nonneg_left (gradNormSqOn_mono h _) (sq_nonneg _))

/-- The decay exponent of the iteration. -/
@[expose] noncomputable def decayExp (cstar : ℝ) : ℝ := min 1 (Real.log (1 / stepRate cstar) / (2 * Real.log 6))

/-- The constant of the iteration. -/
@[expose] noncomputable def decayConst (cstar : ℝ) : ℝ :=
  max (6 * (16 / cstar)) (stepConst cstar / (1 - stepRate cstar * 6 ^ decayExp cstar))

lemma stepRate_pos (h : 0 < cstar) : 0 < stepRate cstar := by
  unfold stepRate
  positivity

lemma stepRate_lt (h : 0 < cstar) : stepRate cstar < 1 := by
  rw [stepRate, div_lt_one (by positivity)]
  linarith

lemma decayExp_pos (h : 0 < cstar) : 0 < decayExp cstar := by
  refine lt_min one_pos (div_pos (Real.log_pos ?_) (mul_pos two_pos (Real.log_pos (by norm_num))))
  exact one_lt_one_div (stepRate_pos h) (stepRate_lt h)

lemma rate_lt (h : 0 < cstar) : stepRate cstar * 6 ^ decayExp cstar < 1 := by
  have h0 := stepRate_pos h
  have h6 : 0 < Real.log 6 := Real.log_pos (by norm_num)
  have h1 : 0 < Real.log (1 / stepRate cstar) := Real.log_pos (one_lt_one_div h0 (stepRate_lt h))
  have h2 : decayExp cstar * (2 * Real.log 6) ≤ Real.log (1 / stepRate cstar) :=
    (le_div_iff₀ (mul_pos two_pos h6)).1 (min_le_right _ _)
  have h3 : (6 : ℝ) ^ decayExp cstar < 1 / stepRate cstar := by
    rw [← Real.log_lt_log_iff (Real.rpow_pos_of_pos (by norm_num) _) (by positivity), Real.log_rpow (by norm_num)]
    linarith
  rw [lt_div_iff₀ h0, mul_comm] at h3
  exact h3

/-- The iteration of the Caccioppoli step. -/
lemma Setup.decay (h : Setup cstar a n J Jp D η S T Y f w) (hη : η * (2 * 10 ^ 7) ≤ cstar / 2) (x : Λ) {r : ℝ}
    (hr : J ^ 10 ≤ r) (hrp : r ≤ Jp) :
    localEnergy J (smoothingRatio J Jp) S w (boxAbout Λ x.1 r) ≤ decayConst cstar * (r / Jp) ^ decayExp cstar := by
  set γ := decayExp cstar with hγ
  set θ := stepRate cstar with hθ
  set Mc := decayConst cstar with hMc
  have hJp : 0 < Jp := lt_of_lt_of_le one_pos h.Jp1
  have hγ0 : 0 < γ := decayExp_pos h.cs0
  have hγ1 : γ ≤ 1 := min_le_left _ _
  have hθ0 : 0 < θ := stepRate_pos h.cs0
  have hrate : θ * 6 ^ γ < 1 := rate_lt h.cs0
  have hE0 : 0 ≤ 16 / cstar := div_nonneg (by norm_num) h.cs0.le
  have hM1 : 6 * (16 / cstar) ≤ Mc := le_max_left _ _
  have hM0 : 0 ≤ Mc := le_trans (mul_nonneg (by norm_num) hE0) hM1
  have hM2 : stepConst cstar ≤ Mc * (1 - θ * 6 ^ γ) :=
    (div_le_iff₀ (sub_pos.2 hrate)).1 (le_max_right _ _)
  have hglob : ∀ r : ℝ, localEnergy J (smoothingRatio J Jp) S w (boxAbout Λ x.1 r) ≤ 16 / cstar := fun r =>
    (localEnergy_mono h.bp_pos.le (boxAbout_subset _ _) J S w).trans h.energy_le
  have hq : ∀ r : ℝ, 0 < r → r ≤ Jp → r / Jp ≤ (r / Jp) ^ γ := fun r h0 h1 =>
    Real.self_le_rpow_of_le_one (div_nonneg h0.le hJp.le) (div_le_one_of_le₀ h1 hJp.le) hγ1
  have key : ∀ K : ℕ, ∀ r : ℝ, J ^ 10 ≤ r → r ≤ Jp → Jp ≤ r * 6 ^ K →
      localEnergy J (smoothingRatio J Jp) S w (boxAbout Λ x.1 r) ≤ Mc * (r / Jp) ^ γ := by
    intro K
    induction K with
    | zero =>
      intro r _ hrp hK
      rw [pow_zero, mul_one] at hK
      rw [le_antisymm hrp hK, div_self hJp.ne', Real.one_rpow, mul_one]
      exact (hglob _).trans (le_trans (le_mul_of_one_le_left hE0 (by norm_num)) hM1)
    | succ K ih =>
      intro r hr hrp hK
      have hr0 : 0 < r := lt_of_lt_of_le (pow_pos h.J0 10) hr
      have hqr := hq r hr0 hrp
      have hq0 : 0 ≤ r / Jp := div_nonneg hr0.le hJp.le
      by_cases h6 : 6 * r ≤ Jp
      · have h1 := ih (6 * r) (by linarith) h6 (hK.trans_eq (by ring))
        have e : (6 * r / Jp) ^ γ = 6 ^ γ * (r / Jp) ^ γ := by
          rw [mul_div_assoc, Real.mul_rpow (by norm_num) hq0]
        rw [e] at h1
        refine (h.step hη x hr hrp).trans ?_
        rw [← hθ]
        have h2 := mul_le_mul_of_nonneg_left h1 hθ0.le
        have h3 : stepConst cstar * (r / Jp) ≤ Mc * (1 - θ * 6 ^ γ) * (r / Jp) ^ γ := by
          refine mul_le_mul hM2 hqr hq0 (mul_nonneg hM0 (sub_nonneg.2 hrate.le))
        refine (add_le_add h2 h3).trans_eq ?_
        ring
      · have h1 : 1 / 6 ≤ r / Jp := by
          rw [le_div_iff₀ hJp]
          linarith [not_le.1 h6]
        have h2 := mul_le_mul_of_nonneg_left (h1.trans hqr) hM0
        exact (hglob r).trans (by linarith)
  have hr0 : 0 < r := lt_of_lt_of_le (pow_pos h.J0 10) hr
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (Jp / r) (show (1 : ℝ) < 6 by norm_num)
  refine key K r hr hrp ?_
  rw [div_lt_iff₀ hr0, mul_comm] at hK
  exact hK.le

/-- The passage to the radius `c' J_-^{10}` about an arbitrary centre. -/
lemma Setup.radius (h : Setup cstar a n J Jp D η S T Y f w) (hη : η * (2 * 10 ^ 7) ≤ cstar / 2) {c' : ℝ}
    (hm : max (2 * c') 1 ≤ J) (x : Fin 3 → ℤ) :
    localEnergy J (smoothingRatio J Jp) S w (boxAbout Λ x (c' * J ^ 10)) ≤
      decayConst cstar * max (2 * c') 1 ^ decayExp cstar * Jp ^ (-(decayExp cstar / 2)) := by
  set γ := decayExp cstar with hγ
  set Mc := decayConst cstar with hMc
  set m := max (2 * c') 1 with hmdef
  have hJp : 0 < Jp := lt_of_lt_of_le one_pos h.Jp1
  have hγ0 : 0 < γ := decayExp_pos h.cs0
  have hE0 : 0 ≤ 16 / cstar := div_nonneg (by norm_num) h.cs0.le
  have hM0 : 0 ≤ Mc := le_trans (mul_nonneg (by norm_num) hE0) (le_max_left _ _)
  have hm1 : 1 ≤ m := le_max_right _ _
  have hm0 : 0 ≤ m := zero_le_one.trans hm1
  have hJ10 : 0 < J ^ 10 := pow_pos h.J0 10
  by_cases hne : (boxAbout Λ x (c' * J ^ 10)).Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne]
    have e : localEnergy J (smoothingRatio J Jp) S w ∅ = 0 := by
      simp [localEnergy, siteNormSqOn, gradNormSqOn]
    rw [e]
    exact mul_nonneg (mul_nonneg hM0 (Real.rpow_nonneg hm0 _)) (Real.rpow_nonneg hJp.le _)
  obtain ⟨y0, hy0⟩ := hne
  set x0 : Λ := ⟨y0, boxAbout_subset _ _ hy0⟩ with hx0
  set r := m * J ^ 10 with hrdef
  have hr : J ^ 10 ≤ r := le_mul_of_one_le_left hJ10.le hm1
  have hrp : r ≤ Jp := by
    refine le_trans ?_ h.Jp40
    have h1 : m ≤ J ^ 30 := hm.trans (le_self_pow₀ h.J1 (by norm_num))
    exact (mul_le_mul_of_nonneg_right h1 hJ10.le).trans_eq (by ring)
  have hsub : boxAbout Λ x (c' * J ^ 10) ⊆ boxAbout Λ x0.1 r := by
    intro y hy
    have h1 := supDist_le_of_mem hy0
    have h2 := supDist_le_of_mem hy
    have h3 : (supDist y0 y : ℝ) ≤ supDist x y0 + supDist x y := by
      have := QD.Lib.Walk.supDist_triangle y0 x y
      rw [QD.Lib.SupDist.supDist_comm y0 x] at this
      exact_mod_cast this
    have h4 : 2 * c' * J ^ 10 ≤ r := mul_le_mul_of_nonneg_right (le_max_left _ _) hJ10.le
    have hyΛ := boxAbout_subset _ _ hy
    exact mem_of_supDist_le (x := x0) (y := ⟨y, hyΛ⟩) (by
      change (supDist y0 y : ℝ) ≤ r
      linarith)
  refine (localEnergy_mono h.bp_pos.le hsub J S w).trans ((h.decay hη x0 hr hrp).trans ?_)
  have h1 : J ^ 10 ≤ Jp ^ (1 / 4 : ℝ) := by
    have h2 := Real.rpow_le_rpow (pow_nonneg h.J0.le 40) h.Jp40 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    have e : (J ^ 40) ^ (1 / 4 : ℝ) = J ^ 10 := by
      rw [← Real.rpow_natCast J 40, ← Real.rpow_mul h.J0.le, ← Real.rpow_natCast J 10]
      norm_num
    rwa [e] at h2
  have h2 : J ^ 10 / Jp ≤ Jp ^ (-(3 / 4) : ℝ) := by
    rw [div_le_iff₀ hJp]
    refine h1.trans_eq ?_
    nth_rewrite 3 [← Real.rpow_one Jp]
    rw [← Real.rpow_add hJp]
    norm_num
  have h3 : (J ^ 10 / Jp) ^ γ ≤ Jp ^ (-(γ / 2)) := by
    refine (Real.rpow_le_rpow (div_nonneg hJ10.le hJp.le) h2 hγ0.le).trans ?_
    rw [← Real.rpow_mul hJp.le]
    exact Real.rpow_le_rpow_of_exponent_le h.Jp1 (by linarith)
  rw [← hMc, ← hγ, hrdef, mul_div_assoc, Real.mul_rpow hm0 (div_nonneg hJ10.le hJp.le), ← mul_assoc]
  exact mul_le_mul_of_nonneg_left h3 (mul_nonneg hM0 (Real.rpow_nonneg hm0 _))

theorem proof : QD.M1Variational.Stmt → QD.M9Locality.Stmt → QD.M9Energy.Stmt := by
  intro hM1 _ cstar hc0 hc12 Eb hEb0 hEb2
  refine ⟨decayExp cstar / 10, div_pos (decayExp_pos hc0) (by norm_num), fun c' _ Cgrid _ Cfac _ _ => ?_⟩
  set v0 := √(4 - Eb ^ 2) / 2 with hv0def
  have hv0 : 0 < v0 := div_pos (Real.sqrt_pos.2 (by nlinarith)) two_pos
  have hev : ∀ᶠ J : ℝ in atTop, Large (max Cfac 1) (max Cgrid 0) v0 J ∧ 2 ≤ J ∧ max (2 * c') 1 ≤ J :=
    (eventually_large (le_max_right _ _) _ _).and
      ((eventually_ge_atTop 2).and (eventually_ge_atTop _))
  obtain ⟨J0, hJ0⟩ := eventually_atTop.1 hev
  refine ⟨decayConst cstar * max (2 * c') 1 ^ decayExp cstar, cstar / (3 * 10 ^ 8), J0, by positivity, ?_⟩
  intro ε hε hεle Jm hJm Jp hJp n M hn1 _ _ hlog c hc hdeg Λ _ hcube 𝒢 h𝒢 E hE S s τ 𝒬 RealEv H g hR bp 𝒲 f w
    hf hw x
  obtain ⟨hHerm, hHr, hbr, hHn, hGn, -, hfac, hsmall, hfin⟩ := hR
  obtain ⟨hL, hJ2, hmJ⟩ := hJ0 Jm hJm
  obtain ⟨a, ha⟩ := hcube
  have hJ0' : 0 < Jm := lt_of_lt_of_le two_pos hJ2
  have hJ1 : 1 ≤ Jm := le_trans one_le_two hJ2
  have hJp40 : Jm ^ 40 ≤ Jp := by
    rwa [show (40 : ℝ) = ((40 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hJp
  have hJp1 : 1 ≤ Jp := (one_le_pow₀ hJ1).trans hJp40
  have hn80 : Jp ^ 80 ≤ n := by
    rwa [show (80 : ℝ) = ((80 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hn1
  have hn1' : (1 : ℝ) ≤ n := (one_le_pow₀ hJp1).trans hn80
  have hn0 : 0 < n := by exact_mod_cast lt_of_lt_of_le one_pos hn1'
  have hS : IsWalk S := isWalk_walkMatrix c (fun x j => hc0.le.trans (hc x j)) hdeg
  have hτ : 0 < τ := Real.rpow_pos_of_pos hJ0' _
  have hsτ : 1 - s = τ := sub_sub_cancel 1 _
  have hEb : |E| ≤ |Eb| := by rwa [abs_of_nonneg hEb0]
  have hvE : v0 ≤ √(4 - E ^ 2) / 2 := by
    have h1 := sq_le_sq.2 hEb
    exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) two_pos.le
  have hvE0 : 0 < √(4 - E ^ 2) / 2 := hv0.trans_le hvE
  set T := realT 𝒬 s E g with hTdef
  have hTeq : T = 1 + Matrix.diagonal (fun x => (((g x).im / (√(4 - E ^ 2) / 2) - 1 : ℝ) : ℂ)) * cellAverage 𝒢 :=
    realT_eq 𝒬 hbr.1 hvE0 g
  have hε14 : ε ≤ 1 / 14 := hεle.trans (by
    rw [div_le_iff₀ (by norm_num)]
    linarith)
  have hbox : IsBox Λ := by
    refine ⟨fun i => a i + 1, fun i => a i + n, fun i => ?_, ha⟩
    change a i + 1 ≤ a i + (n : ℤ)
    omega
  obtain ⟨hTreal, hdm, hform, hY1, hY1t⟩ := QD.Lib.Smooth.realForms_facts hM1 hc0 hc12 hbox hc hdeg hJ0' hHerm hvE0
    hbr 𝒢 hε hε14 hfac.1.2.2.1 hsmall hfin
  have hd : ‖T - 1‖ ≤ ε := by
    rwa [Matrix.cstar_norm_def]
  set G := shiftedResolvent H S s E g with hGdef
  set C := realC S 𝒬 s E g G with hCdef
  have h𝒢' : ∀ Q ∈ 𝒢.parts, ∀ x ∈ Q, ∀ y ∈ Q, (supDist x y : ℝ) ≤ max Cgrid 0 * Jm := fun Q hQ x hx y hy =>
    ((h𝒢 Q hQ).2 x hx y hy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hJ0'.le)
  have hcard : Fintype.card Λ ≤ n ^ 3 := by
    rw [Fintype.card_coe, congrArg Finset.card ha, QD.cube, QD.box, Pi.card_Icc]
    simp
  have hlogn : Real.log n ≤ Jm ^ (1 / 4 : ℝ) := by
    have h1 : Real.log n ≤ Real.log ((n : ℝ) + M) :=
      Real.log_le_log (lt_of_lt_of_le one_pos hn1') (le_add_of_nonneg_right (Nat.cast_nonneg _))
    exact h1.trans (hlog.trans (Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)))
  have hGn' : ‖G‖ ≤ Jm ^ 3 := by
    rw [Matrix.cstar_norm_def]
    rwa [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hGn
  have hfac' : TransferFactorBounds S (tauOf Jm) (max Cfac 1) T (twoRes G Gᴴ) :=
    ⟨hfac.1.1.trans (le_max_left _ _), hfac.1.2.1.trans (le_max_left _ _), hfac.1.2.2.1,
      hfac.1.2.2.2.trans (le_max_left _ _)⟩
  have hfar : ∀ x y : Λ, Jm ^ 10 ≤ (supDist x.1 y.1 : ℝ) → ‖(C - phi Jm S) x y‖ ≤ ((n : ℝ) ^ 30)⁻¹ :=
    fun x y hxy => far_entry_le (le_max_right _ _) (le_max_right _ _) hv0 hL hS 𝒢 h𝒢' hvE hHr
      ((Matrix.cstar_norm_def H).trans_le hHn) hbr.2.1.1 hbr.2.1.2 hGn' hfac' hn0 hcard hlogn x y hxy
  have mk : ∀ Y : Matrix Λ Λ ℂ,
      (∀ g h : Λ → ℂ, ‖star g ⬝ᵥ (Y *ᵥ h)‖ ≤ 7 * ε * formLen (phi Jm S) g * formLen (phi Jm S) h) →
      Y *ᵥ (fun _ => 1) = 0 →
      (∀ x y : Λ, Jm ^ 10 ≤ (supDist x.1 y.1 : ℝ) → ‖Y x y‖ ≤ ((n : ℝ) ^ 30)⁻¹) →
      smoothingW (smoothingRatio Jm Jp) (formP T) (phi Jm S + Y) *ᵥ w =
        (Real.sqrt (smoothingRatio Jm Jp) : ℂ) • f →
      Setup cstar a n Jm Jp (max Cgrid 0 * Jm) (7 * ε) S T Y f w := fun Y h1 h2 h3 h4 =>
    { cube := ha
      cs0 := hc0
      cs1 := hc12
      walk := hS
      bond := fun p hp => walkMatrix_bond hc0.le hc hdeg hp
      J2 := hJ2
      Jp40 := hJp40
      side := hn80
      Treal := hTreal
      Tnorm := hd.trans (hε14.trans (by norm_num))
      Dle := (mul_le_mul_of_nonneg_right hL.grid hJ0'.le).trans_eq (pow_succ Jm 8).symm
      Tloc := fun u v x h => by
        rw [hTeq]
        exact transform_local 𝒢 (mul_nonneg (le_max_right _ _) hJ0'.le) h𝒢' _ u v x h
      eta0 := by linarith
      eta1 := by linarith
      Yform := h1
      Yone := h2
      Yfar := h3
      eq := h4
      one := hf }
  have hη : 7 * ε * (2 * 10 ^ 7) ≤ cstar / 2 := by
    rw [le_div_iff₀ (by norm_num)] at hεle
    linarith
  obtain ⟨Y, hY⟩ : ∃ Y : Matrix Λ Λ ℂ, Setup cstar a n Jm Jp (max Cgrid 0 * Jm) (7 * ε) S T Y f w := by
    rcases hw with hw | hw
    · refine ⟨C - phi Jm S, mk _ hform hY1 hfar ?_⟩
      rw [add_sub_cancel]
      exact hw
    · refine ⟨(C - phi Jm S)ᵀ, mk _ (fun g h => ?_) hY1t (fun x y hxy => ?_) ?_⟩
      · have e : star g ⬝ᵥ ((C - phi Jm S)ᵀ *ᵥ h) = star (star h) ⬝ᵥ ((C - phi Jm S) *ᵥ star g) := by
          rw [star_star, Matrix.mulVec_transpose, dotProduct_comm, ← Matrix.dotProduct_mulVec, dotProduct_comm]
        rw [e]
        refine (hform (star h) (star g)).trans_eq ?_
        rw [formLen_phi_star hS, formLen_phi_star hS, mul_right_comm]
      · rw [Matrix.transpose_apply]
        exact hfar y x (by rwa [QD.Lib.SupDist.supDist_comm])
      · have e : (smoothingW (smoothingRatio Jm Jp) (formP T) C)ᵀ =
            smoothingW (smoothingRatio Jm Jp) (formP T) (phi Jm S + (C - phi Jm S)ᵀ) := by
          rw [Matrix.transpose_sub, phi_transpose hS, add_sub_cancel]
          unfold smoothingW
          rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul, formP, Matrix.transpose_mul,
            Matrix.transpose_transpose]
        rw [← e]
        exact hw
  have e1 : Jm ^ (10 : ℝ) = Jm ^ 10 := by exact_mod_cast Real.rpow_natCast Jm 10
  have e2 : -5 * (decayExp cstar / 10) = -(decayExp cstar / 2) := by ring
  rw [e1, e2]
  exact hY.radius hη hmJ x

end QD.M9Energy
