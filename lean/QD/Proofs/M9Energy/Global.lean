module

public import QD.Proofs.M9Energy.Annulus
public import QD.Lib.SmoothEnergy

/-!
# The global energy bound and the local mass bound

§14.8 (coercivity and (5.46) give `ℰ_w(Λ) ≤ C`) and the proof of Lemma 14.11 ((14.15)).
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

open QD.Lib.RelNormForms
open QD.Lib.Smooth hiding sq

namespace QD.M9Energy

variable {a : Fin 3 → ℤ} {n : ℕ} {Λ : Finset (Fin 3 → ℤ)}

/-- The data of the continuation at one solution `w`, with `𝒞 = Φ + Y`. -/
structure Setup (cstar : ℝ) (a : Fin 3 → ℤ) (n : ℕ) (J Jp D η : ℝ) (S : Matrix Λ Λ ℝ) (T Y : Matrix Λ Λ ℂ)
    (f w : Λ → ℂ) : Prop where
  cube : Λ = QD.cube a n
  cs0 : 0 < cstar
  cs1 : cstar ≤ 1 / 12
  walk : IsWalk S
  bond : ∀ p ∈ bonds Λ, cstar ≤ S p.1 p.2 ∧ S p.1 p.2 ≤ 1 / 2
  J2 : 2 ≤ J
  Jp40 : J ^ 40 ≤ Jp
  side : Jp ^ 80 ≤ n
  Treal : ∀ x y, (T x y).im = 0
  Tnorm : ‖T - 1‖ ≤ 1 / 2
  Dle : D ≤ J ^ 9
  Tloc : ∀ (u v : Λ → ℂ) (x : Λ), (∀ y : Λ, (supDist x.1 y.1 : ℝ) ≤ D → u y = v y) → (T *ᵥ u) x = (T *ᵥ v) x
  eta0 : 0 ≤ η
  eta1 : η ≤ 1 / 2
  Yform : ∀ g h : Λ → ℂ, ‖star g ⬝ᵥ (Y *ᵥ h)‖ ≤ η * formLen (phi J S) g * formLen (phi J S) h
  Yone : Y *ᵥ (fun _ => 1) = 0
  Yfar : ∀ x y : Λ, J ^ 10 ≤ (supDist x.1 y.1 : ℝ) → ‖Y x y‖ ≤ ((n : ℝ) ^ 30)⁻¹
  eq : smoothingW (smoothingRatio J Jp) (formP T) (phi J S + Y) *ᵥ w = (Real.sqrt (smoothingRatio J Jp) : ℂ) • f
  one : QD.Lib.Smooth.sq f = 1

variable {cstar J Jp D η : ℝ} {S : Matrix Λ Λ ℝ} {T Y : Matrix Λ Λ ℂ} {f w : Λ → ℂ}

lemma Setup.J0 (h : Setup cstar a n J Jp D η S T Y f w) : 0 < J := lt_of_lt_of_le two_pos h.J2

lemma Setup.J1 (h : Setup cstar a n J Jp D η S T Y f w) : 1 ≤ J := le_trans one_le_two h.J2

lemma Setup.Jp1 (h : Setup cstar a n J Jp D η S T Y f w) : 1 ≤ Jp := (one_le_pow₀ h.J1).trans h.Jp40

lemma Setup.Jpn (h : Setup cstar a n J Jp D η S T Y f w) : Jp ≤ n := (le_self_pow₀ h.Jp1 (by norm_num)).trans h.side

lemma Setup.bp_pos (h : Setup cstar a n J Jp D η S T Y f w) : 0 < smoothingRatio J Jp :=
  div_pos (pow_pos h.J0 2) (pow_pos (lt_of_lt_of_le one_pos h.Jp1) 2)

lemma Setup.sqrt_bp (h : Setup cstar a n J Jp D η S T Y f w) : √(smoothingRatio J Jp) = J / Jp := by
  have h1 : 0 ≤ J / Jp := div_nonneg h.J0.le (zero_le_one.trans h.Jp1)
  rw [smoothingRatio, ← div_pow, Real.sqrt_sq h1]

lemma Setup.bp_le (h : Setup cstar a n J Jp D η S T Y f w) : smoothingRatio J Jp ≤ 1 / 2 := by
  have hJp : 0 < Jp := lt_of_lt_of_le one_pos h.Jp1
  have h1 : 2 * J ≤ Jp := by
    refine le_trans ?_ h.Jp40
    rw [pow_succ J 39]
    refine mul_le_mul_of_nonneg_right ?_ h.J0.le
    exact h.J2.trans (le_self_pow₀ h.J1 (by norm_num))
  have h2 := pow_le_pow_left₀ (by linarith [h.J0]) h1 2
  rw [smoothingRatio, div_le_iff₀ (pow_pos hJp 2)]
  nlinarith [sq_nonneg J]

/-- Coercivity: `b₊ ‖w‖² + ‖w‖_Φ² ≤ 16`. -/
lemma Setup.coercive (h : Setup cstar a n J Jp D η S T Y f w) :
    smoothingRatio J Jp * QD.Lib.Smooth.sq w + formLen (phi J S) w ^ 2 ≤ 16 :=
  QD.Lib.Smooth.coercive h.walk J h.bp_pos h.bp_le h.Treal h.Tnorm h.eta1 h.Yform h.eq h.one

/-- The global energy bound `ℰ_w(Λ) ≤ C`. -/
lemma Setup.energy_le (h : Setup cstar a n J Jp D η S T Y f w) :
    localEnergy J (smoothingRatio J Jp) S w Λ ≤ 16 / cstar :=
  QD.Lib.Smooth.energy_le h.walk h.cs0 (h.cs1.trans (by norm_num)) (fun p hp => (h.bond p hp).1) J h.bp_pos.le w
    h.coercive

/-- The constant of the local mass bound. -/
@[expose] noncomputable def massConst (cstar : ℝ) : ℝ := 7000 * √(16 / cstar)

lemma card_sites (h : Setup cstar a n J Jp D η S T Y f w) : (Λ.card : ℝ) = (n : ℝ) ^ 3 := by
  have h1 : Λ.card = n ^ 3 := by
    rw [congrArg Finset.card h.cube, QD.cube, QD.box, Pi.card_Icc]
    simp
  exact_mod_cast h1

/-- The bounds that follow from the global energy. -/
lemma Setup.global (h : Setup cstar a n J Jp D η S T Y f w) :
    nrm Λ (w - smo J S *ᵥ w) ≤ √(16 / cstar) ∧ √(smoothingRatio J Jp) * nrm Λ w ≤ 4 ∧
      gradNormSqOn Λ (smo J S *ᵥ w) ≤ (√(16 / cstar) / J) ^ 2 := by
  have h1 := h.energy_le
  rw [localEnergy, smoothedPotential_eq] at h1
  set w' := smo J S *ᵥ w with hw'
  have hE : 0 ≤ 16 / cstar := div_nonneg (by norm_num) h.cs0.le
  have h2 := siteNormSqOn_nonneg Λ (w - w')
  have h3 := mul_nonneg h.bp_pos.le (siteNormSqOn_nonneg Λ w)
  have h4 := mul_nonneg (_root_.sq_nonneg J) (gradNormSqOn_nonneg Λ w')
  refine ⟨Real.sqrt_le_sqrt (by linarith), ?_, ?_⟩
  · have h5 := h.coercive
    rw [nrm, siteNormSqOn_all, ← Real.sqrt_mul h.bp_pos.le]
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    linarith [_root_.sq_nonneg (formLen (phi J S) w)]
  · rw [div_pow, Real.sq_sqrt hE, le_div_iff₀ (pow_pos h.J0 2), mul_comm]
    linarith

/-- (14.15). -/
lemma Setup.local_mass (h : Setup cstar a n J Jp D η S T Y f w) (x : Λ) {r : ℝ} (hr : J ^ 10 ≤ r) (hrp : r ≤ Jp) :
    √(smoothingRatio J Jp) * nrm (boxAbout Λ x.1 (6 * r)) (smo J S *ᵥ w) ≤ massConst cstar * (r / Jp) ∧
      √(smoothingRatio J Jp) * nrm (boxAbout Λ x.1 (6 * r)) w ≤ massConst cstar * (r / Jp) := by
  obtain ⟨hdiff, hmass, hgrad⟩ := h.global
  set w' := smo J S *ᵥ w with hw'
  set E := √(16 / cstar) with hE
  set Q := boxAbout Λ x.1 (6 * r) with hQ
  have hJ0 := h.J0
  have hr1 : 1 ≤ r := (one_le_pow₀ h.J1).trans hr
  have hr0 : 0 < r := lt_of_lt_of_le one_pos hr1
  have hJr : J ≤ r := (le_self_pow₀ h.J1 (by norm_num)).trans hr
  have hJp : 0 < Jp := lt_of_lt_of_le one_pos h.Jp1
  have hE1 : 1 ≤ E := by
    rw [hE, Real.one_le_sqrt, le_div_iff₀ h.cs0]
    linarith [h.cs1]
  have hE0 : 0 ≤ E := zero_le_one.trans hE1
  have hn0 : (0 : ℝ) < n := hJp.trans_le h.Jpn
  have hP := boxAbout_poincare h.cube x (ρ := 6 * r) (by linarith) w'
  rw [← hQ] at hP
  have hgQ : √(gradNormSqOn Q w') ≤ E / J := by
    refine Real.sqrt_le_iff.2 ⟨div_nonneg hE0 hJ0.le, ?_⟩
    exact (gradNormSqOn_mono (boxAbout_subset _ _) w').trans hgrad
  set m := av Q w' with hm
  have hP' : nrm Q (w' - fun _ => m) ≤ 36 * r * (E / J) := by
    refine hP.trans ((mul_le_mul_of_nonneg_left hgQ (by positivity)).trans_eq ?_)
    ring
  have hsr : 0 < √r := Real.sqrt_pos.2 hr0
  have hchain := norm_av_sub_av_le h.cube x (r := 6 * r) (G := E / J) (by linarith) (div_nonneg hE0 hJ0.le) w' hgrad
  rw [← hQ, ← hm] at hchain
  have havg : av Λ w' = av Λ w := by
    unfold av
    rw [Finset.filter_true_of_mem fun y _ => y.2, hw', sum_smo h.walk]
  have hsn : 0 < √((n : ℝ) ^ 3) := Real.sqrt_pos.2 (pow_pos hn0 3)
  have havΛ : ‖av Λ w‖ ≤ nrm Λ w / √((n : ℝ) ^ 3) := by
    rw [le_div_iff₀ hsn, mul_comm, ← card_sites h]
    exact norm_av_le (Finset.Subset.refl _) w
  have hm0 : ‖m‖ ≤ 72 * (E / J) / √r + nrm Λ w / √((n : ℝ) ^ 3) := by
    have h1 : ‖m‖ ≤ ‖m - av Λ w'‖ + ‖av Λ w'‖ := norm_le_norm_sub_add _ _
    refine h1.trans (add_le_add (hchain.trans ?_) (havg ▸ havΛ))
    refine div_le_div_of_nonneg_left (by positivity) hsr (Real.sqrt_le_sqrt (by linarith))
  have hcard : √Q.card ≤ 80 * r * √r := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    refine (card_boxAbout_le h.cube x (ρ := 6 * r) (by linarith)).trans ?_
    rw [mul_pow (80 * r) (√r), Real.sq_sqrt hr0.le]
    nlinarith [pow_pos hr0 3]
  have hQw : nrm Q w' ≤ 36 * r * (E / J) + √Q.card * ‖m‖ := by
    have e : w' = (w' - fun _ => m) + fun _ => m := by
      funext y
      simp
    conv_lhs => rw [e]
    refine (nrm_add_le _ _ _).trans (add_le_add hP' ?_)
    rw [nrm_const (boxAbout_subset _ _)]
  have hb : √(smoothingRatio J Jp) = J / Jp := h.sqrt_bp
  have hrr : r * √r / √((n : ℝ) ^ 3) ≤ r / Jp := by
    have h1 : √r * Jp ≤ √((n : ℝ) ^ 3) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow, Real.sq_sqrt hr0.le, show (n : ℝ) ^ 3 = n * (n : ℝ) ^ 2 by ring]
      exact mul_le_mul (hrp.trans h.Jpn) (pow_le_pow_left₀ hJp.le h.Jpn 2) (_root_.sq_nonneg _) hn0.le
    rw [div_le_div_iff₀ hsn hJp]
    exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left h1 hr0.le)
  have h1 : √(smoothingRatio J Jp) * nrm Q w' ≤ 5796 * E * (r / Jp) + 320 * (r / Jp) := by
    have hm1 := mul_le_mul hcard hm0 (norm_nonneg _) (by positivity)
    have hq := mul_le_mul_of_nonneg_left (hQw.trans (add_le_add le_rfl hm1)) (Real.sqrt_nonneg (smoothingRatio J Jp))
    refine hq.trans ?_
    have e : √(smoothingRatio J Jp) * (36 * r * (E / J) +
        80 * r * √r * (72 * (E / J) / √r + nrm Λ w / √((n : ℝ) ^ 3))) =
        5796 * E * (r / Jp) + 80 * (√(smoothingRatio J Jp) * nrm Λ w) * (r * √r / √((n : ℝ) ^ 3)) := by
      rw [hb]
      field_simp
      ring
    rw [e]
    refine add_le_add le_rfl ?_
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hmass (by norm_num)) hrr (by positivity) (by norm_num)).trans_eq
      (by ring)
  have hmc : massConst cstar = 7000 * E := rfl
  have hrJp : 0 ≤ r / Jp := div_nonneg hr0.le hJp.le
  have hEr := mul_le_mul_of_nonneg_right hE1 hrJp
  refine ⟨h1.trans ?_, ?_⟩
  · rw [hmc]
    linarith
  have h2 : nrm Q w ≤ nrm Q w' + E := by
    have e : w = w' + (w - w') := by
      funext y
      simp
    conv_lhs => rw [e]
    exact (nrm_add_le _ _ _).trans (add_le_add le_rfl ((nrm_mono (boxAbout_subset _ _) _).trans hdiff))
  have h3 : √(smoothingRatio J Jp) * E ≤ E * (r / Jp) := by
    rw [hb, mul_comm]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hJr hJp.le) hE0
  have h4 := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg (smoothingRatio J Jp))
  rw [mul_add] at h4
  rw [hmc]
  linarith

end QD.M9Energy
