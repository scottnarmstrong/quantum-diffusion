module

public import QD.Proofs.M9Energy.Cutoff
public import QD.Proofs.M9Energy.Weights

/-!
# The Caccioppoli step

proof of Lemma 14.11: testing the equation by `z = ψ(w - u_r)` gives
`ℰ_w(Q_r) ≤ υ' ℰ_w(Q_{6r}) + C r/J₊` with `υ' < 1`.
-/

public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

open QD.Lib.RelNormForms
open QD.Lib.Smooth hiding sq

namespace QD.M9Energy

variable {a : Fin 3 → ℤ} {n : ℕ} {Λ : Finset (Fin 3 → ℤ)} {cstar J Jp D η : ℝ} {S : Matrix Λ Λ ℝ}
  {T Y : Matrix Λ Λ ℂ} {f w : Λ → ℂ}

lemma norm_dot_le (g h : Λ → ℂ) : ‖star g ⬝ᵥ h‖ ≤ √(QD.Lib.Smooth.sq g) * √(QD.Lib.Smooth.sq h) := by
  have h1 := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 g) (WithLp.toLp 2 h)
  rwa [EuclideanSpace.inner_toLp_toLp, dotProduct_comm, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq] at h1

lemma nrm_all (u : Λ → ℂ) : nrm Λ u = √(QD.Lib.Smooth.sq u) := by rw [nrm, siteNormSqOn_all]

lemma nrm_mulc_le {χ : Λ → ℝ} {Q : Finset (Fin 3 → ℤ)} (h0 : ∀ y, 0 ≤ χ y) (h1 : ∀ y, χ y ≤ 1)
    (hsupp : ∀ y, χ y ≠ 0 → y.1 ∈ Q) (g : Λ → ℂ) : nrm Λ (mulc χ g) ≤ nrm Q g := by
  refine Real.sqrt_le_sqrt ?_
  rw [siteNormSqOn_all, siteNormSqOn, Finset.sum_filter]
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases hχ : χ y = 0
  · split_ifs <;> simp [mulc, hχ]
  rw [ite_eq_left (hsupp y hχ)]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [mulc, norm_mul, Complex.norm_real, Real.norm_of_nonneg (h0 y)]
  exact mul_le_of_le_one_left (norm_nonneg _) (h1 y)

lemma sum_norm_le (g : Λ → ℂ) : ∑ y, ‖g y‖ ≤ √(Λ.card : ℝ) * √(QD.Lib.Smooth.sq g) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : Λ => (1 : ℝ)) (fun y => ‖g y‖)
  simpa [QD.Lib.Smooth.sq] using h

/-- A matrix with small entries between the supports of two vectors. -/
lemma norm_form_le_of_entries (A : Matrix Λ Λ ℂ) (g h : Λ → ℂ) {ε : ℝ}
    (hA : ∀ x y, g x ≠ 0 → h y ≠ 0 → ‖A x y‖ ≤ ε) :
    ‖star g ⬝ᵥ (A *ᵥ h)‖ ≤ ε * ((∑ x, ‖g x‖) * ∑ y, ‖h y‖) := by
  have e : star g ⬝ᵥ (A *ᵥ h) = ∑ x, ∑ y, conj (g x) * (A x y * h y) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Pi.star_apply, Complex.star_def, Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [e, Finset.sum_mul_sum]
  simp only [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  rw [norm_mul, norm_mul, Complex.norm_conj]
  by_cases hg : g x = 0
  · simp [hg]
  by_cases hh : h y = 0
  · simp [hh]
  calc ‖g x‖ * (‖A x y‖ * ‖h y‖) ≤ ‖g x‖ * (ε * ‖h y‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hA x y hg hh) (norm_nonneg _)) (norm_nonneg _)
    _ = ε * (‖g x‖ * ‖h y‖) := by ring

lemma Setup.energy_add_le (h : Setup cstar a n J Jp D η S T Y f w) {Q₁ Q₂ Q : Finset (Fin 3 → ℤ)}
    (hd : Disjoint Q₁ Q₂) (h1 : Q₁ ⊆ Q) (h2 : Q₂ ⊆ Q) :
    localEnergy J (smoothingRatio J Jp) S w Q₁ + localEnergy J (smoothingRatio J Jp) S w Q₂ ≤
      localEnergy J (smoothingRatio J Jp) S w Q := by
  have hs : ∀ u : Λ → ℂ, siteNormSqOn Q₁ u + siteNormSqOn Q₂ u ≤ siteNormSqOn Q u := by
    intro u
    unfold siteNormSqOn
    simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have h0 := _root_.sq_nonneg ‖u x‖
    by_cases hx1 : x.1 ∈ Q₁
    · simp [hx1, h1 hx1, Finset.disjoint_left.1 hd hx1]
    by_cases hx2 : x.1 ∈ Q₂
    · simp [hx1, hx2, h2 hx2]
    simp only [ite_eq_right hx1, ite_eq_right hx2, add_zero]
    split_ifs
    exacts [h0, le_rfl]
  have hg : ∀ u : Λ → ℂ, gradNormSqOn Q₁ u + gradNormSqOn Q₂ u ≤ gradNormSqOn Q u := by
    intro u
    simp only [gradNormSqOn_eq_bonds, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p _ => ?_
    have h0 := _root_.sq_nonneg ‖u p.2 - u p.1‖
    by_cases hx1 : p.1.1 ∈ Q₁ ∧ p.2.1 ∈ Q₁
    · have hn : ¬ (p.1.1 ∈ Q₂ ∧ p.2.1 ∈ Q₂) := fun h => Finset.disjoint_left.1 hd hx1.1 h.1
      rw [ite_eq_left hx1, ite_eq_right hn, ite_eq_left ⟨h1 hx1.1, h1 hx1.2⟩, add_zero]
    by_cases hx2 : p.1.1 ∈ Q₂ ∧ p.2.1 ∈ Q₂
    · rw [ite_eq_right hx1, ite_eq_left hx2, ite_eq_left ⟨h2 hx2.1, h2 hx2.2⟩, zero_add]
    rw [ite_eq_right hx1, ite_eq_right hx2, add_zero]
    split_ifs
    exacts [h0, le_rfl]
  have e1 := hs (w - smoothedPotential J S w)
  have e2 := mul_le_mul_of_nonneg_left (hs w) h.bp_pos.le
  have e3 := mul_le_mul_of_nonneg_left (hg (smoothedPotential J S w)) (_root_.sq_nonneg J)
  rw [mul_add] at e2 e3
  unfold localEnergy
  linarith

lemma Setup.r_bounds (h : Setup cstar a n J Jp D η S T Y f w) {r : ℝ} (hr : J ^ 10 ≤ r) (hrp : r ≤ Jp) :
    1 ≤ r ∧ 2 ≤ r ∧ D ≤ r ∧ 30 * r ≤ n := by
  have h1 : J ≤ J ^ 10 := le_self_pow₀ h.J1 (by norm_num)
  have h2 : 2 ≤ r := h.J2.trans (h1.trans hr)
  refine ⟨by linarith, h2, h.Dle.trans (le_trans (pow_le_pow_right₀ h.J1 (by norm_num)) hr), ?_⟩
  have h3 : 30 ≤ Jp := by
    refine le_trans ?_ h.Jp40
    exact le_trans (by norm_num : (30 : ℝ) ≤ 2 ^ 40) (pow_le_pow_left₀ (by norm_num) h.J2 40)
  have h4 : Jp ^ 2 ≤ n := (pow_le_pow_right₀ h.Jp1 (by norm_num)).trans h.side
  nlinarith

/-- The source term. -/
lemma Setup.source_le (h : Setup cstar a n J Jp D η S T Y f w) (x : Λ) {r : ℝ} (hr : J ^ 10 ≤ r) (hrp : r ≤ Jp)
    (u₀ : ℂ) (hu : √(boxAbout Λ x.1 (6 * r)).card * ‖u₀‖ ≤ 27 * nrm (boxAbout Λ x.1 (6 * r)) (smo J S *ᵥ w)) :
    √(smoothingRatio J Jp) * nrm Λ (mulc (cut 3 r x) (w - fun _ => u₀)) ≤ 28 * massConst cstar * (r / Jp) := by
  obtain ⟨hr1, -, -, -⟩ := h.r_bounds hr hrp
  obtain ⟨hm1, hm2⟩ := h.local_mass x hr hrp
  set Q := boxAbout Λ x.1 (6 * r) with hQ
  have h1 : nrm Λ (mulc (cut 3 r x) (w - fun _ => u₀)) ≤ nrm Q (w - fun _ => u₀) := by
    refine nrm_mulc_le (cut_nonneg _ _ _) (cut_le_one _ _ _) (fun y hy => ?_) _
    have := lt_of_cut_ne_zero (lt_of_lt_of_le one_pos hr1) hy
    exact mem_of_supDist_le (by linarith)
  have h2 : nrm Q (w - fun _ => u₀) ≤ nrm Q w + 27 * nrm Q (smo J S *ᵥ w) := by
    refine (nrm_sub_le _ _ _).trans (add_le_add le_rfl ?_)
    rw [nrm_const (boxAbout_subset _ _)]
    exact hu
  have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) (Real.sqrt_nonneg (smoothingRatio J Jp))
  rw [mul_add, mul_left_comm (√(smoothingRatio J Jp)) 27] at h3
  linarith

/-- The `b₊ 𝒫` term, by the range of `𝒫`. -/
lemma Setup.formP_le (h : Setup cstar a n J Jp D η S T Y f w) (x : Λ) {r : ℝ} (hr : J ^ 10 ≤ r) (hrp : r ≤ Jp)
    (u₀ : ℂ) (hu : √(boxAbout Λ x.1 (6 * r)).card * ‖u₀‖ ≤ 27 * nrm (boxAbout Λ x.1 (6 * r)) (smo J S *ᵥ w)) :
    smoothingRatio J Jp * ‖star (mulc (cut 3 r x) (w - fun _ => u₀)) ⬝ᵥ (formP T *ᵥ w)‖ ≤
      63 * massConst cstar ^ 2 * (r / Jp) := by
  obtain ⟨hr1, -, hDr, -⟩ := h.r_bounds hr hrp
  have hr0 : 0 < r := lt_of_lt_of_le one_pos hr1
  have hsrc := h.source_le x hr hrp u₀ hu
  obtain ⟨-, hm2⟩ := h.local_mass x hr hrp
  set Q := boxAbout Λ x.1 (6 * r) with hQ
  set z := mulc (cut 3 r x) (w - fun _ => u₀) with hz
  set χ : Λ → ℝ := fun y => if y.1 ∈ Q then 1 else 0 with hχ
  have e : star z ⬝ᵥ (formP T *ᵥ w) = star (T *ᵥ z) ⬝ᵥ (T *ᵥ mulc χ w) := by
    rw [form_formP h.Treal]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : (supDist x.1 y.1 : ℝ) ≤ 4 * r
    · congr 1
      refine h.Tloc _ _ y fun y' hy' => ?_
      have h1 : y'.1 ∈ Q := by
        refine mem_of_supDist_le ?_
        have h2 : (supDist x.1 y'.1 : ℝ) ≤ supDist x.1 y.1 + supDist y.1 y'.1 := by
          exact_mod_cast QD.Lib.Walk.supDist_triangle x.1 y.1 y'.1
        linarith
      simp [mulc, hχ, h1]
    · have h0 : (T *ᵥ z) y = 0 := by
        have h1 : (T *ᵥ z) y = (T *ᵥ 0) y := by
          refine h.Tloc _ _ y fun y' hy' => ?_
          have h2 : (supDist x.1 y.1 : ℝ) ≤ supDist x.1 y'.1 + supDist y.1 y'.1 := by
            have := QD.Lib.Walk.supDist_triangle x.1 y'.1 y.1
            rw [QD.Lib.SupDist.supDist_comm y'.1 y.1] at this
            exact_mod_cast this
          have h3 : cut 3 r x y' = 0 := by
            by_contra h3
            have := lt_of_cut_ne_zero hr0 h3
            exact hy (by linarith)
          simp [hz, mulc, h3]
        rw [h1, Matrix.mulVec_zero, Pi.zero_apply]
      rw [Pi.star_apply, h0, star_zero, zero_mul, zero_mul]
  have hTn : ‖T‖ ≤ 3 / 2 := by
    have h1 := norm_le_norm_add_norm_sub' T 1
    have h2 := norm_one_le_one (n := Λ)
    linarith [h.Tnorm]
  have hTv : ∀ v : Λ → ℂ, √(QD.Lib.Smooth.sq (T *ᵥ v)) ≤ 3 / 2 * √(QD.Lib.Smooth.sq v) := fun v =>
    (norm_toLp_mulVec_le T v).trans (mul_le_mul_of_nonneg_right hTn (Real.sqrt_nonneg _))
  have hχw : √(QD.Lib.Smooth.sq (mulc χ w)) ≤ nrm Q w := by
    rw [← nrm_all]
    refine nrm_mulc_le (fun y => ?_) (fun y => ?_) (fun y hy => ?_) w
    · simp only [hχ]; split_ifs <;> norm_num
    · simp only [hχ]; split_ifs <;> norm_num
    · by_contra h1
      exact hy (ite_eq_right h1)
  have h1 : ‖star z ⬝ᵥ (formP T *ᵥ w)‖ ≤ (3 / 2 * nrm Λ z) * (3 / 2 * nrm Q w) := by
    rw [e, nrm_all]
    refine (norm_dot_le _ _).trans (mul_le_mul (hTv z) ?_ (Real.sqrt_nonneg _) (by positivity))
    exact (hTv _).trans (mul_le_mul_of_nonneg_left hχw (by norm_num))
  set b := smoothingRatio J Jp with hb
  have hb0 : 0 ≤ b := h.bp_pos.le
  have hq : r / Jp ≤ 1 := div_le_one_of_le₀ hrp (zero_le_one.trans h.Jp1)
  have hq0 : 0 ≤ r / Jp := div_nonneg hr0.le (zero_le_one.trans h.Jp1)
  have hC : 0 ≤ massConst cstar := by unfold massConst; positivity
  have h2 := mul_le_mul hsrc hm2 (mul_nonneg (Real.sqrt_nonneg _) (nrm_nonneg _ _))
    (mul_nonneg (mul_nonneg (by norm_num) hC) hq0)
  have e2 : √b * nrm Λ z * (√b * nrm Q w) = b * (nrm Λ z * nrm Q w) := by
    rw [mul_mul_mul_comm, Real.mul_self_sqrt hb0]
  rw [e2] at h2
  have h3 := mul_le_mul_of_nonneg_left h1 hb0
  have h4 : massConst cstar ^ 2 * (r / Jp) ^ 2 ≤ massConst cstar ^ 2 * (r / Jp) :=
    mul_le_mul_of_nonneg_left (pow_le_of_le_one hq0 hq two_ne_zero) (_root_.sq_nonneg _)
  nlinarith

/-- The error term `z^*(𝒞 - Φ)w`. -/
lemma Setup.error_le (h : Setup cstar a n J Jp D η S T Y f w) (x : Λ) {r : ℝ} (hr : J ^ 10 ≤ r) (hrp : r ≤ Jp)
    (u₀ : ℂ) (hu6 : nrm (boxAbout Λ x.1 (6 * r)) (smo J S *ᵥ w - fun _ => u₀) ≤
      2000 * r * √(gradNormSqOn (boxAbout Λ x.1 (6 * r)) (smo J S *ᵥ w)))
    (hu : √(boxAbout Λ x.1 (6 * r)).card * ‖u₀‖ ≤ 27 * nrm (boxAbout Λ x.1 (6 * r)) (smo J S *ᵥ w)) :
    ‖star (mulc (cut 3 r x) (w - fun _ => u₀)) ⬝ᵥ (Y *ᵥ w)‖ ≤
      η * (2 * 10 ^ 7 * localEnergy J (smoothingRatio J Jp) S w (boxAbout Λ x.1 (6 * r))) + r / Jp := by
  obtain ⟨hr1, -, -, hrn⟩ := h.r_bounds hr hrp
  have hr0 : 0 < r := lt_of_lt_of_le one_pos hr1
  set Q := boxAbout Λ x.1 (6 * r) with hQ
  set w' := smo J S *ᵥ w with hw'
  set g : Λ → ℂ := w - fun _ => u₀ with hg
  set ψ := cut 3 r x with hψ
  set φ := cut 5 r x with hφ
  set z := mulc ψ g with hz
  set v₁ := mulc φ g with hv₁
  set v₂ := mulc (fun y => 1 - φ y) g with hv₂
  have hYg : Y *ᵥ w = Y *ᵥ v₁ + Y *ᵥ v₂ := by
    have h1 : Y *ᵥ (fun _ => u₀) = 0 := by
      have e : (fun _ : Λ => u₀) = u₀ • (fun _ => (1 : ℂ)) := by
        funext y
        simp
      rw [e, Matrix.mulVec_smul, h.Yone, smul_zero]
    have h2 : v₁ + v₂ = g := by
      funext y
      simp only [hv₁, hv₂, mulc, Pi.add_apply]
      push_cast
      ring
    rw [← Matrix.mulVec_add, h2, hg, Matrix.mulVec_sub, h1, sub_zero]
  have hE : ∀ (χ : Λ → ℝ), (∀ y, 0 ≤ χ y) → (∀ y, χ y ≤ 1) → (∀ p ∈ bonds Λ, |χ p.2 - χ p.1| ≤ 1 / r) →
      (∀ y, χ y ≠ 0 → (supDist x.1 y.1 : ℝ) ≤ 5 * r) → formLen (phi J S) (mulc χ g) ^ 2 ≤
        2 * 10 ^ 7 * localEnergy J (smoothingRatio J Jp) S w Q := fun χ h0 h1 h2 h3 =>
    h.cutoff_energy x hr1 u₀ hu6 χ h0 h1 h2 h3
  have hz2 := hE ψ (cut_nonneg _ _ _) (cut_le_one _ _ _) (fun p hp => cut_lipschitz 3 hr0 x hp)
    (fun y hy => (lt_of_cut_ne_zero hr0 hy).le.trans (by linarith))
  have hv2 := hE φ (cut_nonneg _ _ _) (cut_le_one _ _ _) (fun p hp => cut_lipschitz 5 hr0 x hp)
    (fun y hy => (lt_of_cut_ne_zero hr0 hy).le)
  rw [← hz] at hz2
  rw [← hv₁] at hv2
  have hnear : ‖star z ⬝ᵥ (Y *ᵥ v₁)‖ ≤ η * (2 * 10 ^ 7 * localEnergy J (smoothingRatio J Jp) S w Q) := by
    refine (h.Yform z v₁).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ h.eta0
    nlinarith [two_mul_le_add_sq (formLen (phi J S) z) (formLen (phi J S) v₁)]
  have hfar : ‖star z ⬝ᵥ (Y *ᵥ v₂)‖ ≤ r / Jp := by
    have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hrn
    have h1 : ‖star z ⬝ᵥ (Y *ᵥ v₂)‖ ≤ ((n : ℝ) ^ 30)⁻¹ * ((∑ y, ‖z y‖) * ∑ y, ‖v₂ y‖) := by
      refine norm_form_le_of_entries Y z v₂ fun y y' hy hy' => h.Yfar y y' ?_
      have h1 : ψ y ≠ 0 := fun h0 => hy (by simp [hz, mulc, h0])
      have h2 : φ y' ≠ 1 := fun h0 => hy' (by simp [hv₂, mulc, h0])
      have h3 := lt_of_cut_ne_zero hr0 h1
      have h4 : 4 * r < (supDist x.1 y'.1 : ℝ) := by
        by_contra h4
        exact h2 (cut_eq_one hr0 (by linarith [not_lt.1 h4]))
      have h5 : (supDist x.1 y'.1 : ℝ) ≤ supDist x.1 y.1 + supDist y.1 y'.1 := by
        exact_mod_cast QD.Lib.Walk.supDist_triangle x.1 y.1 y'.1
      linarith
    have hcard : √(Λ.card : ℝ) * √(Λ.card : ℝ) = (n : ℝ) ^ 3 := by
      rw [Real.mul_self_sqrt (Nat.cast_nonneg _), card_sites h]
    set N := √(QD.Lib.Smooth.sq g) with hN
    have hχ : ∀ χ : Λ → ℝ, (∀ y, 0 ≤ χ y) → (∀ y, χ y ≤ 1) → √(QD.Lib.Smooth.sq (mulc χ g)) ≤ N := by
      intro χ h0 h1
      rw [← nrm_all, hN, ← nrm_all]
      exact nrm_mulc_le h0 h1 (fun y _ => y.2) g
    have h2 : (∑ y, ‖z y‖) * ∑ y, ‖v₂ y‖ ≤ (n : ℝ) ^ 3 * N ^ 2 := by
      have e1 := (sum_norm_le z).trans (mul_le_mul_of_nonneg_left (hχ ψ (cut_nonneg _ _ _) (cut_le_one _ _ _))
        (Real.sqrt_nonneg _))
      have e2 := (sum_norm_le v₂).trans (mul_le_mul_of_nonneg_left
        (hχ (fun y => 1 - φ y) (fun y => sub_nonneg.2 (cut_le_one _ _ _ _))
          (fun y => sub_le_self _ (cut_nonneg _ _ _ _))) (Real.sqrt_nonneg _))
      refine (mul_le_mul e1 e2 (Finset.sum_nonneg fun _ _ => norm_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).trans_eq ?_
      rw [mul_mul_mul_comm, hcard, pow_two N]
    have hNle : N ^ 2 ≤ 12544 * (n : ℝ) ^ 5 := by
      obtain ⟨-, hmass, -⟩ := h.global
      have hw4 : nrm Λ w ≤ 4 * n := by
        rw [h.sqrt_bp, div_mul_eq_mul_div, div_le_iff₀ (lt_of_lt_of_le one_pos h.Jp1)] at hmass
        have h1 : 1 * nrm Λ w ≤ J * nrm Λ w := mul_le_mul_of_nonneg_right h.J1 (nrm_nonneg _ _)
        have h2 := h.Jpn
        linarith
      have h1le : (1 : ℝ) ≤ n := h.Jp1.trans h.Jpn
      have hu0 : ‖u₀‖ ≤ 27 * nrm Λ w := by
        have hxQ : x.1 ∈ Q := mem_of_supDist_le (by simp [QD.Lib.Walk.supDist_self, hr0.le])
        have h1 : 1 ≤ √(Q.card : ℝ) := by
          rw [Real.one_le_sqrt]
          exact_mod_cast Finset.card_pos.2 ⟨_, hxQ⟩
        have h2 : nrm Q w' ≤ nrm Λ w := by
          refine (nrm_mono (boxAbout_subset _ _) _).trans ?_
          rw [nrm_all, nrm_all]
          exact Real.sqrt_le_sqrt (sq_smo_le h.walk J w)
        have h3 := le_mul_of_one_le_left (norm_nonneg u₀) h1
        linarith
      have hsn : 1 ≤ √((n : ℝ) ^ 3) := Real.one_le_sqrt.2 (one_le_pow₀ h1le)
      have hNb : N ≤ 112 * n * √((n : ℝ) ^ 3) := by
        have h1 : N ≤ nrm Λ w + √((n : ℝ) ^ 3) * ‖u₀‖ := by
          rw [hN, ← nrm_all, hg]
          refine (nrm_sub_le _ _ _).trans_eq ?_
          rw [nrm_const (Finset.Subset.refl _), card_sites h]
        have h2 := mul_le_mul_of_nonneg_left (hu0.trans (mul_le_mul_of_nonneg_left hw4 (by norm_num)))
          (Real.sqrt_nonneg ((n : ℝ) ^ 3))
        have h3 : (n : ℝ) * 1 ≤ n * √((n : ℝ) ^ 3) := mul_le_mul_of_nonneg_left hsn (Nat.cast_nonneg _)
        linarith
      refine (pow_le_pow_left₀ (Real.sqrt_nonneg _) hNb 2).trans_eq ?_
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      ring
    have h3 : ((n : ℝ) ^ 30)⁻¹ * ((n : ℝ) ^ 3 * (12544 * (n : ℝ) ^ 5)) ≤ (n : ℝ)⁻¹ := by
      have h4 : (12544 : ℝ) ≤ (n : ℝ) ^ 21 := by
        have h5 : (2 : ℝ) ≤ n := by linarith
        exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h5 21)
      rw [inv_mul_le_iff₀ (by positivity), show (n : ℝ) ^ 30 * (n : ℝ)⁻¹ = (n : ℝ) ^ 8 * (n : ℝ) ^ 21 by
        field_simp]
      refine le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left h4 (by positivity))
    have h4 : (n : ℝ)⁻¹ ≤ r / Jp := by
      rw [inv_eq_one_div, div_le_div_iff₀ hn0 (lt_of_lt_of_le one_pos h.Jp1), one_mul]
      exact h.Jpn.trans (le_mul_of_one_le_left hn0.le hr1)
    refine h1.trans (le_trans ?_ (h3.trans h4))
    exact mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left hNle (by positivity))) (by positivity)
  rw [hYg, dotProduct_add]
  exact (norm_add_le _ _).trans (add_le_add hnear hfar)

/-- The factor `υ'` of the iteration. -/
@[expose] noncomputable def stepRate (cstar : ℝ) : ℝ := (10 ^ 11 + cstar / 2) / (10 ^ 11 + cstar)

/-- The constant of the source term in the iteration. -/
@[expose] noncomputable def stepConst (cstar : ℝ) : ℝ :=
  (56 * massConst cstar + 127 * massConst cstar ^ 2 + 1) / 10 ^ 11

/-- `ℰ_w(Q_r) ≤ υ' ℰ_w(Q_{6r}) + C r/J₊`. -/
lemma Setup.step (h : Setup cstar a n J Jp D η S T Y f w) (hη : η * (2 * 10 ^ 7) ≤ cstar / 2) (x : Λ) {r : ℝ}
    (hr : J ^ 10 ≤ r) (hrp : r ≤ Jp) :
    localEnergy J (smoothingRatio J Jp) S w (boxAbout Λ x.1 r) ≤
      stepRate cstar * localEnergy J (smoothingRatio J Jp) S w (boxAbout Λ x.1 (6 * r)) +
        stepConst cstar * (r / Jp) := by
  obtain ⟨hr1, hr2, -, hrn⟩ := h.r_bounds hr hrp
  have hr0 : 0 < r := lt_of_lt_of_le one_pos hr1
  set w' := smo J S *ᵥ w with hw'
  obtain ⟨u₀, huA, hu6, hu⟩ := annulus h.cube x hr1 hrn w'
  have hlow := h.lower x hr2 u₀ huA
  have hsrc := h.source_le x hr hrp u₀ hu
  have hP := h.formP_le x hr hrp u₀ hu
  have herr := h.error_le x hr hrp u₀ hu6 hu
  obtain ⟨-, hm2⟩ := h.local_mass x hr hrp
  rw [← hw'] at hlow
  set z := mulc (cut 3 r x) (w - fun _ => u₀) with hz
  set Q := boxAbout Λ x.1 r with hQ
  set Q6 := boxAbout Λ x.1 (6 * r) with hQ6
  set A := boxAbout Λ x.1 (4 * r) \ boxAbout Λ x.1 r with hA
  set b := smoothingRatio J Jp with hb
  have hb0 : 0 < b := h.bp_pos
  have hbh : b ≤ 1 / 2 := h.bp_le
  have hq : r / Jp ≤ 1 := div_le_one_of_le₀ hrp (zero_le_one.trans h.Jp1)
  have hq0 : 0 ≤ r / Jp := div_nonneg hr0.le (zero_le_one.trans h.Jp1)
  have hzf : ‖star z ⬝ᵥ f‖ ≤ nrm Λ z := by
    refine (norm_dot_le _ _).trans_eq ?_
    rw [h.one, Real.sqrt_one, mul_one, nrm_all]
  have heq : b * (star z ⬝ᵥ (formP T *ᵥ w)).re +
      (1 - b) * ((star z ⬝ᵥ (phi J S *ᵥ w)).re + (star z ⬝ᵥ (Y *ᵥ w)).re) = √b * (star z ⬝ᵥ f).re := by
    have h1 := congrArg (fun v => (star z ⬝ᵥ v).re) h.eq
    simp only [← hb] at h1
    rwa [smoothingW, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul, Matrix.add_mulVec, dotProduct_add, Complex.add_re] at h1
  have hre : (star z ⬝ᵥ (phi J S *ᵥ w)).re ≤
      2 * (√b * nrm Λ z + b * ‖star z ⬝ᵥ (formP T *ᵥ w)‖) + ‖star z ⬝ᵥ (Y *ᵥ w)‖ := by
    have h1 : √b * (star z ⬝ᵥ f).re ≤ √b * nrm Λ z :=
      mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans hzf) (Real.sqrt_nonneg _)
    have h2 : -(b * ‖star z ⬝ᵥ (formP T *ᵥ w)‖) ≤ b * (star z ⬝ᵥ (formP T *ᵥ w)).re := by
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (neg_le_of_abs_le (Complex.abs_re_le_norm _)) hb0.le
    have h3 := neg_le_of_abs_le (Complex.abs_re_le_norm (star z ⬝ᵥ (Y *ᵥ w)))
    have h4 : 0 ≤ √b * nrm Λ z := mul_nonneg (Real.sqrt_nonneg _) (nrm_nonneg _ _)
    have h5 : 0 ≤ b * ‖star z ⬝ᵥ (formP T *ᵥ w)‖ := mul_nonneg hb0.le (norm_nonneg _)
    by_contra hc
    have h6 : 2 * (√b * nrm Λ z + b * ‖star z ⬝ᵥ (formP T *ᵥ w)‖) <
        (star z ⬝ᵥ (phi J S *ᵥ w)).re + (star z ⬝ᵥ (Y *ᵥ w)).re := by
      linarith [not_le.1 hc]
    have h7 := mul_le_mul_of_nonneg_right (show (1 / 2 : ℝ) ≤ 1 - b by linarith)
      (le_trans (by positivity) h6.le)
    linarith
  set C := massConst cstar with hC
  have hC0 : 0 ≤ C := by rw [hC]; unfold massConst; positivity
  have hmassQ : b * siteNormSqOn Q w ≤ C ^ 2 * (r / Jp) := by
    have h1 : √b * nrm Q w ≤ C * (r / Jp) :=
      (mul_le_mul_of_nonneg_left (nrm_mono (boxAbout_mono (by linarith)) _) (Real.sqrt_nonneg _)).trans hm2
    have h2 := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (nrm_nonneg _ _)) h1 2
    rw [mul_pow, mul_pow, Real.sq_sqrt hb0.le, nrm_sq] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left (pow_le_of_le_one hq0 hq two_ne_zero) (_root_.sq_nonneg _))
  have hhole : localEnergy J b S w Q + localEnergy J b S w A ≤ localEnergy J b S w Q6 :=
    h.energy_add_le Finset.disjoint_sdiff (boxAbout_mono (by linarith))
      (Finset.sdiff_subset.trans (boxAbout_mono (by linarith)))
  have hen : localEnergy J b S w Q = siteNormSqOn Q (w - w') + b * siteNormSqOn Q w + J ^ 2 * gradNormSqOn Q w' := rfl
  have hc1 : cstar ≤ 1 := h.cs1.trans (by norm_num)
  have hc0 := h.cs0
  have h1 : cstar * localEnergy J b S w Q ≤ 10 ^ 11 * localEnergy J b S w A +
      cstar / 2 * localEnergy J b S w Q6 + (56 * C + 127 * C ^ 2 + 1) * (r / Jp) := by
    have h2 : cstar * siteNormSqOn Q (w - w') ≤ siteNormSqOn Q (w - w') :=
      mul_le_of_le_one_left (siteNormSqOn_nonneg _ _) hc1
    have h3 : cstar * (b * siteNormSqOn Q w) ≤ b * siteNormSqOn Q w :=
      mul_le_of_le_one_left (mul_nonneg hb0.le (siteNormSqOn_nonneg _ _)) hc1
    have h4 : 0 ≤ localEnergy J b S w Q6 := by
      refine le_trans ?_ (h.parts_le Q6)
      exact add_nonneg (siteNormSqOn_nonneg _ _) (mul_nonneg (_root_.sq_nonneg _) (gradNormSqOn_nonneg _ _))
    have h5 : η * (2 * 10 ^ 7 * localEnergy J b S w Q6) ≤ cstar / 2 * localEnergy J b S w Q6 := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hη h4
    rw [hen, mul_add, mul_add, ← mul_assoc cstar (J ^ 2)]
    linarith
  have h2 := mul_le_mul_of_nonneg_left (le_sub_iff_add_le'.2 hhole) (show (0 : ℝ) ≤ 10 ^ 11 by norm_num)
  have h3 : (10 ^ 11 + cstar) * localEnergy J b S w Q ≤
      (10 ^ 11 + cstar / 2) * localEnergy J b S w Q6 + (56 * C + 127 * C ^ 2 + 1) * (r / Jp) := by
    linarith
  have hden : (0 : ℝ) < 10 ^ 11 + cstar := by positivity
  have h4 : (56 * C + 127 * C ^ 2 + 1) * (r / Jp) / (10 ^ 11 + cstar) ≤ stepConst cstar * (r / Jp) := by
    rw [stepConst, ← hC, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (mul_nonneg (by positivity) hq0) (by norm_num) (by linarith)
  refine le_trans ?_ (add_le_add le_rfl h4)
  rw [stepRate, div_mul_eq_mul_div, ← add_div, le_div_iff₀ hden, mul_comm]
  exact h3

end QD.M9Energy
