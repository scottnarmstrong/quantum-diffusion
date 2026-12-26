module

public import QD.Lib.SmoothBoxes
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Library: cutoffs, coercivity of `𝒲` and the energies `ℰ_w(Q)`

proof of Lemma 14.11: the cutoffs and the bound of the `Φ` energies of the cut-off test vectors by the local
energy, coercivity of `𝒲 = b₊𝒫 + (1 - b₊)𝒞` and the global bound `ℰ_w(Λ) ≤ C`.
-/

public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

open QD.Lib.RelNormForms

namespace QD.Lib.Smooth

variable {a : Fin 3 → ℤ} {n : ℕ} {Λ : Finset (Fin 3 → ℤ)}

/-- The product of a cutoff and a site vector. -/
@[expose] noncomputable def mulc (χ : Λ → ℝ) (g : Λ → ℂ) : Λ → ℂ := fun y => (χ y : ℂ) * g y

/-- The cutoff `max 0 (min 1 (k - |y - x|_∞ / r))`. -/
@[expose] noncomputable def cut (k r : ℝ) (x y : Λ) : ℝ := max 0 (min 1 (k - supDist x.1 y.1 / r))

lemma cut_nonneg (k r : ℝ) (x y : Λ) : 0 ≤ cut k r x y := le_max_left _ _

lemma cut_le_one (k r : ℝ) (x y : Λ) : cut k r x y ≤ 1 := max_le zero_le_one (min_le_left _ _)

lemma cut_eq_one {k r : ℝ} (hr : 0 < r) {x y : Λ} (h : (supDist x.1 y.1 : ℝ) ≤ (k - 1) * r) : cut k r x y = 1 := by
  have h1 : (supDist x.1 y.1 : ℝ) / r ≤ k - 1 := (div_le_iff₀ hr).2 h
  rw [cut, min_eq_left (by linarith), max_eq_right zero_le_one]

lemma lt_of_cut_ne_zero {k r : ℝ} (hr : 0 < r) {x y : Λ} (h : cut k r x y ≠ 0) : (supDist x.1 y.1 : ℝ) < k * r := by
  by_contra h1
  have h2 : k ≤ (supDist x.1 y.1 : ℝ) / r := (le_div_iff₀ hr).2 (not_lt.1 h1)
  exact h (max_eq_left ((min_le_right _ _).trans (by linarith)))

lemma dist_bond (x : Λ) {p : Λ × Λ} (hp : p ∈ bonds Λ) :
    |(supDist x.1 p.2.1 : ℝ) - supDist x.1 p.1.1| ≤ 1 := by
  have h1 := supDist_le_one_of_bond hp
  have h2 := QD.Lib.Walk.supDist_triangle x.1 p.1.1 p.2.1
  have h3 := QD.Lib.Walk.supDist_triangle x.1 p.2.1 p.1.1
  rw [QD.Lib.SupDist.supDist_comm p.2.1 p.1.1] at h3
  have h4 : (supDist x.1 p.2.1 : ℝ) ≤ supDist x.1 p.1.1 + 1 := by exact_mod_cast h2.trans (by omega)
  have h5 : (supDist x.1 p.1.1 : ℝ) ≤ supDist x.1 p.2.1 + 1 := by exact_mod_cast h3.trans (by omega)
  rw [abs_le]
  constructor <;> linarith

lemma cut_lipschitz (k : ℝ) {r : ℝ} (hr : 0 < r) (x : Λ) {p : Λ × Λ} (hp : p ∈ bonds Λ) :
    |cut k r x p.2 - cut k r x p.1| ≤ 1 / r := by
  unfold cut
  rw [max_comm 0, max_comm 0]
  refine (abs_max_sub_max_le_abs _ _ (0 : ℝ)).trans ?_
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp [hr.le]) ?_)
  rw [sub_sub_sub_cancel_left, ← sub_div, abs_div, abs_of_pos hr, abs_sub_comm]
  exact div_le_div_of_nonneg_right (dist_bond x hp) hr.le

lemma mem_of_supDist_le {x y : Λ} {ρ : ℝ} (h : (supDist x.1 y.1 : ℝ) ≤ ρ) : y.1 ∈ boxAbout Λ x.1 ρ := by
  rw [boxAbout, Finset.mem_filter]
  exact ⟨y.2, h⟩

lemma supDist_le_of_mem {x : Fin 3 → ℤ} {y : Fin 3 → ℤ} {ρ : ℝ} (h : y ∈ boxAbout Λ x ρ) : (supDist x y : ℝ) ≤ ρ := by
  rw [boxAbout, Finset.mem_filter] at h
  exact h.2

/-- At most three bonds start at a site. -/
lemma sum_bonds_fst_le (Q : Finset (Fin 3 → ℤ)) (g : Λ → ℝ) (hg : ∀ y, 0 ≤ g y) :
    ∑ p ∈ (bonds Λ).filter (fun p => p.1.1 ∈ Q ∧ p.2.1 ∈ Q), g p.1 ≤
      3 * ∑ y ∈ Finset.univ.filter (fun y : Λ => y.1 ∈ Q), g y := by
  set F := (bonds Λ).filter (fun p => p.1.1 ∈ Q ∧ p.2.1 ∈ Q) with hF
  rw [Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to (g := Prod.fst)
    (t := Finset.univ.filter (fun y : Λ => y.1 ∈ Q)) (fun p hp => by
      rw [hF, Finset.mem_filter] at hp
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hp.2.1⟩)]
  refine Finset.sum_le_sum fun y _ => ?_
  have h1 : ∑ p ∈ F.filter (fun p => p.1 = y), g p.1 = (F.filter (fun p => p.1 = y)).card * g y := by
    rw [← nsmul_eq_mul]
    exact Finset.sum_eq_card_nsmul fun p hp => by rw [(Finset.mem_filter.1 hp).2]
  have h2 : (F.filter (fun p => p.1 = y)).card ≤ 3 := by
    have h3 : (F.filter (fun p => p.1 = y)).card ≤
        (Finset.univ.image fun i : Fin 3 => y.1 + coordVec i).card := by
      refine Finset.card_le_card_of_injOn (fun p => p.2.1) (fun p hp => ?_) (fun p hp q hq e => ?_)
      · obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
        obtain ⟨i, hi⟩ := mem_bonds.1 (Finset.mem_filter.1 hp1).1
        refine Finset.mem_image.2 ⟨i, Finset.mem_univ _, ?_⟩
        change y.1 + coordVec i = p.2.1
        rw [← hp2, hi]
      · have h4 := (Finset.mem_filter.1 hp).2
        have h5 := (Finset.mem_filter.1 hq).2
        exact Prod.ext (h4.trans h5.symm) (Subtype.ext e)
    exact h3.trans (Finset.card_image_le.trans_eq (by simp))
  rw [h1]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h2) (hg y)

/-- At most three bonds end at a site. -/
lemma sum_bonds_snd_le (Q : Finset (Fin 3 → ℤ)) (g : Λ → ℝ) (hg : ∀ y, 0 ≤ g y) :
    ∑ p ∈ (bonds Λ).filter (fun p => p.1.1 ∈ Q ∧ p.2.1 ∈ Q), g p.2 ≤
      3 * ∑ y ∈ Finset.univ.filter (fun y : Λ => y.1 ∈ Q), g y := by
  set F := (bonds Λ).filter (fun p => p.1.1 ∈ Q ∧ p.2.1 ∈ Q) with hF
  rw [Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to (g := Prod.snd)
    (t := Finset.univ.filter (fun y : Λ => y.1 ∈ Q)) (fun p hp => by
      rw [hF, Finset.mem_filter] at hp
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hp.2.2⟩)]
  refine Finset.sum_le_sum fun y _ => ?_
  have h1 : ∑ p ∈ F.filter (fun p => p.2 = y), g p.2 = (F.filter (fun p => p.2 = y)).card * g y := by
    rw [← nsmul_eq_mul]
    exact Finset.sum_eq_card_nsmul fun p hp => by rw [(Finset.mem_filter.1 hp).2]
  have h2 : (F.filter (fun p => p.2 = y)).card ≤ 3 := by
    have h3 : (F.filter (fun p => p.2 = y)).card ≤
        (Finset.univ.image fun i : Fin 3 => y.1 - coordVec i).card := by
      refine Finset.card_le_card_of_injOn (fun p => p.1.1) (fun p hp => ?_) (fun p hp q hq e => ?_)
      · obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
        obtain ⟨i, hi⟩ := mem_bonds.1 (Finset.mem_filter.1 hp1).1
        refine Finset.mem_image.2 ⟨i, Finset.mem_univ _, ?_⟩
        change y.1 - coordVec i = p.1.1
        rw [← hp2, hi, add_sub_cancel_right]
      · have h4 := (Finset.mem_filter.1 hp).2
        have h5 := (Finset.mem_filter.1 hq).2
        exact Prod.ext (Subtype.ext e) (h4.trans h5.symm)
    exact h3.trans (Finset.card_image_le.trans_eq (by simp))
  rw [h1]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h2) (hg y)

lemma gradNormSqOn_sub_const (Q : Finset (Fin 3 → ℤ)) (u : Λ → ℂ) (c : ℂ) :
    gradNormSqOn Q (u - fun _ => c) = gradNormSqOn Q u := by
  simp only [gradNormSqOn, Pi.sub_apply, sub_sub_sub_cancel_right]

lemma siteNormSqOn_le_of_nrm {Q Q' : Finset (Fin 3 → ℤ)} {u v : Λ → ℂ} {C : ℝ}
    (h : nrm Q u ≤ C * √(gradNormSqOn Q' v)) : siteNormSqOn Q u ≤ C ^ 2 * gradNormSqOn Q' v := by
  have h1 := pow_le_pow_left₀ (nrm_nonneg Q u) h 2
  rwa [nrm_sq, mul_pow, Real.sq_sqrt (gradNormSqOn_nonneg _ _)] at h1

/-- The parts of the local energy. -/
lemma parts_le {bp : ℝ} (hbp : 0 ≤ bp) (J : ℝ) (S : Matrix Λ Λ ℝ) (w : Λ → ℂ) (Q : Finset (Fin 3 → ℤ)) :
    siteNormSqOn Q (w - smo J S *ᵥ w) + J ^ 2 * gradNormSqOn Q (smo J S *ᵥ w) ≤ localEnergy J bp S w Q := by
  rw [localEnergy, smoothedPotential_eq]
  linarith [mul_nonneg hbp (siteNormSqOn_nonneg Q w)]

/-- The bound for the `Φ` energies of the test vectors. -/
lemma cutoff_energy {S : Matrix Λ Λ ℝ} (hS : IsWalk S) (hbond : ∀ p ∈ bonds Λ, S p.1 p.2 ≤ 1 / 2) (J : ℝ) {bp : ℝ}
    (hbp : 0 ≤ bp) (w : Λ → ℂ) (x : Λ) {r : ℝ} (hr : 1 ≤ r) (u₀ : ℂ)
    (hu : nrm (boxAbout Λ x.1 (6 * r)) (smo J S *ᵥ w - fun _ => u₀) ≤
      2000 * r * √(gradNormSqOn (boxAbout Λ x.1 (6 * r)) (smo J S *ᵥ w)))
    (χ : Λ → ℝ) (h0 : ∀ y, 0 ≤ χ y) (h1 : ∀ y, χ y ≤ 1) (hlip : ∀ p ∈ bonds Λ, |χ p.2 - χ p.1| ≤ 1 / r)
    (hsupp : ∀ y, χ y ≠ 0 → (supDist x.1 y.1 : ℝ) ≤ 5 * r) :
    formLen (phi J S) (mulc χ (w - fun _ => u₀)) ^ 2 ≤
      2 * 10 ^ 7 * localEnergy J bp S w (boxAbout Λ x.1 (6 * r)) := by
  set Q := boxAbout Λ x.1 (6 * r) with hQ
  set w' := smo J S *ᵥ w with hw'
  set k : Λ → ℂ := w' - fun _ => u₀ with hk
  have hr0 : 0 < r := lt_of_lt_of_le one_pos hr
  have hE := parts_le hbp J S w Q
  rw [← hw'] at hE
  have hA := siteNormSqOn_nonneg Q (w - w')
  have hB := mul_nonneg (_root_.sq_nonneg J) (gradNormSqOn_nonneg Q w')
  rw [formLen, Real.sq_sqrt (phi_form_nonneg hS J _)]
  refine (phi_form_le hS J _ (mulc χ k)).trans ?_
  have e : mulc χ (w - fun _ => u₀) - mulc χ k = mulc χ (w - w') := by
    funext y
    simp only [mulc, hk, Pi.sub_apply]
    ring
  have hsq : sq (mulc χ (w - w')) ≤ siteNormSqOn Q (w - w') := by
    rw [siteNormSqOn, Finset.sum_filter]
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases hχ : χ y = 0
    · split_ifs <;> simp [mulc, hχ]
    have hy : y.1 ∈ Q := mem_of_supDist_le ((hsupp y hχ).trans (by linarith))
    rw [ite_eq_left hy]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [mulc, norm_mul, Complex.norm_real, Real.norm_of_nonneg (h0 y)]
    exact mul_le_of_le_one_left (norm_nonneg _) (h1 y)
  have hbond : ∀ p ∈ bonds Λ, S p.1 p.2 * ‖mulc χ k p.2 - mulc χ k p.1‖ ^ 2 ≤
      if p.1.1 ∈ Q ∧ p.2.1 ∈ Q then ‖k p.2 - k p.1‖ ^ 2 + 1 / r ^ 2 * ‖k p.1‖ ^ 2 else 0 := by
    intro p hp
    have hSp := hbond p hp
    by_cases hχ : χ p.1 = 0 ∧ χ p.2 = 0
    · have h0' : mulc χ k p.2 - mulc χ k p.1 = 0 := by simp [mulc, hχ.1, hχ.2]
      rw [h0', norm_zero, zero_pow two_ne_zero, mul_zero]
      split_ifs <;> positivity
    have hd := abs_le.1 (dist_bond x hp)
    have hmem : p.1.1 ∈ Q ∧ p.2.1 ∈ Q := by
      rcases not_and_or.1 hχ with h2 | h2
      · have := hsupp _ h2
        exact ⟨mem_of_supDist_le (by linarith), mem_of_supDist_le (by linarith [hd.2])⟩
      · have := hsupp _ h2
        exact ⟨mem_of_supDist_le (by linarith [hd.1]), mem_of_supDist_le (by linarith)⟩
    rw [ite_eq_left hmem]
    have e1 : mulc χ k p.2 - mulc χ k p.1 =
        (χ p.2 : ℂ) * (k p.2 - k p.1) + ((χ p.2 - χ p.1 : ℝ) : ℂ) * k p.1 := by
      simp only [mulc]
      push_cast
      ring
    have h3 : ‖mulc χ k p.2 - mulc χ k p.1‖ ≤ ‖k p.2 - k p.1‖ + 1 / r * ‖k p.1‖ := by
      rw [e1]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (h0 _)]
        exact mul_le_of_le_one_left (norm_nonneg _) (h1 _)
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hlip p hp) (norm_nonneg _)
    have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
    have h5 := add_sq_le (a := ‖k p.2 - k p.1‖) (b := 1 / r * ‖k p.1‖)
    have h6 : (1 / r * ‖k p.1‖) ^ 2 = 1 / r ^ 2 * ‖k p.1‖ ^ 2 := by ring
    refine (mul_le_mul hSp (h4.trans h5) (_root_.sq_nonneg _) (by norm_num)).trans_eq ?_
    rw [h6]
    ring
  have hd : dform S (mulc χ k) ≤ gradNormSqOn Q w' + 1 / r ^ 2 * (3 * siteNormSqOn Q k) := by
    refine (Finset.sum_le_sum hbond).trans ?_
    rw [← Finset.sum_filter, Finset.sum_add_distrib, ← gradNormSqOn_eq_bonds, ← Finset.mul_sum, hk,
      gradNormSqOn_sub_const]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (sum_bonds_fst_le Q (fun y => ‖k y‖ ^ 2) fun y => _root_.sq_nonneg _) (by positivity))
  have hk2 : siteNormSqOn Q k ≤ (2000 * r) ^ 2 * gradNormSqOn Q w' :=
    siteNormSqOn_le_of_nrm hu
  have hd2 : dform S (mulc χ k) ≤ 12000001 * gradNormSqOn Q w' := by
    refine hd.trans ?_
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk2 (by norm_num : (0 : ℝ) ≤ 3))
      (show (0 : ℝ) ≤ 1 / r ^ 2 by positivity)
    have h3 : 1 / r ^ 2 * (3 * ((2000 * r) ^ 2 * gradNormSqOn Q w')) = 12000000 * gradNormSqOn Q w' := by
      field_simp
      ring
    linarith
  rw [e]
  have h4 := mul_le_mul_of_nonneg_left hd2 (_root_.sq_nonneg J)
  linarith

lemma norm_toLp_mulVec_le (A : Matrix Λ Λ ℂ) (u : Λ → ℂ) :
    √(sq (A *ᵥ u)) ≤ ‖A‖ * √(sq u) := by
  have h := Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 u)
  rwa [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq] at h

variable {T : Matrix Λ Λ ℂ}

/-- `⟨g, 𝒫 h⟩ = ⟨T g, T h⟩` for a real transform. -/
lemma form_formP (hT : ∀ x y, (T x y).im = 0) (g h : Λ → ℂ) :
    star g ⬝ᵥ (formP T *ᵥ h) = star (T *ᵥ g) ⬝ᵥ (T *ᵥ h) := by
  have e : Tᴴ = Tᵀ := by
    ext x y
    rw [Matrix.conjTranspose_apply, Matrix.transpose_apply, Complex.star_def, Complex.conj_eq_iff_im]
    exact hT y x
  rw [formP, ← e, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec]

/-- `b‖w‖² + ‖w‖_Φ² ≤ 4 Re ⟨w, 𝒲 w⟩` for `𝒲 = b𝒫 + (1 - b)(Φ + Y)`, with `Y` small relative to `Φ`. -/
lemma quarter_coercive {S : Matrix Λ Λ ℝ} (hS : IsWalk S) (J : ℝ) {b η : ℝ} {T Y : Matrix Λ Λ ℂ} (hb0 : 0 ≤ b)
    (hbh : b ≤ 1 / 2) (hT : ∀ x y, (T x y).im = 0) (hTn : ‖T - 1‖ ≤ 1 / 2) (w : Λ → ℂ) (hη : η ≤ 1 / 2)
    (hYw : ‖star w ⬝ᵥ (Y *ᵥ w)‖ ≤ η * formLen (phi J S) w * formLen (phi J S) w) :
    (b * sq w + formLen (phi J S) w ^ 2) / 4 ≤ (star w ⬝ᵥ (smoothingW b (formP T) (phi J S + Y) *ᵥ w)).re := by
  set L := formLen (phi J S) w with hL
  have hL2 : L ^ 2 = (star w ⬝ᵥ (phi J S *ᵥ w)).re := Real.sq_sqrt (phi_form_nonneg hS J w)
  have hP : sq w / 4 ≤ (star w ⬝ᵥ (formP T *ᵥ w)).re := by
    rw [form_formP hT, re_star_dot_self]
    have h1 : √(sq w) ≤ √(sq (T *ᵥ w)) + 1 / 2 * √(sq w) := by
      have e : w = T *ᵥ w - (T - 1) *ᵥ w := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_sub_cancel]
      have h2 := nrm_sub_le Λ (T *ᵥ w) ((T - 1) *ᵥ w)
      rw [← e] at h2
      simp only [nrm, siteNormSqOn_all] at h2
      exact h2.trans (add_le_add le_rfl ((norm_toLp_mulVec_le _ _).trans
        (mul_le_mul_of_nonneg_right hTn (Real.sqrt_nonneg _))))
    have h3 : √(sq w) / 2 ≤ √(sq (T *ᵥ w)) := by linarith
    have h4 := pow_le_pow_left₀ (by positivity) h3 2
    rw [div_pow, Real.sq_sqrt (sq_nonneg' _), Real.sq_sqrt (sq_nonneg' _)] at h4
    linarith
  have hY : |(star w ⬝ᵥ (Y *ᵥ w)).re| ≤ L ^ 2 / 2 := by
    refine (Complex.abs_re_le_norm _).trans (hYw.trans ?_)
    nlinarith [mul_le_mul_of_nonneg_right hη (_root_.sq_nonneg L)]
  have hre : (star w ⬝ᵥ (smoothingW b (formP T) (phi J S + Y) *ᵥ w)).re =
      b * (star w ⬝ᵥ (formP T *ᵥ w)).re + (1 - b) * (L ^ 2 + (star w ⬝ᵥ (Y *ᵥ w)).re) := by
    rw [smoothingW, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
      Matrix.add_mulVec, dotProduct_add, Complex.add_re, hL2]
  rw [hre]
  have h1 := mul_le_mul_of_nonneg_left hP hb0
  have h2 : L ^ 2 / 2 ≤ L ^ 2 + (star w ⬝ᵥ (Y *ᵥ w)).re := by linarith [(abs_le.1 hY).1]
  have h3 := mul_le_mul (show (1 / 2 : ℝ) ≤ 1 - b by linarith) h2 (by positivity) (by linarith)
  linarith

/-- Coercivity of a solution of `𝒲 w = √b f`, `‖f‖ = 1`: `b‖w‖² + ‖w‖_Φ² ≤ 16`. -/
lemma coercive {S : Matrix Λ Λ ℝ} (hS : IsWalk S) (J : ℝ) {b η : ℝ} {T Y : Matrix Λ Λ ℂ} {f w : Λ → ℂ} (hb0 : 0 < b)
    (hbh : b ≤ 1 / 2) (hT : ∀ x y, (T x y).im = 0) (hTn : ‖T - 1‖ ≤ 1 / 2) (hη : η ≤ 1 / 2)
    (hY : ∀ g h : Λ → ℂ, ‖star g ⬝ᵥ (Y *ᵥ h)‖ ≤ η * formLen (phi J S) g * formLen (phi J S) h)
    (heq : smoothingW b (formP T) (phi J S + Y) *ᵥ w = (Real.sqrt b : ℂ) • f) (hf : sq f = 1) :
    b * sq w + formLen (phi J S) w ^ 2 ≤ 16 := by
  have hlow := quarter_coercive hS J hb0.le hbh hT hTn w hη (hY w w)
  have hup : (star w ⬝ᵥ (smoothingW b (formP T) (phi J S + Y) *ᵥ w)).re ≤ √(b * sq w) := by
    rw [heq, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul, Real.sqrt_mul hb0.le]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    refine (Complex.re_le_norm _).trans ?_
    have h1 := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 w) (WithLp.toLp 2 f)
    rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq] at h1
    refine h1.trans_eq ?_
    change √(sq w) * √(sq f) = √(sq w)
    rw [hf, Real.sqrt_one, mul_one]
  have h1 := hlow.trans hup
  set L := formLen (phi J S) w with hL
  set A := b * sq w + L ^ 2 with hA
  have hA0 : 0 ≤ A := add_nonneg (mul_nonneg hb0.le (sq_nonneg' _)) (_root_.sq_nonneg _)
  have h2 : √(b * sq w) ≤ √A := Real.sqrt_le_sqrt (le_add_of_nonneg_right (_root_.sq_nonneg _))
  have h3 : A ≤ 4 * √A := by linarith
  have h4 := Real.sq_sqrt hA0
  nlinarith [Real.sqrt_nonneg A]

/-- The global energy bound `ℰ_w(Λ) ≤ 16/c_*` from coercivity. -/
lemma energy_le {S : Matrix Λ Λ ℝ} (hS : IsWalk S) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1)
    (hbond : ∀ p ∈ bonds Λ, cstar ≤ S p.1 p.2) (J : ℝ) {b : ℝ} (hb : 0 ≤ b) (w : Λ → ℂ)
    (h1 : b * sq w + formLen (phi J S) w ^ 2 ≤ 16) : localEnergy J b S w Λ ≤ 16 / cstar := by
  set w' := smo J S *ᵥ w with hw'
  have h2 : formLen (phi J S) w ^ 2 = sq (w - w') + J ^ 2 * dform S w' := by
    rw [formLen, Real.sq_sqrt (phi_form_nonneg hS J w), phi_form_eq hS]
  have h3 : cstar * gradNormSqOn Λ w' ≤ dform S w' := by
    rw [gradNormSqOn_eq_bonds, Finset.filter_true_of_mem (fun p _ => ⟨p.1.2, p.2.2⟩), Finset.mul_sum]
    exact Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_right (hbond p hp) (_root_.sq_nonneg _)
  rw [localEnergy, smoothedPotential_eq, ← hw', siteNormSqOn_all, siteNormSqOn_all, le_div_iff₀ hc0]
  have h4 := mul_le_mul_of_nonneg_left h3 (_root_.sq_nonneg J)
  have h5 : 0 ≤ b * sq w := mul_nonneg hb (sq_nonneg' _)
  have h6 := mul_le_of_le_one_right (sq_nonneg' (w - w')) hc1
  have h7 := mul_le_of_le_one_right h5 hc1
  nlinarith

end QD.Lib.Smooth
