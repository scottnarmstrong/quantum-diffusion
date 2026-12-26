module

public import QD.Statements.M2.M2Boxes
public import QD.Statements.M2.M2FloorClaim
import QD.Lib.Box
public import QD.Lib.Walk
import QD.Lib.DirichletForms
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import QD.Lib.BoxPoincare

/-!
# Proof of Lemma 6.8, localization in the relative norm
-/

public section

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ENNReal

namespace QD.M2Boxes

open QD.Lib.Box QD.Lib.DirichletForms QD.Lib.BoxPoincare

variable {Λ : Finset (Fin 3 → ℤ)}

/-- The extension of a site function by zero. -/
noncomputable def ext0 (f : Λ → ℂ) : (Fin 3 → ℤ) → ℂ :=
  fun z => if h : z ∈ Λ then f ⟨z, h⟩ else 0

lemma ext0_apply (f : Λ → ℂ) (x : Λ) : ext0 f x.1 = f x := by
  simp [ext0, x.2]

lemma sum_filter_sites {M : Type*} [AddCommMonoid M] {Q : Finset (Fin 3 → ℤ)} (hQ : Q ⊆ Λ)
    (φ : (Fin 3 → ℤ) → M) : ∑ x : Λ with x.1 ∈ Q, φ x.1 = ∑ z ∈ Q, φ z := by
  rw [Finset.sum_filter, Finset.sum_coe_sort Λ (fun z => if z ∈ Q then φ z else 0), Finset.sum_ite_mem,
    Finset.inter_eq_right.2 hQ]

/-- The energy of the bonds of `Λ` with base point `z`. -/
noncomputable def siteSq (Λ : Finset (Fin 3 → ℤ)) (F : (Fin 3 → ℤ) → ℂ) (z : Fin 3 → ℤ) : ℝ :=
  ∑ k, if z + Pi.single k 1 ∈ Λ then bondSq F k z else 0

lemma siteSq_nonneg (F : (Fin 3 → ℤ) → ℂ) (z : Fin 3 → ℤ) : 0 ≤ siteSq Λ F z :=
  Finset.sum_nonneg fun k _ => by
    split_ifs
    exacts [bondSq_nonneg F k z, le_rfl]

lemma bonds_le_form {cstar : ℝ} {c : Cond} (hc : ∀ x j, cstar ≤ c x j)
    (g : Λ → ℂ) :
    cstar * ∑ z ∈ Λ, siteSq Λ (ext0 g) z ≤
      (star g ⬝ᵥ ((1 - cplx (walkMatrix c Λ)) *ᵥ g)).re := by
  set T : Λ → Λ → Fin 3 → ℝ := fun x y k =>
    (if y.1 = x.1 + Pi.single k 1 then cstar * ‖g x - g y‖ ^ 2 else 0) +
      (if x.1 = y.1 + Pi.single k 1 then cstar * ‖g x - g y‖ ^ 2 else 0) with hT
  have hle : ∀ x y, ∑ k, T x y k ≤ walkMatrix c Λ x y * ‖g x - g y‖ ^ 2 := by
    intro x y
    by_cases hxy : x = y
    · subst hxy
      simp [hT]
    · have hS : walkMatrix c Λ x y = c.bond x.1 y.1 := by
        simp [walkMatrix, hxy]
      rw [hS, Cond.bond, Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ => ?_
      simp only [hT, coordVec, add_mul]
      refine add_le_add ?_ ?_
      · by_cases h : y.1 = x.1 + Pi.single k 1
        · simp only [h, ↓reduceIte]
          exact mul_le_mul_of_nonneg_right (hc _ _) (sq_nonneg _)
        · simp only [h, ↓reduceIte, zero_mul, le_refl]
      · by_cases h : x.1 = y.1 + Pi.single k 1
        · simp only [h, ↓reduceIte]
          exact mul_le_mul_of_nonneg_right (hc _ _) (sq_nonneg _)
        · simp only [h, ↓reduceIte, zero_mul, le_refl]
  have hone : ∀ (x : Λ) (k : Fin 3), (∑ y : Λ, if y.1 = x.1 + Pi.single k 1 then cstar * ‖g x - g y‖ ^ 2 else 0) =
      cstar * if x.1 + Pi.single k 1 ∈ Λ then bondSq (ext0 g) k x.1 else 0 := by
    intro x k
    by_cases h : x.1 + Pi.single k 1 ∈ Λ
    · rw [ite_eq_left h, Finset.sum_eq_single (⟨_, h⟩ : Λ)]
      · rw [ite_eq_left rfl, bondSq, ext0_apply, norm_sub_rev]
        simp [ext0, h]
      · intro y _ hy
        exact ite_eq_right fun e => hy (Subtype.ext e)
      · exact fun h' => (h' (Finset.mem_univ _)).elim
    · rw [ite_eq_right h, mul_zero]
      refine Finset.sum_eq_zero fun y _ => ite_eq_right fun e => h ?_
      exact e ▸ y.2
  have hA : ∑ x : Λ, ∑ y : Λ, ∑ k, (if y.1 = x.1 + Pi.single k 1 then cstar * ‖g x - g y‖ ^ 2 else 0) =
      cstar * ∑ z ∈ Λ, siteSq Λ (ext0 g) z := by
    rw [← Finset.sum_coe_sort Λ (siteSq Λ (ext0 g)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm, siteSq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => hone x k
  have hB : ∑ x : Λ, ∑ y : Λ, ∑ k, (if x.1 = y.1 + Pi.single k 1 then cstar * ‖g x - g y‖ ^ 2 else 0) =
      cstar * ∑ z ∈ Λ, siteSq Λ (ext0 g) z := by
    rw [← hA, Finset.sum_comm]
    simp_rw [norm_sub_rev]
  have htot : ∑ x, ∑ y, ∑ k, T x y k = 2 * (cstar * ∑ z ∈ Λ, siteSq Λ (ext0 g) z) := by
    simp only [hT, Finset.sum_add_distrib]
    rw [hA, hB]
    ring
  have h := Finset.sum_le_sum (s := Finset.univ) fun x _ =>
    Finset.sum_le_sum (s := Finset.univ) fun y _ => hle x y
  rw [htot, dirichlet_eq _ (fun x y => QD.Lib.Walk.walkMatrix_symm x y)
    (fun x => QD.Lib.Walk.walkMatrix_row_sum x)] at h
  linarith

/-- The spectral split of `f` at `r⁻²` for `1 - S`. -/
lemma spectral_split {L : Matrix Λ Λ ℂ} (hL : L.PosSemidef) {r : ℝ} (hr : 0 < r) (f : Λ → ℂ) :
    ∃ g h : Λ → ℂ, f = g + h ∧ (star f ⬝ᵥ (cfc (fun u : ℝ => min 1 (r ^ 2 * u)) L *ᵥ f)).re =
      ∑ x, ‖h x‖ ^ 2 + r ^ 2 * (star g ⬝ᵥ (L *ᵥ g)).re := by
  have hsa : IsSelfAdjoint L := hL.isHermitian
  have hcont : ∀ φ : ℝ → ℝ, ContinuousOn φ (spectrum ℝ L) := fun φ =>
    (Matrix.finite_real_spectrum (A := L)).continuousOn φ
  set χ : ℝ → ℝ := fun u => if u ≤ (r ^ 2)⁻¹ then 1 else 0 with hχ
  set P := cfc χ L with hP
  set R := cfc (fun u => 1 - χ u) L with hR
  have hPh : Pᴴ = P := (cfc_predicate χ L : IsSelfAdjoint (cfc χ L))
  have hRh : Rᴴ = R := (cfc_predicate (fun u => 1 - χ u) L : IsSelfAdjoint (cfc (fun u => 1 - χ u) L))
  have hRP : R = 1 - P := by
    rw [hR, cfc_sub (fun _ => (1 : ℝ)) χ L (hcont _) (hcont _), cfc_const_one ℝ L hsa]
  have hdec : cfc (fun u : ℝ => min 1 (r ^ 2 * u)) L = Rᴴ * R + ((r ^ 2 : ℝ) : ℂ) • (Pᴴ * L * P) := by
    have hPLP : P * L * P = cfc (fun u => χ u * u * χ u) L := by
      rw [cfc_mul (fun u => χ u * u) χ L (hcont _) (hcont _), cfc_mul χ (fun u => u) L (hcont _) (hcont _),
        cfc_id' ℝ L hsa]
    rw [hPh, hRh, hPLP, Complex.coe_smul, ← cfc_smul (r ^ 2) _ L (hcont _), hR,
      ← cfc_mul _ _ L (hcont _) (hcont _), ← cfc_add L _ _ (hcont _) (hcont _)]
    refine cfc_congr fun u _ => ?_
    have hr2 : 0 < r ^ 2 := pow_pos hr 2
    simp only [hχ, smul_eq_mul]
    split_ifs with h
    · have : r ^ 2 * u ≤ 1 := by
        have := mul_le_mul_of_nonneg_left h hr2.le
        rwa [mul_inv_cancel₀ hr2.ne'] at this
      rw [min_eq_right this]
      ring
    · have : 1 ≤ r ^ 2 * u := by
        have := mul_le_mul_of_nonneg_left (not_le.1 h).le hr2.le
        rwa [mul_inv_cancel₀ hr2.ne'] at this
      rw [min_eq_left this]
      ring
  have hquad : ∀ (A B : Matrix Λ Λ ℂ), star f ⬝ᵥ ((Aᴴ * B * A) *ᵥ f) = star (A *ᵥ f) ⬝ᵥ (B *ᵥ (A *ᵥ f)) := by
    intro A B
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
  refine ⟨P *ᵥ f, R *ᵥ f, ?_, ?_⟩
  · rw [hRP, Matrix.sub_mulVec, Matrix.one_mulVec]
    abel
  · have h1 : star f ⬝ᵥ ((Rᴴ * R) *ᵥ f) = star (R *ᵥ f) ⬝ᵥ (R *ᵥ f) := by
      simpa using hquad R 1
    rw [hdec, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, h1, hquad,
      Complex.add_re, smul_eq_mul, Complex.re_ofReal_mul]
    congr 1
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Complex.sq_norm, Complex.normSq_apply, RCLike.star_def, Complex.mul_re, Complex.conj_re,
      Complex.conj_im]
    ring

lemma poincare_complex {cstar c₁ : ℝ} (hc0 : 0 < cstar) (hc₁ : 0 < c₁) {c : Cond}
    (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {ℰ : Matrix Λ Λ ℂ} {r : ℝ} (hr : 0 < r)
    (hE : IsEnergyFloor (walkMatrix c Λ) ℰ r c₁) {n' : ℝ} (hn : r ≤ n') {m : ℕ} {ι : Type} [Fintype ι]
    {Q : ι → Finset (Fin 3 → ℤ)} (hQ : ∀ i, IsBoxWithSidesAtMost n' (Q i) ∧ Q i ⊆ Λ)
    (hm : HasOverlapAtMost m Q) (f : Λ → ℂ) :
    ∑ i, ∑ z ∈ Q i, ‖ext0 f z - boxAvg (ext0 f) (Q i)‖ ^ 2 ≤
      (2 + 6 / cstar) / c₁ * m * (n' / r) ^ 2 * (star f ⬝ᵥ (ℰ *ᵥ f)).re := by
  have hnn : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  obtain ⟨-, -, -, -, -, hL, -⟩ := QD.Lib.Walk.walkMatrix_facts (Λ := Λ) hnn hdeg
  obtain ⟨g, h, hfgh, hsplit⟩ := spectral_split hL hr f
  set Eg := (star g ⬝ᵥ ((1 - cplx (walkMatrix c Λ)) *ᵥ g)).re with hEg
  set H := ∑ x, ‖h x‖ ^ 2 with hH
  have hH0 : 0 ≤ H := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hEg0 : 0 ≤ Eg := hL.re_dotProduct_nonneg g
  have hfloor : c₁ * (H + r ^ 2 * Eg) ≤ (star f ⬝ᵥ (ℰ *ᵥ f)).re := by
    have h1 := hE.2.2.re_dotProduct_nonneg f
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, map_sub, smul_eq_mul,
      sub_nonneg, RCLike.re_to_complex, RCLike.re_to_complex, Complex.re_ofReal_mul, hsplit] at h1
    exact h1
  have hext : ∀ z, ext0 f z = ext0 g z + ext0 h z := by
    intro z
    unfold ext0
    split_ifs
    · rw [hfgh, Pi.add_apply]
    · rw [add_zero]
  have hbox : ∀ i, ∑ z ∈ Q i, ‖ext0 f z - boxAvg (ext0 f) (Q i)‖ ^ 2 ≤
      6 * n' ^ 2 * ∑ z ∈ Q i, siteSq Λ (ext0 g) z + 2 * ∑ z ∈ Q i, ‖ext0 h z‖ ^ 2 := by
    intro i
    obtain ⟨⟨lo, hi, hle, hQi, hside⟩, hsub⟩ := hQ i
    have hne : (Q i).Nonempty := hQi ▸ ⟨lo, Finset.mem_Icc.2 ⟨le_rfl, hle⟩⟩
    have hcard : ((Q i).card : ℂ) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
    set a := boxAvg (ext0 f) (Q i) with ha
    set b := boxAvg (ext0 g) (Q i) with hb
    -- the mean minimizes the square deviation
    have hmin : ∑ z ∈ Q i, ‖ext0 f z - a‖ ^ 2 ≤ ∑ z ∈ Q i, ‖ext0 f z - b‖ ^ 2 := by
      have h0 : ∑ z ∈ Q i, (ext0 f z - a) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ha, boxAvg, mul_div_cancel₀ _ hcard,
          sub_self]
      have hexp : ∀ z, ‖ext0 f z - b‖ ^ 2 = ‖ext0 f z - a‖ ^ 2 +
          2 * ((ext0 f z - a).re * (a - b).re + (ext0 f z - a).im * (a - b).im) + ‖a - b‖ ^ 2 := by
        intro z
        simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
        ring
      have hre : ∑ z ∈ Q i, (ext0 f z - a).re = 0 := by rw [← Complex.re_sum, h0, Complex.zero_re]
      have him : ∑ z ∈ Q i, (ext0 f z - a).im = 0 := by rw [← Complex.im_sum, h0, Complex.zero_im]
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum (a := (2 : ℝ)), Finset.sum_add_distrib,
        ← Finset.sum_mul, hre, him]
      simp only [zero_mul, add_zero, mul_zero]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have htri : ∀ z, ‖ext0 f z - b‖ ^ 2 ≤ 2 * ‖ext0 g z - b‖ ^ 2 + 2 * ‖ext0 h z‖ ^ 2 := by
      intro z
      have e : ext0 f z - b = (ext0 g z - b) + ext0 h z := by
        rw [hext]
        ring
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (e ▸ norm_add_le (ext0 g z - b) (ext0 h z)) 2
      nlinarith [sq_nonneg (‖ext0 g z - b‖ - ‖ext0 h z‖)]
    have hP : ∑ z ∈ Q i, ‖ext0 g z - b‖ ^ 2 ≤ 3 * n' ^ 2 * ∑ z ∈ Q i, siteSq Λ (ext0 g) z := by
      have h1 := box_poincare (ext0 g) lo hi hle hside
      rw [← hQi] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg zero_le_three (sq_nonneg n')))
      unfold boxSq siteSq
      rw [← hQi, Finset.sum_comm]
      refine Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun k _ => ?_
      by_cases hk : z k < hi k
      · have hz' : z + Pi.single k 1 ∈ Q i := by
          have hu := update_mem_box lo hi (hQi ▸ hz) k (t := z k + 1)
            ⟨by have := ((mem_box_iff lo hi z).1 (hQi ▸ hz) k).1; omega, by omega⟩
          rwa [update_add_one, Function.update_eq_self, ← hQi] at hu
        rw [ite_eq_left hk, ite_eq_left (hsub hz')]
      · rw [ite_eq_right hk]
        split_ifs
        exacts [bondSq_nonneg _ _ _, le_rfl]
    calc ∑ z ∈ Q i, ‖ext0 f z - a‖ ^ 2 ≤ ∑ z ∈ Q i, ‖ext0 f z - b‖ ^ 2 := hmin
      _ ≤ ∑ z ∈ Q i, (2 * ‖ext0 g z - b‖ ^ 2 + 2 * ‖ext0 h z‖ ^ 2) := Finset.sum_le_sum fun z _ => htri z
      _ = 2 * ∑ z ∈ Q i, ‖ext0 g z - b‖ ^ 2 + 2 * ∑ z ∈ Q i, ‖ext0 h z‖ ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ _ := by linarith
  have hsub : ∀ i, Q i ⊆ Λ := fun i => (hQ i).2
  have hbonds : ∑ i, ∑ z ∈ Q i, siteSq Λ (ext0 g) z ≤ m * (Eg / cstar) := by
    refine (sum_overlap hsub hm _ (siteSq_nonneg _)).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    rw [le_div_iff₀' hc0]
    exact bonds_le_form hc g
  have hhigh : ∑ i, ∑ z ∈ Q i, ‖ext0 h z‖ ^ 2 ≤ m * H := by
    refine (sum_overlap hsub hm (fun z => ‖ext0 h z‖ ^ 2) fun _ => sq_nonneg _).trans_eq ?_
    rw [hH, ← Finset.sum_coe_sort Λ (fun z => ‖ext0 h z‖ ^ 2)]
    simp only [ext0_apply]
  set t := (n' / r) ^ 2 with ht
  have ht1 : 1 ≤ t := one_le_pow₀ ((one_le_div hr).2 hn)
  have hn2 : n' ^ 2 = t * r ^ 2 := by
    rw [ht]
    field_simp
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  calc ∑ i, ∑ z ∈ Q i, ‖ext0 f z - boxAvg (ext0 f) (Q i)‖ ^ 2
      ≤ ∑ i, (6 * n' ^ 2 * ∑ z ∈ Q i, siteSq Λ (ext0 g) z + 2 * ∑ z ∈ Q i, ‖ext0 h z‖ ^ 2) :=
        Finset.sum_le_sum fun i _ => hbox i
    _ = 6 * n' ^ 2 * ∑ i, ∑ z ∈ Q i, siteSq Λ (ext0 g) z + 2 * ∑ i, ∑ z ∈ Q i, ‖ext0 h z‖ ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 6 * n' ^ 2 * (m * (Eg / cstar)) + 2 * (m * H) := by
        gcongr
    _ ≤ (2 + 6 / cstar) * m * t * (H + r ^ 2 * Eg) := by
        rw [hn2]
        have h1 : 0 ≤ (m : ℝ) * H * (t - 1) := mul_nonneg (mul_nonneg hm0 hH0) (sub_nonneg.2 ht1)
        have h2 : 0 ≤ (m : ℝ) * t * H * (6 / cstar) :=
          mul_nonneg (mul_nonneg (mul_nonneg hm0 (zero_le_one.trans ht1)) hH0) (div_nonneg (by norm_num) hc0.le)
        have h3 : 0 ≤ (m : ℝ) * t * (r ^ 2 * Eg) :=
          mul_nonneg (mul_nonneg hm0 (zero_le_one.trans ht1)) (mul_nonneg (sq_nonneg r) hEg0)
        have e : (2 + 6 / cstar) * m * t * (H + r ^ 2 * Eg) =
            6 * (t * r ^ 2) * (m * (Eg / cstar)) + 2 * (m * H)
              + (2 * (m * H * (t - 1)) + m * t * H * (6 / cstar) + 2 * (m * t * (r ^ 2 * Eg))) := by ring
        rw [e]
        linarith
    _ = (2 + 6 / cstar) / c₁ * m * t * (c₁ * (H + r ^ 2 * Eg)) := by
        field_simp
    _ ≤ (2 + 6 / cstar) / c₁ * m * t * (star f ⬝ᵥ (ℰ *ᵥ f)).re := by
        refine mul_le_mul_of_nonneg_left hfloor ?_
        have : 0 ≤ (2 + 6 / cstar) / c₁ := div_nonneg (add_nonneg zero_le_two (div_nonneg (by norm_num) hc0.le)) hc₁.le
        exact mul_nonneg (mul_nonneg this hm0) (zero_le_one.trans ht1)

lemma norm_dot_le (Z : Matrix Λ Λ ℂ) (u v : Λ → ℂ) :
    ‖star u ⬝ᵥ (Z *ᵥ v)‖ ≤ matOpNorm Z * (√(∑ x, ‖u x‖ ^ 2) * √(∑ x, ‖v x‖ ^ 2)) := by
  have h : star u ⬝ᵥ (Z *ᵥ v) = inner ℂ (WithLp.toLp 2 u)
      (Matrix.toEuclideanCLM (𝕜 := ℂ) Z (WithLp.toLp 2 v)) := by
    rw [Matrix.toEuclideanCLM_toLp, EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  rw [h]
  refine (norm_inner_le_norm _ _).trans ?_
  have h1 := (Matrix.toEuclideanCLM (𝕜 := ℂ) Z).le_opNorm (WithLp.toLp 2 v)
  refine (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans_eq ?_
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, matOpNorm]
  ring

lemma dot_recenter {Q : Finset (Fin 3 → ℤ)} (Z : Matrix Λ Λ ℂ)
    (hZ : ∀ x y : Λ, (x.1 ∉ Q ∨ y.1 ∉ Q) → Z x y = 0) (h0 : HasZeroSums Z) (f w : Λ → ℂ) (a b : ℂ) :
    star f ⬝ᵥ (Z *ᵥ w) = star (fun x : Λ => if x.1 ∈ Q then f x - a else 0) ⬝ᵥ
      (Z *ᵥ fun x : Λ => if x.1 ∈ Q then w x - b else 0) := by
  have hrow : ∀ x, ∑ y, Z x y = 0 := fun x => by
    simpa [Matrix.mulVec, dotProduct] using congrFun h0.1 x
  have hcol : ∀ y, ∑ x, Z x y = 0 := fun y => by
    simpa [Matrix.vecMul, dotProduct] using congrFun h0.2 y
  have h1 : Z *ᵥ (fun x : Λ => if x.1 ∈ Q then w x - b else 0) = Z *ᵥ w := by
    funext x
    simp only [Matrix.mulVec, dotProduct]
    have e : ∀ y : Λ, (Z x y * if y.1 ∈ Q then w y - b else 0) = Z x y * w y - Z x y * b := by
      intro y
      split_ifs with hy
      · ring
      · rw [hZ x y (Or.inr hy)]
        ring
    simp_rw [e, Finset.sum_sub_distrib, ← Finset.sum_mul, hrow, zero_mul, sub_zero]
  rw [h1]
  simp only [dotProduct, Pi.star_apply]
  have e : ∀ x : Λ, star (if x.1 ∈ Q then f x - a else 0) * (Z *ᵥ w) x =
      star (f x) * (Z *ᵥ w) x - star a * (Z *ᵥ w) x := by
    intro x
    split_ifs with hx
    · rw [star_sub]
      ring
    · have : (Z *ᵥ w) x = 0 := Finset.sum_eq_zero fun y _ => by
        change Z x y * w y = 0
        rw [hZ x y (Or.inl hx), zero_mul]
      rw [this]
      ring
  have hsum : ∑ x, (Z *ᵥ w) x = 0 := by
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hcol, zero_mul, Finset.sum_const_zero]
  simp_rw [e, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, mul_zero, sub_zero]

theorem proof : QD.M2FloorClaim.Stmt → QD.M2Boxes.Stmt := by
  intro _ cstar c₁ hc0 _ hc₁
  refine ⟨(2 + 6 / cstar) / c₁, div_pos (add_pos two_pos (div_pos (by norm_num) hc0)) hc₁, ?_⟩
  intro n Λ _ c hc hdeg ℰ r hr hE n' hn m ι _ Q hQ hm
  set K := (2 + 6 / cstar) / c₁ * m * (n' / r) ^ 2 with hK
  have hP := poincare_complex hc0 hc₁ hc hdeg hr hE hn hQ hm
  have hsub : ∀ i, Q i ⊆ Λ := fun i => (hQ i).2
  constructor
  · intro f
    refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ => ?_) (hP fun x => (f x : ℂ))
    have hmean : boxAvg (ext0 fun x : Λ => (f x : ℂ)) (Q i) = (boxMean (Q i) f : ℂ) := by
      rw [boxAvg, boxMean, ← sum_filter_sites (hsub i)]
      push_cast
      simp only [ext0_apply]
    rw [hmean, ← sum_filter_sites (hsub i)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [ext0_apply, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  · intro Z hZ h0
    set N := ⨆ i, matOpNorm (Z i) with hN
    have hN0 : 0 ≤ N := Real.iSup_nonneg fun i => norm_nonneg _
    have hNi : ∀ i, matOpNorm (Z i) ≤ N := fun i =>
      le_ciSup (f := fun i => matOpNorm (Z i)) (Set.finite_range _).bddAbove i
    have hK0 : 0 ≤ K := by
      have : 0 ≤ (2 + 6 / cstar) / c₁ := div_nonneg (add_nonneg zero_le_two (div_nonneg (by norm_num) hc0.le)) hc₁.le
      exact mul_nonneg (mul_nonneg this (Nat.cast_nonneg _)) (sq_nonneg _)
    refine sInf_le fun f w => ?_
    set Ef := (star f ⬝ᵥ (ℰ *ᵥ f)).re with hEf
    set Ew := (star w ⬝ᵥ (ℰ *ᵥ w)).re with hEw
    have key : ‖star f ⬝ᵥ ((∑ i, Z i) *ᵥ w)‖ ≤ K * N * √Ef * √Ew := by
      set A : ι → ℝ := fun i => ∑ z ∈ Q i, ‖ext0 f z - boxAvg (ext0 f) (Q i)‖ ^ 2 with hA
      set B : ι → ℝ := fun i => ∑ z ∈ Q i, ‖ext0 w z - boxAvg (ext0 w) (Q i)‖ ^ 2 with hB
      have hA0 : ∀ i, 0 ≤ A i := fun i => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hB0 : ∀ i, 0 ≤ B i := fun i => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hnorm : ∀ (u : Λ → ℂ) i, (∑ x : Λ, ‖if x.1 ∈ Q i then u x - boxAvg (ext0 u) (Q i) else 0‖ ^ 2) =
          ∑ z ∈ Q i, ‖ext0 u z - boxAvg (ext0 u) (Q i)‖ ^ 2 := by
        intro u i
        rw [← sum_filter_sites (hsub i), Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs
        · rw [ext0_apply]
        · simp
      have hi : ∀ i, ‖star f ⬝ᵥ (Z i *ᵥ w)‖ ≤ N * (√(A i) * √(B i)) := by
        intro i
        rw [dot_recenter (Z i) (hZ i) (h0 i) f w (boxAvg (ext0 f) (Q i)) (boxAvg (ext0 w) (Q i))]
        refine (norm_dot_le _ _ _).trans ?_
        rw [hnorm f i, hnorm w i]
        exact mul_le_mul_of_nonneg_right (hNi i) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      have hsum : ‖star f ⬝ᵥ ((∑ i, Z i) *ᵥ w)‖ ≤ N * ∑ i, √(A i) * √(B i) := by
        rw [Matrix.sum_mulVec, dotProduct_sum, Finset.mul_sum]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hi i)
      have hcs : ∑ i, √(A i) * √(B i) ≤ √(K * Ef) * √(K * Ew) := by
        refine (Real.sum_sqrt_mul_sqrt_le _ hA0 hB0).trans ?_
        exact mul_le_mul (Real.sqrt_le_sqrt (hP f)) (Real.sqrt_le_sqrt (hP w)) (Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _)
      refine hsum.trans ((mul_le_mul_of_nonneg_left hcs hN0).trans_eq ?_)
      rw [Real.sqrt_mul hK0, Real.sqrt_mul hK0]
      have hKK := Real.mul_self_sqrt hK0
      linear_combination (N * √Ef * √Ew) * hKK
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (mul_nonneg hK0 hN0),
      ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hK0 hN0) (Real.sqrt_nonneg _))]
    exact ENNReal.ofReal_le_ofReal key

end QD.M2Boxes
