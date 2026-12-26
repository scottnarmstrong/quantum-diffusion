module

public import QD.Lib.SmoothEnergy
public import QD.Lib.SmoothCompare
public import QD.Lib.SmoothBoxes
public import QD.Lib.MatrixBasics
public import QD.Defs.M9.Replacement
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The replacement estimate (14.17)

proof of Lemma 14.12: "use the mass terms for the change in `b_+𝒫`. For the change in `𝒞`, subtract the separate
means of the two potentials on `Ω̂` by the two zero sums. Localize the two differences by cutoffs with slope `CJ_-^{-10}` equal to
one on the enlargement in Lemma 14.10. The error is at most `n^{-20}` by the stated precision. Box Poincaré with these
means and (5.46) with `Ψ = Id` bound the two `Φ` energies by the local energies." The estimate is stated for two
pairs `(T, 𝒞)`, `(T', 𝒞')` with the properties of the real event, so that it applies to `𝒲` and to `𝒲ᵗ`.
-/

@[expose] public section

open Matrix QD.Lib.Smooth QD.Lib.RelNormForms
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate
open QD.Lib.Smooth hiding sq

namespace QD.M9Smoothing

variable {Λ : Finset (Fin 3 → ℤ)} {S : Matrix Λ Λ ℝ}

/-- The properties of `(T, 𝒞)` on the real event: `T` real and close to the identity, `𝒞 - Φ` of `Φ`-relative norm at most `η`
with zero row and column sums. -/
def IsData (S : Matrix Λ Λ ℝ) (J η : ℝ) (T C : Matrix Λ Λ ℂ) : Prop :=
  (∀ x y, (T x y).im = 0) ∧ ‖T - 1‖ ≤ 1 / 2 ∧
    (∀ g h : Λ → ℂ, ‖star g ⬝ᵥ ((C - phi J S) *ᵥ h)‖ ≤ η * formLen (phi J S) g * formLen (phi J S) h) ∧
    (C - phi J S) *ᵥ (fun _ => 1) = 0 ∧ (C - phi J S)ᵀ *ᵥ (fun _ => 1) = 0

lemma isData_transpose (hS : IsWalk S) {J η : ℝ} {T C : Matrix Λ Λ ℂ} (h : IsData S J η T C) : IsData S J η T Cᵀ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have e : Cᵀ - phi J S = (C - phi J S)ᵀ := by rw [transpose_sub, phi_transpose hS]
  refine ⟨h1, h2, fun g h => ?_, by rw [e]; exact h5, by rw [e, transpose_transpose]; exact h4⟩
  have e2 : star g ⬝ᵥ ((C - phi J S)ᵀ *ᵥ h) = star (star h) ⬝ᵥ ((C - phi J S) *ᵥ star g) := by
    rw [star_star, mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]
  rw [e, e2]
  refine (h3 (star h) (star g)).trans_eq ?_
  rw [formLen_phi_star hS, formLen_phi_star hS]
  ring

lemma formP_transpose (T : Matrix Λ Λ ℂ) : (formP T)ᵀ = formP T := by
  rw [formP, transpose_mul, transpose_transpose]

lemma smoothingW_transpose (b : ℝ) (T C : Matrix Λ Λ ℂ) :
    (smoothingW b (formP T) C)ᵀ = smoothingW b (formP T) Cᵀ := by
  rw [smoothingW, smoothingW, transpose_add, transpose_smul, transpose_smul, formP_transpose]

lemma norm_dot_le (A : Matrix Λ Λ ℂ) (g h : Λ → ℂ) :
    ‖star g ⬝ᵥ (A *ᵥ h)‖ ≤ ‖A‖ * √(QD.Lib.Smooth.sq g) * √(QD.Lib.Smooth.sq h) := by
  have hn : ∀ u : Λ → ℂ, ‖(WithLp.toLp 2 u : EuclideanSpace ℂ Λ)‖ = √(QD.Lib.Smooth.sq u) := fun u => by
    rw [EuclideanSpace.norm_eq]
    rfl
  have e : star g ⬝ᵥ (A *ᵥ h) = inner ℂ (WithLp.toLp 2 g : EuclideanSpace ℂ Λ) (WithLp.toLp 2 (A *ᵥ h)) := by
    rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  rw [e]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [hn, hn, mul_comm ‖A‖, mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_toLp_mulVec_le A h) (Real.sqrt_nonneg _)

/-- The vector restricted to the sites of `Q`. -/
def ind (Q : Finset (Fin 3 → ℤ)) (g : Λ → ℂ) : Λ → ℂ := fun y => if y.1 ∈ Q then g y else 0

lemma sq_ind (Q : Finset (Fin 3 → ℤ)) (g : Λ → ℂ) : QD.Lib.Smooth.sq (ind Q g) = siteNormSqOn Q g := by
  unfold QD.Lib.Smooth.sq ind siteNormSqOn
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun y _ => by split_ifs <;> simp

lemma dot_restrict (Q : Finset (Fin 3 → ℤ)) (M : Matrix Λ Λ ℂ) (g h : Λ → ℂ) :
    star g ⬝ᵥ (restrictSites Q M *ᵥ h) = star (ind Q g) ⬝ᵥ (M *ᵥ ind Q h) := by
  simp only [dotProduct, mulVec, restrictSites, of_apply, ind, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases hx : x.1 ∈ Q <;> by_cases hy : y.1 ∈ Q <;> simp [hx, hy]

lemma sq_mulc_le {χ : Λ → ℝ} (h0 : ∀ y, 0 ≤ χ y) (h1 : ∀ y, χ y ≤ 1) (g : Λ → ℂ) :
    QD.Lib.Smooth.sq (mulc χ g) ≤ QD.Lib.Smooth.sq g := by
  refine Finset.sum_le_sum fun y _ => ?_
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [mulc, norm_mul, Complex.norm_real, Real.norm_of_nonneg (h0 y)]
  exact mul_le_of_le_one_left (norm_nonneg _) (h1 y)

/-- A localized matrix is unchanged by a cutoff equal to one on the set of localization, up to the precision. -/
lemma norm_dot_sub_cut_le {Q : Finset (Fin 3 → ℤ)} {δ : ℝ} {M : Matrix Λ Λ ℂ} (hM : IsLocalizedWithin Q δ M)
    {χ : Λ → ℝ} (h0 : ∀ y, 0 ≤ χ y) (h1 : ∀ y, χ y ≤ 1) (hχ : ∀ y : Λ, y.1 ∈ Q → χ y = 1) (g h : Λ → ℂ) :
    ‖star g ⬝ᵥ (M *ᵥ h) - star (mulc χ g) ⬝ᵥ (M *ᵥ mulc χ h)‖ ≤ 2 * δ * √(QD.Lib.Smooth.sq g) * √(QD.Lib.Smooth.sq h) := by
  have hE : ‖M - restrictSites Q M‖ ≤ δ := by
    rw [Matrix.cstar_norm_def]
    exact hM
  have δ0 : 0 ≤ δ := (norm_nonneg _).trans hE
  have hi : ∀ u : Λ → ℂ, ind Q (mulc χ u) = ind Q u := fun u => by
    funext y
    unfold ind mulc
    split_ifs with hy
    · rw [hχ y hy, Complex.ofReal_one, one_mul]
    · rfl
  have e : star g ⬝ᵥ (M *ᵥ h) - star (mulc χ g) ⬝ᵥ (M *ᵥ mulc χ h) =
      star g ⬝ᵥ ((M - restrictSites Q M) *ᵥ h) - star (mulc χ g) ⬝ᵥ ((M - restrictSites Q M) *ᵥ mulc χ h) := by
    simp only [sub_mulVec, dotProduct_sub, dot_restrict, hi]
    ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  have t1 : ‖star g ⬝ᵥ ((M - restrictSites Q M) *ᵥ h)‖ ≤ δ * √(QD.Lib.Smooth.sq g) * √(QD.Lib.Smooth.sq h) :=
    (norm_dot_le _ _ _).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hE (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  have t2 : ‖star (mulc χ g) ⬝ᵥ ((M - restrictSites Q M) *ᵥ mulc χ h)‖ ≤
      δ * √(QD.Lib.Smooth.sq g) * √(QD.Lib.Smooth.sq h) := by
    refine (norm_dot_le _ _ _).trans ?_
    exact mul_le_mul (mul_le_mul hE (Real.sqrt_le_sqrt (sq_mulc_le h0 h1 g)) (Real.sqrt_nonneg _) δ0)
      (Real.sqrt_le_sqrt (sq_mulc_le h0 h1 h)) (Real.sqrt_nonneg _) (mul_nonneg δ0 (Real.sqrt_nonneg _))
  linarith

lemma sqrt_sq_sub_le (u v : Λ → ℂ) : √(QD.Lib.Smooth.sq (u - v)) ≤ √(QD.Lib.Smooth.sq u) + √(QD.Lib.Smooth.sq v) := by
  have hn : ∀ u : Λ → ℂ, ‖(WithLp.toLp 2 u : EuclideanSpace ℂ Λ)‖ = √(QD.Lib.Smooth.sq u) := fun u => by
    rw [EuclideanSpace.norm_eq]
    rfl
  rw [← hn, ← hn, ← hn, WithLp.toLp_sub]
  exact norm_sub_le _ _

variable {a : Fin 3 → ℤ} {n : ℕ}

/-- The distance of `u` to the mean of its smoothed potential on a box, on the whole cube. -/
lemma sqrt_sq_sub_av_le (hS : IsWalk S) (J : ℝ) (x : Λ) {ρ : ℝ} (hρ : 0 ≤ ρ) (u : Λ → ℂ) :
    √(QD.Lib.Smooth.sq (u - fun _ => av (boxAbout Λ x.1 ρ) (smo J S *ᵥ u))) ≤
      (1 + Λ.card) * √(QD.Lib.Smooth.sq u) := by
  set B := boxAbout Λ x.1 ρ with hB
  set c := av B (smo J S *ᵥ u) with hc
  have hBs : B ⊆ Λ := boxAbout_subset _ _
  have hxx : supDist x.1 x.1 = 0 := le_antisymm (Finset.sup_le fun i _ => by simp) (Nat.zero_le _)
  have hx : x.1 ∈ B := mem_of_supDist_le (y := x) (by rwa [hxx, Nat.cast_zero])
  have hcard : 1 ≤ √(B.card : ℝ) := by
    rw [Real.one_le_sqrt]
    exact_mod_cast Finset.card_pos.2 ⟨_, hx⟩
  have hcu : ‖c‖ ≤ √(QD.Lib.Smooth.sq u) := by
    have h1 : √(B.card : ℝ) * ‖c‖ ≤ nrm B (smo J S *ᵥ u) := norm_av_le hBs _
    have h2 : nrm B (smo J S *ᵥ u) ≤ √(QD.Lib.Smooth.sq u) := by
      refine (nrm_mono hBs _).trans (Real.sqrt_le_sqrt ?_)
      rw [siteNormSqOn_all]
      exact sq_smo_le hS J u
    exact (le_mul_of_one_le_left (norm_nonneg _) hcard).trans (h1.trans h2)
  have h1 : √(QD.Lib.Smooth.sq (fun _ : Λ => c)) = √(Λ.card : ℝ) * ‖c‖ := by
    rw [← nrm_const (Λ := Λ) Finset.Subset.rfl c, nrm, siteNormSqOn_all]
  have h2 : √(Λ.card : ℝ) ≤ Λ.card := by
    have h3 : (1 : ℝ) ≤ Λ.card := by exact_mod_cast Finset.card_pos.2 ⟨_, x.2⟩
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  refine (sqrt_sq_sub_le _ _).trans ?_
  rw [h1, add_mul, one_mul]
  exact add_le_add le_rfl (mul_le_mul h2 hcu (norm_nonneg _) (Nat.cast_nonneg _))

/-- The `Φ` energy of the localized difference is at most the local energy. -/
lemma formLen_cut_le (hΛ : Λ = cube a n) (hS : IsWalk S) (hbond : ∀ p ∈ bonds Λ, S p.1 p.2 ≤ 1 / 2) (J : ℝ)
    {b r : ℝ} (hb : 0 ≤ b) (hr : 1 ≤ r) (x : Λ) {χ : Λ → ℝ} (h0 : ∀ y, 0 ≤ χ y) (h1 : ∀ y, χ y ≤ 1)
    (hlip : ∀ p ∈ bonds Λ, |χ p.2 - χ p.1| ≤ 1 / r) (hsupp : ∀ y, χ y ≠ 0 → (supDist x.1 y.1 : ℝ) ≤ 5 * r)
    (u : Λ → ℂ) :
    formLen (phi J S) (mulc χ (u - fun _ => av (boxAbout Λ x.1 (6 * r)) (smo J S *ᵥ u))) ≤
      √(2 * 10 ^ 7) * √(localEnergy J b S u (boxAbout Λ x.1 (6 * r))) := by
  have hρ : 1 ≤ 6 * r := by linarith
  have hu : nrm (boxAbout Λ x.1 (6 * r)) (smo J S *ᵥ u - fun _ => av (boxAbout Λ x.1 (6 * r)) (smo J S *ᵥ u)) ≤
      2000 * r * √(gradNormSqOn (boxAbout Λ x.1 (6 * r)) (smo J S *ᵥ u)) := by
    refine (boxAbout_poincare hΛ x hρ _).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    linarith
  have h := cutoff_energy hS hbond J hb u x hr _ hu χ h0 h1 hlip hsupp
  rw [← Real.sqrt_mul (by norm_num), ← Real.sqrt_sq (formLen_nonneg _ _)]
  exact Real.sqrt_le_sqrt h

/-- **(14.17)** (proof of Lemma 14.12). -/
lemma replacement_le (hΛ : Λ = cube a n) (hS : IsWalk S) (hbond : ∀ p ∈ bonds Λ, S p.1 p.2 ≤ 1 / 2) (J : ℝ)
    {b η r δ : ℝ} (hb0 : 0 ≤ b) (hbh : b ≤ 1) (hη : η ≤ 1 / 2) (hr : 1 ≤ r) {T C T' C' : Matrix Λ Λ ℂ}
    (hd : IsData S J η T C) (hd' : IsData S J η T' C') {Q : Finset (Fin 3 → ℤ)} (x : Λ)
    (hA : IsLocalizedWithin Q δ (formP T - formP T')) (hD : IsLocalizedWithin Q δ (C - C'))
    {χ : Λ → ℝ} (h0 : ∀ y, 0 ≤ χ y) (h1 : ∀ y, χ y ≤ 1) (hlip : ∀ p ∈ bonds Λ, |χ p.2 - χ p.1| ≤ 1 / r)
    (hsupp : ∀ y, χ y ≠ 0 → (supDist x.1 y.1 : ℝ) ≤ 5 * r) (hχ : ∀ y : Λ, y.1 ∈ Q → χ y = 1)
    (hQ : Q ⊆ boxAbout Λ x.1 (6 * r)) [Nonempty Λ] (u v : Λ → ℂ) (hu : b * QD.Lib.Smooth.sq u ≤ 16)
    (hv : b * QD.Lib.Smooth.sq v ≤ 16) :
    ‖star v ⬝ᵥ ((smoothingW b (formP T) C - smoothingW b (formP T') C') *ᵥ u)‖ ≤
      5 * 10 ^ 7 * √(localEnergy J b S v (boxAbout Λ x.1 (6 * r))) *
          √(localEnergy J b S u (boxAbout Λ x.1 (6 * r))) +
        δ * (16 + 2 * (1 + Λ.card) ^ 2 * √(QD.Lib.Smooth.sq u) * √(QD.Lib.Smooth.sq v)) := by
  set B := boxAbout Λ x.1 (6 * r) with hB
  set Ev := localEnergy J b S v B with hEv
  set Eu := localEnergy J b S u B with hEu
  have hE : ‖(formP T - formP T') - restrictSites Q (formP T - formP T')‖ ≤ δ := by
    rw [Matrix.cstar_norm_def]
    exact hA
  have δ0 : 0 ≤ δ := (norm_nonneg _).trans hE
  -- the mass part
  have hP : ∀ {T : Matrix Λ Λ ℂ}, ‖T - 1‖ ≤ 1 / 2 → ‖formP T‖ ≤ 9 / 4 := by
    intro T hT
    have h1 : ‖T‖ ≤ 3 / 2 := by
      have h := norm_le_norm_add_norm_sub' T 1
      rw [CStarRing.norm_one] at h
      linarith
    have h2 : ‖Tᵀ‖ ≤ 3 / 2 := (QD.Lib.MatrixBasics.norm_transpose_le_self T).trans h1
    refine (norm_mul_le _ _).trans ((mul_le_mul h2 h1 (norm_nonneg _) (by norm_num)).trans_eq (by norm_num))
  have hAn : ‖formP T - formP T'‖ ≤ 5 :=
    (norm_sub_le _ _).trans (by linarith [hP hd.2.1, hP hd'.2.1])
  have hmass : ∀ w : Λ → ℂ, b * siteNormSqOn Q w ≤ localEnergy J b S w B := by
    intro w
    have h := mul_le_mul_of_nonneg_left (siteNormSqOn_mono (Λ := Λ) hQ w) hb0
    have g := gradNormSqOn_nonneg (Λ := Λ) B (smoothedPotential J S w)
    have s := siteNormSqOn_nonneg (Λ := Λ) B (w - smoothedPotential J S w)
    have := mul_nonneg (sq_nonneg J) g
    rw [localEnergy]
    linarith
  have hsb : ∀ X Y : ℝ, b * (√X * √Y) = √(b * X) * √(b * Y) := by
    intro X Y
    rw [Real.sqrt_mul hb0, Real.sqrt_mul hb0]
    linear_combination (-(√X * √Y)) * Real.mul_self_sqrt hb0
  have t1 : b * ‖star v ⬝ᵥ ((formP T - formP T') *ᵥ u)‖ ≤ 5 * √Ev * √Eu + 16 * δ := by
    have e : star v ⬝ᵥ ((formP T - formP T') *ᵥ u) =
        star (ind Q v) ⬝ᵥ ((formP T - formP T') *ᵥ ind Q u) +
          star v ⬝ᵥ (((formP T - formP T') - restrictSites Q (formP T - formP T')) *ᵥ u) := by
      rw [sub_mulVec (formP T - formP T'), dotProduct_sub, dot_restrict]
      ring
    have h2 : ‖star v ⬝ᵥ ((formP T - formP T') *ᵥ u)‖ ≤
        5 * (√(siteNormSqOn Q v) * √(siteNormSqOn Q u)) +
          δ * (√(QD.Lib.Smooth.sq v) * √(QD.Lib.Smooth.sq u)) := by
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add ((norm_dot_le _ _ _).trans ?_) ((norm_dot_le _ _ _).trans ?_))
      · rw [sq_ind, sq_ind, mul_assoc]
        exact mul_le_mul_of_nonneg_right hAn (by positivity)
      · rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right hE (by positivity)
    refine (mul_le_mul_of_nonneg_left h2 hb0).trans ?_
    have h3 : √(b * siteNormSqOn Q v) * √(b * siteNormSqOn Q u) ≤ √Ev * √Eu :=
      mul_le_mul (Real.sqrt_le_sqrt (hmass v)) (Real.sqrt_le_sqrt (hmass u)) (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _)
    have h4 : √(b * QD.Lib.Smooth.sq v) * √(b * QD.Lib.Smooth.sq u) ≤ 16 := by
      have h := mul_le_mul (Real.sqrt_le_sqrt hv) (Real.sqrt_le_sqrt hu) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      rwa [Real.mul_self_sqrt (by norm_num)] at h
    rw [← hsb] at h3 h4
    have h5 := mul_le_mul_of_nonneg_left h4 δ0
    nlinarith only [h3, h5]
  -- the comparison part
  set cu := av B (smo J S *ᵥ u) with hcu
  set cv := av B (smo J S *ᵥ v) with hcv
  set au := u - fun _ => cu with hau
  set av' := v - fun _ => cv with hav
  have hD1 : (C - C') *ᵥ (fun _ => 1) = 0 := by
    have e : C - C' = (C - phi J S) - (C' - phi J S) := by abel
    rw [e, sub_mulVec, hd.2.2.2.1, hd'.2.2.2.1, sub_zero]
  have hD1t : (C - C')ᵀ *ᵥ (fun _ => 1) = 0 := by
    have e : C - C' = (C - phi J S) - (C' - phi J S) := by abel
    rw [e, transpose_sub, sub_mulVec, hd.2.2.2.2, hd'.2.2.2.2, sub_zero]
  have hconst : ∀ c : ℂ, (fun _ : Λ => c) = c • fun _ => (1 : ℂ) := fun c => by
    funext y
    simp
  have e1 : star v ⬝ᵥ ((C - C') *ᵥ u) = star av' ⬝ᵥ ((C - C') *ᵥ au) := by
    have h1 : (C - C') *ᵥ au = (C - C') *ᵥ u := by
      rw [hau, mulVec_sub, hconst, mulVec_smul, hD1, smul_zero, sub_zero]
    have h2 : (fun _ : Λ => (1 : ℂ)) ⬝ᵥ ((C - C') *ᵥ u) = 0 := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hD1t, zero_dotProduct]
    have h3 : star (fun _ : Λ => cv) = conj cv • fun _ => (1 : ℂ) := by
      funext y
      simp
    rw [h1, hav, star_sub, sub_dotProduct, h3, smul_dotProduct, h2, smul_zero, sub_zero]
  have t2 : ‖star v ⬝ᵥ ((C - C') *ᵥ u)‖ ≤ 2 * 10 ^ 7 * √Ev * √Eu +
      δ * (2 * (1 + Λ.card) ^ 2 * √(QD.Lib.Smooth.sq u) * √(QD.Lib.Smooth.sq v)) := by
    rw [e1]
    have hcut := norm_dot_sub_cut_le hD h0 h1 hχ av' au
    have hFv := formLen_cut_le hΛ hS hbond J hb0 hr x h0 h1 hlip hsupp v
    have hFu := formLen_cut_le hΛ hS hbond J hb0 hr x h0 h1 hlip hsupp u
    rw [← hB, ← hcv, ← hav, ← hEv] at hFv
    rw [← hB, ← hcu, ← hau, ← hEu] at hFu
    have hmain : ‖star (mulc χ av') ⬝ᵥ ((C - C') *ᵥ mulc χ au)‖ ≤ 2 * 10 ^ 7 * √Ev * √Eu := by
      have e : C - C' = (C - phi J S) - (C' - phi J S) := by abel
      rw [e, sub_mulVec, dotProduct_sub]
      refine (norm_sub_le _ _).trans ?_
      have k1 := hd.2.2.1 (mulc χ av') (mulc χ au)
      have k2 := hd'.2.2.1 (mulc χ av') (mulc χ au)
      have Fv0 := formLen_nonneg (phi J S) (mulc χ av')
      have Fu0 := formLen_nonneg (phi J S) (mulc χ au)
      have k3 : η * (formLen (phi J S) (mulc χ av') * formLen (phi J S) (mulc χ au)) ≤
          1 / 2 * (formLen (phi J S) (mulc χ av') * formLen (phi J S) (mulc χ au)) :=
        mul_le_mul_of_nonneg_right hη (mul_nonneg Fv0 Fu0)
      have k4 := mul_le_mul hFv hFu Fu0 (by positivity)
      have k5 : √(2 * 10 ^ 7) * √Ev * (√(2 * 10 ^ 7) * √Eu) = 2 * 10 ^ 7 * √Ev * √Eu := by
        have h := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 * 10 ^ 7 by norm_num)
        linear_combination (√Ev * √Eu) * h
      rw [mul_assoc] at k1 k2
      linarith only [k1, k2, k3, k4, k5]
    have hau_le := sqrt_sq_sub_av_le hS J x (ρ := 6 * r) (by linarith) u
    have hav_le := sqrt_sq_sub_av_le hS J x (ρ := 6 * r) (by linarith) v
    rw [← hB, ← hcu, ← hau] at hau_le
    rw [← hB, ← hcv, ← hav] at hav_le
    have herr : 2 * δ * √(QD.Lib.Smooth.sq av') * √(QD.Lib.Smooth.sq au) ≤
        δ * (2 * (1 + Λ.card) ^ 2 * √(QD.Lib.Smooth.sq u) * √(QD.Lib.Smooth.sq v)) := by
      have h := mul_le_mul hav_le hau_le (Real.sqrt_nonneg _)
        (mul_nonneg (add_nonneg zero_le_one (Nat.cast_nonneg Λ.card)) (Real.sqrt_nonneg _))
      have h' := mul_le_mul_of_nonneg_left h (mul_nonneg zero_le_two δ0)
      nlinarith only [h']
    have htri := norm_le_norm_add_norm_sub' (star av' ⬝ᵥ ((C - C') *ᵥ au))
      (star (mulc χ av') ⬝ᵥ ((C - C') *ᵥ mulc χ au))
    linarith only [htri, hmain, hcut, herr]
  -- assembly
  have e : smoothingW b (formP T) C - smoothingW b (formP T') C' =
      (b : ℂ) • (formP T - formP T') + ((1 - b : ℝ) : ℂ) • (C - C') := by
    rw [smoothingW, smoothingW, smul_sub, smul_sub]
    abel
  have b1 : 0 ≤ 1 - b := by linarith
  rw [e, add_mulVec, dotProduct_add, smul_mulVec, smul_mulVec, dotProduct_smul, dotProduct_smul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hb0, Real.norm_of_nonneg b1]
  have t3 : (1 - b) * ‖star v ⬝ᵥ ((C - C') *ᵥ u)‖ ≤ ‖star v ⬝ᵥ ((C - C') *ᵥ u)‖ :=
    mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  have hEE : 0 ≤ √Ev * √Eu := by positivity
  nlinarith only [t1, t2, t3, hEE]

end QD.M9Smoothing
