module

public import QD.Proofs.Propagation.Frame
public import QD.Lib.DoublingScales

/-!
# Proposition 11.1, Step 2: the damped moments on the doubling intervals

Source: ("`Proposition 11.5 (c)` gives `Δᵢ ≤ h₀^{-0.2}`") with (Proposition 11.5 (c):
`Δᵢ` of (7.47) on `[s_a, s_b ∧ σ]`) and §7.6 ((7.47), "the solution starting from zero").

Lemma 7.12 and `M3MomentconsClaim` ask a stopping time `≥ s_in` (here `s_a`), while Proposition 11.5 stops the damped moment at
`s_b ∧ σ`, which is below `s_a` on the paths stopped before the interval. The two windows `s_b ∧ σ` and `s_a ∨ (s_b ∧ σ)` give the
same equation (`isDampedMoment_window_iff`: both integrands vanish on `(s_a, ∞)` exactly at the same times, and the drift differs
only at the time `s_a`, a null set of the time integral), and the same supremum `Δᵢ` on the paths that reach `s_a`
(`dampedSup_window_eq`).

The solutions are built once for all doubling intervals (`exists_dampedFamily`): the interval of rank `k` is determined by `k`
(`h` is injective, `eq_of_heightLength_eq`), and `ExistDampedMoment` gives a solution on it as soon as the noise of (7.47)
(`dampedNoise`) is progressive and locally square integrable.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix NNReal

namespace QD.Propagation

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}

/-! ### The window of the damped moment -/

/-- The window `s_a ∨ (s_b ∧ σ)` of a doubling interval `[s_a, s_b]`. -/
def window (sa sb : ℝ≥0) (σ : Ω → ℝ≥0) : Ω → ℝ≥0 := fun ω => max sa (min sb (σ ω))

lemma le_window (sa sb : ℝ≥0) (σ : Ω → ℝ≥0) (ω : Ω) : sa ≤ window sa sb σ ω := le_max_left _ _

lemma window_eq {sa sb : ℝ≥0} {σ : Ω → ℝ≥0} {ω : Ω} (h : sa ≤ min sb (σ ω)) : window sa sb σ ω = min sb (σ ω) :=
  max_eq_right h

/-- The time integral of `QD.M3.IsDampedMoment` only reads the integrand on `(a, b]`. -/
lemma matTimeIntegral_congr {m n : Type*} {Z Z' : ℝ≥0 → Matrix m n ℂ} {a b : ℝ≥0} (hab : a ≤ b)
    (h : ∀ u, a < u → u ≤ b → Z u = Z' u) : M3.matTimeIntegral Z a b = M3.matTimeIntegral Z' a b := by
  ext p q
  simp only [M3.matTimeIntegral, Matrix.of_apply, timeIntegral]
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx => ?_)
  rw [Set.uIoc_of_le (NNReal.coe_le_coe.2 hab)] at hx
  have hx0 : 0 ≤ x := a.coe_nonneg.trans hx.1.le
  have h1 : a < x.toNNReal := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal x hx0]
    exact hx.1
  have h2 : x.toNNReal ≤ b := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal x hx0]
    exact hx.2
  rw [h x.toNNReal h1 h2]

/-- Two windows that agree after `s_in` give the same damped moment equation. -/
lemma isDampedMoment_congr_window {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : CubeDirection Λ M → ℝ≥0 → Ω → ℝ}
    {S : Matrix Λ Λ ℝ} {η : ℝ} {i : Fin 3} {sIn : ℝ≥0} {τ₁ τ₂ : Ω → ℝ≥0}
    {G₁ G₂ : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {Y : ℝ≥0 → Ω → Matrix Λ Λ ℂ}
    (hτ : ∀ ω (t : ℝ≥0), sIn < t → (t ≤ τ₁ ω ↔ t ≤ τ₂ ω))
    (h : M3.IsDampedMoment P ℱ W S η i sIn τ₁ G₁ G₂ Y) : M3.IsDampedMoment P ℱ W S η i sIn τ₂ G₁ G₂ Y := by
  obtain ⟨Mart, hM, hY⟩ := h
  have e : (fun ι (t : ℝ≥0) ω => if sIn < t ∧ t ≤ τ₁ ω then
        (((heightLength (1 - t) η ^ 202)⁻¹ : ℝ) : ℂ) • siteDisplace (Pi.single i 200) (pairNoise S t (G₁ t ω) (G₂ t ω) ι)
      else 0) = fun ι t ω => if sIn < t ∧ t ≤ τ₂ ω then
        (((heightLength (1 - t) η ^ 202)⁻¹ : ℝ) : ℂ) • siteDisplace (Pi.single i 200) (pairNoise S t (G₁ t ω) (G₂ t ω) ι)
      else 0 := by
    funext ι t ω
    by_cases h1 : sIn < t
    · simp only [h1, true_and, hτ ω t h1]
    · simp only [h1, false_and, ite_false]
  rw [e] at hM
  refine ⟨Mart, hM, fun t ω ht => ?_⟩
  rw [hY t ω ht]
  congr 1
  exact matTimeIntegral_congr ht fun u hu _ => by simp only [hτ ω u hu]

/-- **The window of Proposition 11.5 and the window of Lemma 7.12** give the same damped moment equation. -/
lemma isDampedMoment_window_iff {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : CubeDirection Λ M → ℝ≥0 → Ω → ℝ}
    {S : Matrix Λ Λ ℝ} {η : ℝ} {i : Fin 3} {sa sb : ℝ≥0} {σ : Ω → ℝ≥0}
    {G₁ G₂ : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {Y : ℝ≥0 → Ω → Matrix Λ Λ ℂ} :
    M3.IsDampedMoment P ℱ W S η i sa (window sa sb σ) G₁ G₂ Y ↔
      M3.IsDampedMoment P ℱ W S η i sa (fun ω => min sb (σ ω)) G₁ G₂ Y := by
  have hτ : ∀ ω (t : ℝ≥0), sa < t → (t ≤ window sa sb σ ω ↔ t ≤ min sb (σ ω)) := fun ω t ht => by
    simp only [window, le_max_iff, not_le.2 ht, false_or]
  exact ⟨isDampedMoment_congr_window hτ, isDampedMoment_congr_window fun ω t ht => (hτ ω t ht).symm⟩

/-- On a path that reaches `s_a`, the supremum `Δᵢ` is the same for both windows. -/
lemma dampedSup_window_eq (Y : ℝ≥0 → Ω → Matrix Λ Λ ℂ) {sa sb : ℝ≥0} {σ : Ω → ℝ≥0} {ω : Ω}
    (h : sa ≤ min sb (σ ω)) : M3.dampedSup Y sa (window sa sb σ) ω = M3.dampedSup Y sa (fun ω => min sb (σ ω)) ω := by
  simp only [M3.dampedSup, window_eq h]

/-! ### The doubling interval of rank `k` -/

/-- A positive length `h(t)` has a positive base. -/
lemma pos_of_heightLength_pos {t η : ℝ} (h : 0 < heightLength (1 - t) η) : 0 < 1 - t + η := by
  by_contra hn
  have hle : 1 - t + η ≤ 0 := not_lt.1 hn
  have h0 : heightLength (1 - t) η = 0 := by
    unfold heightLength
    rcases hle.lt_or_eq with hlt | heq
    · rw [Real.rpow_def_of_neg (by linarith only [hlt])]
      have : Real.cos (-(1 / 2 : ℝ) * Real.pi) = 0 := by
        rw [neg_mul, Real.cos_neg, one_div, inv_mul_eq_div, Real.cos_pi_div_two]
      rw [this, mul_zero]
    · rw [show 1 - t + η = 0 by linarith only [heq], Real.zero_rpow (by norm_num)]
  linarith only [h, h0]

/-- `h` is injective where it is positive. -/
lemma eq_of_heightLength_eq {s t η : ℝ} (hs : 0 < heightLength (1 - s) η)
    (h : heightLength (1 - s) η = heightLength (1 - t) η) : s = t := by
  have hs' := pos_of_heightLength_pos hs
  have ht' := pos_of_heightLength_pos (h ▸ hs)
  rcases lt_trichotomy s t with hlt | heq | hgt
  · exact absurd h (QD.Lib.DoublingScales.heightLength_lt hlt ht').ne
  · exact heq
  · exact absurd h (QD.Lib.DoublingScales.heightLength_lt hgt hs').ne'

/-- The doubling interval `[s_a, s_b]` of rank `k` (`QD.FContinuation.Stmt`). -/
def IsDoubling (η : ℝ) (sJ sF : ℝ≥0) (k : ℕ) (sa sb : ℝ≥0) : Prop :=
  sJ ≤ sa ∧ sb ≤ sF ∧ heightLength (1 - sa) η = 2 ^ k * heightLength (1 - sJ) η ∧
    heightLength (1 - sb) η = min (2 * heightLength (1 - sa) η) (heightLength (1 - sF) η)

/-- The doubling interval of rank `k` is unique. -/
lemma IsDoubling.unique {η : ℝ} {sJ sF : ℝ≥0} (hJ : 0 < heightLength (1 - sJ) η) (hF : 0 < 1 - (sF : ℝ) + η) {k : ℕ}
    {sa sb sa' sb' : ℝ≥0} (h : IsDoubling η sJ sF k sa sb) (h' : IsDoubling η sJ sF k sa' sb') : sa = sa' ∧ sb = sb' := by
  obtain ⟨-, -, ha, hb⟩ := h
  obtain ⟨-, -, ha', hb'⟩ := h'
  have hpa : 0 < heightLength (1 - sa) η := by rw [ha]; positivity
  have ea : sa = sa' := NNReal.coe_injective (eq_of_heightLength_eq hpa (ha.trans ha'.symm))
  subst ea
  have hpF : 0 < heightLength (1 - sF) η := Real.rpow_pos_of_pos (by linarith only [hF]) _
  have hpb : 0 < heightLength (1 - sb) η := by
    rw [hb]
    exact lt_min (by linarith only [hpa]) hpF
  exact ⟨rfl, NNReal.coe_injective (eq_of_heightLength_eq hpb (hb.trans hb'.symm))⟩

/-! ### The solutions on all doubling intervals -/

/-- The noise of (7.47) (`QD.ExistDampedMoment.Stmt`): `1_{s_in < t ≤ τ} h^{-202} (X'_ι)^{[200eᵢ]}`. -/
noncomputable def dampedNoise (S : Matrix Λ Λ ℝ) (η : ℝ) (i : Fin 3) (sIn : ℝ≥0) (τ : Ω → ℝ≥0)
    (G₁ G₂ : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : CubeDirection Λ M → ℝ≥0 → Ω → Matrix Λ Λ ℂ :=
  fun ι t ω => if sIn < t ∧ t ≤ τ ω then
    (((heightLength (1 - t) η ^ 202)⁻¹ : ℝ) : ℂ) • siteDisplace (Pi.single i 200) (pairNoise S t (G₁ t ω) (G₂ t ω) ι)
  else 0

/-- The noise of (7.47) is progressive and, almost surely, locally square integrable in every entry. -/
def NoiseOK (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (S : Matrix Λ Λ ℝ) (η : ℝ) (i : Fin 3) (sIn : ℝ≥0) (τ : Ω → ℝ≥0)
    (G₁ G₂ : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  (∀ ι, IsStronglyProgressive ℱ (dampedNoise S η i sIn τ G₁ G₂ ι)) ∧
    ∀ᵐ ω ∂P, ∀ ι (t : ℝ≥0) (p q : Λ),
      IntervalIntegrable (fun s : ℝ => ‖dampedNoise S η i sIn τ G₁ G₂ ι s.toNNReal ω p q‖ ^ 2) volume 0 t

/-- **A solution of (7.47)** (`ExistDampedMoment` (1)). -/
lemma exists_dampedMoment (hy : Hyps) {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : LatticeDirection M → ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianFamily P ℱ W) (S : Matrix Λ Λ ℝ) (η : ℝ) (i : Fin 3) {sIn : ℝ≥0} {τ : Ω → ℝ≥0}
    (G₁ G₂ : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (hτ : ∀ ω, sIn ≤ τ ω)
    (hpos : ∀ ω (u : ℝ≥0), sIn ≤ u → u ≤ τ ω → 0 < 1 - (u : ℝ) + η) (hN : NoiseOK P ℱ S η i sIn τ G₁ G₂) :
    ∃ Y : ℝ≥0 → Ω → Matrix Λ Λ ℂ, M3.IsDampedMoment P ℱ (fun ι => W ι.toLattice) S η i sIn τ G₁ G₂ Y :=
  (hy.damped Λ M Ω mΩ P ℱ W hW S η i sIn τ G₁ G₂ hτ hpos hN.1 hN.2).1

/-- On the window of a doubling interval the base `1 - u + η` of `h` is positive. -/
lemma window_pos {η : ℝ} {sJ sF : ℝ≥0} (hF : 0 < 1 - (sF : ℝ) + η) {k : ℕ} {sa sb : ℝ≥0}
    (hd : IsDoubling η sJ sF k sa sb) (hJ : 0 < heightLength (1 - sJ) η) (σ : Ω → ℝ≥0) :
    ∀ ω (u : ℝ≥0), sa ≤ u → u ≤ window sa sb σ ω → 0 < 1 - (u : ℝ) + η := by
  intro ω u _ hu
  have hpa : 0 < heightLength (1 - sa) η := by rw [hd.2.2.1]; positivity
  have ha := pos_of_heightLength_pos hpa
  have hb : (sb : ℝ) ≤ sF := NNReal.coe_le_coe.2 hd.2.1
  rcases le_max_iff.1 hu with h | h
  · have h' : (u : ℝ) ≤ sa := NNReal.coe_le_coe.2 h
    linarith only [ha, h']
  · have h' : (u : ℝ) ≤ sb := NNReal.coe_le_coe.2 (h.trans (min_le_left _ _))
    linarith only [hF, h', hb]

/-- **The solutions of (7.47) on all doubling intervals**, stopped at the window `s_a ∨ (s_b ∧ σ)` (for Lemma 7.12
and `M3MomentconsClaim`) and at `s_b ∧ σ` (the family `Y` of Proposition 11.5 (c)), for the pair `(G, G^*)` of each parameter. -/
theorem exists_dampedFamily (hy : Hyps) {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : LatticeDirection M → ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianFamily P ℱ W) (S : Matrix Λ Λ ℝ) {η : ℝ} (U : List ℂ) {sJ sF : ℝ≥0}
    (hJ : 0 < heightLength (1 - sJ) η) (hF : 0 < 1 - (sF : ℝ) + η) (σ : Ω → ℝ≥0)
    (GP : ℂ → ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (hN : ∀ k sa sb, IsDoubling η sJ sF k sa sb → ∀ z ∈ U, ∀ i,
      NoiseOK P ℱ S η i sa (window sa sb σ) (GP z) fun t ω => (GP z t ω)ᴴ) :
    ∃ Y : ℕ → ℂ → Fin 3 → ℝ≥0 → Ω → Matrix Λ Λ ℂ, ∀ k sa sb, IsDoubling η sJ sF k sa sb → ∀ z ∈ U, ∀ i,
      M3.IsDampedMoment P ℱ (fun ι => W ι.toLattice) S η i sa (window sa sb σ) (GP z) (fun t ω => (GP z t ω)ᴴ)
          (Y k z i) ∧
        M3.IsDampedMoment P ℱ (fun ι => W ι.toLattice) S η i sa (fun ω => min sb (σ ω)) (GP z)
          (fun t ω => (GP z t ω)ᴴ) (Y k z i) := by
  classical
  have key : ∀ (k : ℕ) (p : ℝ≥0 × ℝ≥0), IsDoubling η sJ sF k p.1 p.2 → ∀ z ∈ U, ∀ i, ∃ Y : ℝ≥0 → Ω → Matrix Λ Λ ℂ,
      M3.IsDampedMoment P ℱ (fun ι => W ι.toLattice) S η i p.1 (window p.1 p.2 σ) (GP z) (fun t ω => (GP z t ω)ᴴ) Y :=
    fun k p hp z hz i => exists_dampedMoment hy hW S η i _ _ (le_window p.1 p.2 σ) (window_pos hF hp hJ σ)
      (hN k p.1 p.2 hp z hz i)
  refine ⟨fun k z i => if h : (∃ p : ℝ≥0 × ℝ≥0, IsDoubling η sJ sF k p.1 p.2) ∧ z ∈ U then
    (key k h.1.choose h.1.choose_spec z h.2 i).choose else 0, fun k sa sb hd z hz i => ?_⟩
  have h : (∃ p : ℝ≥0 × ℝ≥0, IsDoubling η sJ sF k p.1 p.2) ∧ z ∈ U := ⟨⟨(sa, sb), hd⟩, hz⟩
  simp only [dite_eq_left h]
  have hs := (key k h.1.choose h.1.choose_spec z h.2 i).choose_spec
  generalize (key k h.1.choose h.1.choose_spec z h.2 i).choose = Y₀ at hs ⊢
  obtain ⟨e1, e2⟩ := IsDoubling.unique hJ hF h.1.choose_spec hd
  rw [e1, e2] at hs
  exact ⟨hs, isDampedMoment_window_iff.1 hs⟩

/-- The family of `exists_dampedFamily` in the form of the hypothesis of Proposition 11.5 (c). -/
lemma dampedFamily_fc {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : LatticeDirection M → ℝ≥0 → Ω → ℝ}
    {S : Matrix Λ Λ ℝ} {η : ℝ} {U : List ℂ} {sJ sF : ℝ≥0} {σ : Ω → ℝ≥0}
    {GP : ℂ → ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {Y : ℕ → ℂ → Fin 3 → ℝ≥0 → Ω → Matrix Λ Λ ℂ}
    (hY : ∀ k sa sb, IsDoubling η sJ sF k sa sb → ∀ z ∈ U, ∀ i,
      M3.IsDampedMoment P ℱ (fun ι => W ι.toLattice) S η i sa (window sa sb σ) (GP z) (fun t ω => (GP z t ω)ᴴ)
          (Y k z i) ∧
        M3.IsDampedMoment P ℱ (fun ι => W ι.toLattice) S η i sa (fun ω => min sb (σ ω)) (GP z)
          (fun t ω => (GP z t ω)ᴴ) (Y k z i)) :
    ∀ k : ℕ, ∀ sa sb : ℝ≥0, sJ ≤ sa → sb ≤ sF → heightLength (1 - sa) η = 2 ^ k * heightLength (1 - sJ) η →
      heightLength (1 - sb) η = min (2 * heightLength (1 - sa) η) (heightLength (1 - sF) η) → ∀ z ∈ U, ∀ i : Fin 3,
        M3.IsDampedMoment P ℱ (fun ι => W ι.toLattice) S η i sa (fun ω' => min sb (σ ω')) (GP z)
          (fun t ω' => (GP z t ω')ᴴ) (Y k z i) :=
  fun k sa sb h1 h2 h3 h4 z hz i => (hY k sa sb ⟨h1, h2, h3, h4⟩ z hz i).2

end QD.Propagation
