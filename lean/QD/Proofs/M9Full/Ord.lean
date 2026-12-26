module

public import QD.Lib.M9FullCore.RealOrd
public import QD.Lib.M9FullCore.StepF
public import QD.Lib.M9FullCore.Geometry
public import QD.Lib.MatrixBasics
public import QD.Lib.Approx
public import QD.Lib.RealFactors

/-!
# Lemma 14.20: the transfer asymmetry under the change of parameter

Source: ("Returning to `E` on both cubes changes these restrictions by at most `CJ^{-5}`. Tiling
as in Step 2 and using (14.26) and (14.34) gives (14.38)"). `transfer_asym_shift`: the asymmetry of the transfer at one parameter from that at the other, the two
two-resolvent matrices within `d` (`RealOrd.transfer_shift_le`); `band_facts`: the band data `‖τX‖ ≤ 2`, invertibility and
inverse `≤ 6` (for `CubeBand`) from a conjugate error `≤ 1/12` against the real reference.
-/

@[expose] public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.M9Full

open QD.Lib.M9FullCore

/-- **The transfer asymmetry at one parameter from that at another.** -/
lemma transfer_asym_shift {n : Type*} [Fintype n] [DecidableEq n] {S : Matrix n n ℝ} (hS : ‖cplx S‖ ≤ 1)
    (hL : ‖1 - cplx S‖ ≤ 2) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) {E : ℝ} (hE : E ^ 2 ≤ 4) {X X' : Matrix n n ℂ}
    {e₁ e₂ d a : ℝ} (hK : ‖((1 - s : ℝ) : ℂ) • walkKernel S s (mscBoundary E) (conj (mscBoundary E))‖ ≤ 1)
    (hX : ‖((1 - s : ℝ) : ℂ) • (X - walkKernel S s (mscBoundary E) (conj (mscBoundary E)))‖ ≤ e₁) (he₁ : e₁ ≤ 1 / 12)
    (hX' : ‖((1 - s : ℝ) : ℂ) • (X' - walkKernel S s (mscBoundary E) (conj (mscBoundary E)))‖ ≤ e₂)
    (he₂ : e₂ ≤ 1 / 12) (hd : ‖X' - X‖ ≤ d)
    (ha : ‖transfer S (1 - s) X' - (transfer S (1 - s) X')ᵀ‖ ≤ a) :
    ‖transfer S (1 - s) X - (transfer S (1 - s) X)ᵀ‖ ≤ 2 * ((6 + 2 * 6 ^ 3) * ((1 - s) * d)) + a := by
  have h := transfer_shift_le hS hL hs0 hs1 hE hK hX he₁ hX' he₂ hd
  rw [norm_sub_rev] at h
  linarith [norm_asym_le_of_near (transfer S (1 - s) X) (transfer S (1 - s) X')]

/-- **The band data at a parameter with a small conjugate error.** -/
lemma band_facts {n : Type*} [Fintype n] [DecidableEq n] {S : Matrix n n ℝ} (hS : ‖cplx S‖ ≤ 1) {s τ : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s < 1) (hτ : 1 - s = τ) {E : ℝ} (hE : E ^ 2 ≤ 4) {X : Matrix n n ℂ} {e : ℝ}
    (hK : ‖((τ : ℝ) : ℂ) • walkKernel S s (mscBoundary E) (conj (mscBoundary E))‖ ≤ 1)
    (hX : ‖((τ : ℝ) : ℂ) • (X - walkKernel S s (mscBoundary E) (conj (mscBoundary E)))‖ ≤ e) (he : e ≤ 1 / 12) :
    ‖((τ : ℝ) : ℂ) • X‖ ≤ 2 ∧ IsUnit (1 + ((τ : ℝ) : ℂ) • (X * (1 - cplx S))) ∧
      ‖(1 + ((τ : ℝ) : ℂ) • (X * (1 - cplx S)))⁻¹‖ ≤ 6 := by
  subst hτ
  obtain ⟨hU, hinv⟩ := isUnit_and_norm_inv_le_six hS hs0 hs1 hE hX he
  refine ⟨?_, hU, hinv⟩
  have e2 : ((1 - s : ℝ) : ℂ) • X = ((1 - s : ℝ) : ℂ) • (X - walkKernel S s (mscBoundary E) (conj (mscBoundary E))) +
      ((1 - s : ℝ) : ℂ) • walkKernel S s (mscBoundary E) (conj (mscBoundary E)) := by
    rw [← smul_add, sub_add_cancel]
  rw [e2]
  exact (norm_add_le _ _).trans (by linarith)

/-- `‖1 - S‖ ≤ 2` for the walk on every set. -/
lemma one_sub_walk_le {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    (Λ' : Finset (Fin 3 → ℤ)) : ‖1 - cplx (walkMatrix c Λ')‖ ≤ 2 :=
  (norm_sub_le_of_le QD.Lib.Approx.norm_one_le (QD.Lib.Moment.norm_cplx_walkMatrix_le hc hdeg)).trans
    (le_of_eq (by norm_num))

/-- **(14.38) on the full cube**: `‖𝒞⁰ - (𝒞⁰)ᵗ‖` from the band data at the common parameter on the cube
and on every subcube `Λₓ`, the transfer asymmetries of the subcubes at `E`, and the returns to `E`. -/
theorem ord_at {M : ℕ} (hM : 1 ≤ M) {a₀ : Fin 3 → ℤ} {n m : ℕ} (hk : m ≤ n) {c : Cond} (hc : ∀ x j, 0 ≤ c x j)
    (hdeg : ∀ x, c.degree x ≤ 1 / 2) {s τ E : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (hτ : 1 - s = τ) (hE : E ^ 2 ≤ 4)
    {β : ℂ} {mdeg L : ℕ} (hL : 0 < L) {r a b C c' tl Gb η eE d e₁ e₂ : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) (hC : 0 ≤ C)
    (htl : 0 ≤ tl) (hη : 0 ≤ η) (heE : 0 ≤ eE) (hd0 : 0 ≤ d) (he₁ : e₁ ≤ 1 / 12) (he₂ : e₂ ≤ 1 / 12)
    (hRL : (2 * mdeg + 1) * (r + 1) + r ≤ L) (hin : 3 * (L : ℝ) + 2 ≤ (((m + 1) / 2 : ℕ) : ℝ))
    (𝒬 : Matrix (cube a₀ n) (cube a₀ n) ℂ) (g : cube a₀ n → ℂ) (G G₁ : Matrix (cube a₀ n × Fin M) (cube a₀ n × Fin M) ℂ)
    (hT : ‖realT 𝒬 s E g - 1‖ ≤ 1)
    (hX : ‖((τ : ℝ) : ℂ) • (twoRes G Gᴴ - walkKernel (walkMatrix c (cube a₀ n)) s (mscBoundary E)
      (conj (mscBoundary E)))‖ ≤ e₁)
    (hX₁ : ‖((τ : ℝ) : ℂ) • (twoRes G₁ G₁ᴴ - walkKernel (walkMatrix c (cube a₀ n)) s (mscBoundary E)
      (conj (mscBoundary E)))‖ ≤ e₂)
    (hd : ‖twoRes G₁ G₁ᴴ - twoRes G Gᴴ‖ ≤ d) (hB₁ : CubeBand c (cube a₀ n) τ β mdeg r a b C c' tl Gb G₁)
    (G₂ G₂E : ∀ x : cube a₀ n, Matrix (inwardSubcube a₀ n x.1 m × Fin M) (inwardSubcube a₀ n x.1 m × Fin M) ℂ)
    (hB₂ : ∀ x : cube a₀ n, CubeBand c (inwardSubcube a₀ n x.1 m) τ β mdeg r a b C c' tl Gb (G₂ x))
    (hX₂ : ∀ x : cube a₀ n, ‖((τ : ℝ) : ℂ) • (twoRes (G₂ x) (G₂ x)ᴴ - walkKernel (walkMatrix c (inwardSubcube a₀ n x.1 m)) s
      (mscBoundary E) (conj (mscBoundary E)))‖ ≤ e₂)
    (hX₂E : ∀ x : cube a₀ n, ‖((τ : ℝ) : ℂ) • (twoRes (G₂E x) (G₂E x)ᴴ - walkKernel (walkMatrix c (inwardSubcube a₀ n x.1 m)) s
      (mscBoundary E) (conj (mscBoundary E)))‖ ≤ e₁)
    (hd₂ : ∀ x : cube a₀ n, ‖twoRes (G₂ x) (G₂ x)ᴴ - twoRes (G₂E x) (G₂E x)ᴴ‖ ≤ d)
    (hasym : ∀ x : cube a₀ n, ‖transfer (walkMatrix c (inwardSubcube a₀ n x.1 m)) τ (twoRes (G₂E x) (G₂E x)ᴴ) -
      (transfer (walkMatrix c (inwardSubcube a₀ n x.1 m)) τ (twoRes (G₂E x) (G₂E x)ᴴ))ᵀ‖ ≤ eE)
    (hrow : ∀ x : cube a₀ n, ∀ y : inwardSubcube a₀ n x.1 m, (supDist y.1 x.1 : ℝ) ≤ 3 * L →
      ‖siteProj M (⟨y.1, inwardSubcube_subset x.1 hk y.2⟩ : cube a₀ n) * (G₁ - extendByZero (G₂ x))‖ ≤ η) :
    ‖realC (walkMatrix c (cube a₀ n)) 𝒬 s E g G - (realC (walkMatrix c (cube a₀ n)) 𝒬 s E g G)ᵀ‖ ≤
      4 * (2 * ((6 + 2 * 6 ^ 3) * (τ * d)) +
        (2 * (0 + bandErr C c' (‖(τ : ℂ)‖ * (Gb * tl)) a b mdeg) +
          √27 * ((2 * bandErr C c' (‖(τ : ℂ)‖ * (Gb * tl)) a b mdeg + (2 * ((6 + 2 * 6 ^ 3) * (τ * d)) + eE)) +
            (cube a₀ n).card * (2 * agrErr β mdeg C c' (‖(τ : ℂ)‖ * (Gb * tl)) a b ‖(τ : ℂ)‖
              ((cube a₀ n).card * (η * (2 * Gb + η))))))) := by
  subst hτ
  have hS := fun Λ' : Finset (Fin 3 → ℤ) => QD.Lib.Moment.norm_cplx_walkMatrix_le (Λ := Λ') hc hdeg
  have hτ0 : 0 ≤ 1 - s := by linarith
  have hK : ∀ Λ' : Finset (Fin 3 → ℤ), ‖((1 - s : ℝ) : ℂ) • walkKernel (walkMatrix c Λ') s (mscBoundary E)
      (conj (mscBoundary E))‖ ≤ 1 := fun Λ' => by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hτ0]
    have h := QD.Lib.RealFactors.norm_kernel_opp (Λ := Λ') hc hdeg hE hs0 hs1
    calc (1 - s) * _ ≤ (1 - s) * (1 - s)⁻¹ := mul_le_mul_of_nonneg_left h hτ0
      _ = 1 := mul_inv_cancel₀ (by linarith)
  -- the subcube asymmetries at the common parameter
  have he₀ : ∀ x : cube a₀ n, ‖transfer (walkMatrix c (inwardSubcube a₀ n x.1 m)) (1 - s) (twoRes (G₂ x) (G₂ x)ᴴ) -
      (transfer (walkMatrix c (inwardSubcube a₀ n x.1 m)) (1 - s) (twoRes (G₂ x) (G₂ x)ᴴ))ᵀ‖ ≤
        2 * ((6 + 2 * 6 ^ 3) * ((1 - s) * d)) + eE := fun x =>
    transfer_asym_shift (hS _) (one_sub_walk_le hc hdeg _) hs0 hs1 hE (hK _) (hX₂ x) he₂ (hX₂E x) he₁
      (by rw [norm_sub_rev]; exact hd₂ x) (hasym x)
  have hRL' : ((2 * mdeg + 1) * (r + 1) + r : ℝ) ≤ L := hRL
  have hF := norm_transfer_asym_of_sub hM c (1 - s) β mdeg a₀ hL hr ha hC htl hη
    (e₀ := 2 * ((6 + 2 * 6 ^ 3) * ((1 - s) * d)) + eE) (by positivity) hRL
    (one_sub_walk_le hc hdeg) _ G₁ (δ₁ := 0) (by rw [sub_self, norm_zero]) hB₁ fun x => by
      refine ⟨_, inwardSubcube_subset x.1 hk, G₂ x, hB₂ x, he₀ x, fun w hw hwx => ?_, fun w hw => ?_⟩
      · refine mem_inwardSubcube_of_near hw ?_
        have : ((supDist w x.1 + 1 : ℕ) : ℝ) ≤ (((m + 1) / 2 : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      · have hw' := mem_ball.1 hw
        have hwm : w.1 ∈ inwardSubcube a₀ n x.1 m := by
          refine mem_inwardSubcube_of_near w.2 ?_
          have : ((supDist w.1 x.1 + 1 : ℕ) : ℝ) ≤ (((m + 1) / 2 : ℕ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
        exact hrow x ⟨w.1, hwm⟩ (by linarith)
  have hFE := transfer_asym_shift (hS _) (one_sub_walk_le hc hdeg _) hs0 hs1 hE (hK _) hX he₁ hX₁ he₂ hd hF
  exact realord_full hT hFE

end QD.M9Full
