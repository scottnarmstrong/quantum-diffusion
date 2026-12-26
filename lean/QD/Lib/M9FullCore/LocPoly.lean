module

public import QD.Lib.M9FullCore.Series
public import QD.Defs.M2.Localization

/-!
# Lemma 14.20: local agreement of polynomial expressions between a cube and a subcube (Step 3)

proof of Lemma 14.20 ("For the bounded inverses in (3.1) and (14.36) use the polynomials of degree
`O_N(log n)` in the proof of Lemma 14.10. Each retained product has range `O_N(J² log n)` and sees the same grid, trace
and inverse to the chosen precision in a box of radius `10J⁹` about the center"). `Agr h x ρ η A A₂`: the rows of `A` (a matrix of
the cube) on the ball of radius `ρ` about `x` agree with those of the extension by zero of `A₂` (a matrix of the subcube) up to `η`
in operator norm. Agreement passes to sums, scalar multiples, products (the radius grows by the range of the left factor),
adjoints of matrices of finite range, powers and the polynomial inverses `polyInverse`; the errors are multiplied only by operator
norms, never by the number of sites.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Lib.M9FullCore

open QD.Lib.Approx

variable {Λ Λ₂ : Finset (Fin 3 → ℤ)}

/-- The rows of `A` on the ball of radius `ρ` about `x` agree with those of the extension of `A₂` up to `η`. -/
def Agr (h : Λ₂ ⊆ Λ) (x : Fin 3 → ℤ) (ρ η : ℝ) (A : Matrix Λ Λ ℂ) (A₂ : Matrix Λ₂ Λ₂ ℂ) : Prop :=
  ‖cut (ball x ρ) * (A - ext h A₂)‖ ≤ η

lemma ext_conjTranspose (h : Λ₂ ⊆ Λ) (A : Matrix Λ₂ Λ₂ ℂ) : (ext h A)ᴴ = ext h Aᴴ := by
  simp only [ext, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

lemma cut_conjTranspose (R : Set (Fin 3 → ℤ)) : (cut R : Matrix Λ Λ ℂ)ᴴ = cut R := by
  rw [cut, Matrix.diagonal_conjTranspose]
  congr 1
  funext y
  by_cases hy : y.1 ∈ R <;> simp [Set.indicator, hy]

lemma norm_pow_le_of {n : Type*} [Fintype n] [DecidableEq n] {W : Matrix n n ℂ} {w : ℝ} (hw : 1 ≤ w) (hW : ‖W‖ ≤ w)
    (k : ℕ) : ‖W ^ k‖ ≤ w ^ k := by
  induction k with
  | zero => simpa using (norm_one_le : ‖(1 : Matrix n n ℂ)‖ ≤ 1)
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul ih hW (norm_nonneg _) (by positivity))

lemma Rng.sub' {A B : Matrix Λ Λ ℂ} {r : ℝ} (hA : Rng id r A) (hB : Rng id r B) : Rng id r (A - B) := by
  rw [sub_eq_add_neg]
  exact hA.add hB.neg

/-- The range of the polynomial inverse. -/
lemma rng_polyInverse' {r : ℝ} (hr : 0 ≤ r) (β : ℂ) (k : ℕ) {Z : Matrix Λ Λ ℂ} (hZ : Rng id r Z) :
    Rng id ((2 * k + 1) * r) (polyInverse β k Z) := by
  refine Rng.smul _ (rng_sum _ fun j hj => ?_)
  have hW : Rng id (2 * r) (1 - β • (Zᴴ * Z)) :=
    Rng.sub' (Rng.one (by positivity)) (Rng.smul _ (Rng.mul hZ.conjTranspose hZ (by linarith)))
  have hj' : (j : ℝ) + 1 ≤ k := by exact_mod_cast Finset.mem_range.1 hj
  refine Rng.mul (rng_pow hW j) hZ.conjTranspose ?_
  nlinarith

namespace Agr

variable {h : Λ₂ ⊆ Λ} {x : Fin 3 → ℤ} {ρ η η' : ℝ} {A B : Matrix Λ Λ ℂ} {A₂ B₂ : Matrix Λ₂ Λ₂ ℂ}

lemma nonneg (hA : Agr h x ρ η A A₂) : 0 ≤ η := (norm_nonneg _).trans hA

lemma mono_radius {ρ' : ℝ} (hA : Agr h x ρ η A A₂) (hρ : ρ' ≤ ρ) : Agr h x ρ' η A A₂ :=
  (norm_cut_mono x hρ _).trans hA

lemma mono (hA : Agr h x ρ η A A₂) (hη : η ≤ η') : Agr h x ρ η' A A₂ := hA.trans hη

lemma zero : Agr h x ρ 0 (0 : Matrix Λ Λ ℂ) (0 : Matrix Λ₂ Λ₂ ℂ) := by
  unfold Agr
  rw [ext_zero, sub_zero, Matrix.mul_zero, norm_zero]

lemma add (hA : Agr h x ρ η A A₂) (hB : Agr h x ρ η' B B₂) : Agr h x ρ (η + η') (A + B) (A₂ + B₂) := by
  unfold Agr at *
  rw [ext_add, show A + B - (ext h A₂ + ext h B₂) = (A - ext h A₂) + (B - ext h B₂) by abel, Matrix.mul_add]
  exact (norm_add_le _ _).trans (add_le_add hA hB)

lemma sub (hA : Agr h x ρ η A A₂) (hB : Agr h x ρ η' B B₂) : Agr h x ρ (η + η') (A - B) (A₂ - B₂) := by
  unfold Agr at *
  rw [ext_sub, show A - B - (ext h A₂ - ext h B₂) = (A - ext h A₂) - (B - ext h B₂) by abel, Matrix.mul_sub]
  exact (norm_sub_le _ _).trans (add_le_add hA hB)

lemma smul (c : ℂ) (hA : Agr h x ρ η A A₂) : Agr h x ρ (‖c‖ * η) (c • A) (c • A₂) := by
  unfold Agr at *
  rw [ext_smul, ← smul_sub, Matrix.mul_smul, norm_smul]
  exact mul_le_mul_of_nonneg_left hA (norm_nonneg _)

lemma sum {ι : Type*} (s : Finset ι) {f : ι → Matrix Λ Λ ℂ} {g : ι → Matrix Λ₂ Λ₂ ℂ} {e : ι → ℝ}
    (hf : ∀ i ∈ s, Agr h x ρ (e i) (f i) (g i)) :
    Agr h x ρ (∑ i ∈ s, e i) (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero : Agr h x ρ 0 (0 : Matrix Λ Λ ℂ) (0 : Matrix Λ₂ Λ₂ ℂ))
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- **Products**: the radius for the right factor grows by the range of the left factor of the subcube. -/
lemma mul {r a b : ℝ} (hA : Agr h x ρ η A A₂) (hB : Agr h x (ρ + r) η' B B₂) (hr : Rng id r A₂)
    (hAn : ‖A₂‖ ≤ a) (hBn : ‖B‖ ≤ b) : Agr h x ρ (η * b + a * η') (A * B) (A₂ * B₂) := by
  unfold Agr at *
  rw [ext_mul]
  refine (norm_cut_mul_sub_le (rng_ext h hr) x ρ).trans (add_le_add ?_ ?_)
  · exact mul_le_mul hA hBn (norm_nonneg _) ((norm_nonneg _).trans hA)
  · exact mul_le_mul ((norm_ext_le h A₂).trans hAn) hB (norm_nonneg _) ((norm_nonneg _).trans hAn)

/-- Agreement passes to nearby matrices in operator norm. -/
lemma of_near {d₁ d₂ : ℝ} (hA : Agr h x ρ η A A₂) (h₁ : ‖B - A‖ ≤ d₁) (h₂ : ‖B₂ - A₂‖ ≤ d₂) :
    Agr h x ρ (η + d₁ + d₂) B B₂ := by
  unfold Agr at *
  have e : cut (ball x ρ) * (B - ext h B₂) =
      cut (ball x ρ) * (A - ext h A₂) + cut (ball x ρ) * (B - A) - cut (ball x ρ) * ext h (B₂ - A₂) := by
    rw [ext_sub]
    noncomm_ring
  rw [e]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hA ?_)) ?_)
  · exact (norm_cut_mul_le _ _).trans h₁
  · exact (norm_cut_mul_le _ _).trans ((norm_ext_le h _).trans h₂)

/-- The identities agree on a ball whose sites lie in the subcube. -/
lemma one (hR : ∀ y : Λ, y.1 ∈ ball x ρ → y.1 ∈ Λ₂) : Agr h x ρ 0 1 1 := by
  unfold Agr
  rw [Matrix.mul_sub, Matrix.mul_one, cut_mul_ext_one h hR, sub_self, norm_zero]

/-- **Adjoints** of matrices of range `r`. -/
lemma conjTranspose {r : ℝ} (hA : Rng id r A) (hA₂ : Rng id r A₂) (hAg : Agr h x (ρ + r) η A A₂) :
    Agr h x ρ η Aᴴ A₂ᴴ := by
  unfold Agr at *
  have hD : Rng id r (A - ext h A₂)ᴴ := (Rng.sub' hA (rng_ext h hA₂)).conjTranspose
  have e : cut (ball x ρ) * (Aᴴ - ext h A₂ᴴ) =
      (cut (ball x (ρ + r)) * (A - ext h A₂) * cut (ball x ρ))ᴴ := by
    rw [← ext_conjTranspose, ← Matrix.conjTranspose_sub, cut_mul_of_rng hD x ρ]
    simp only [Matrix.conjTranspose_mul, cut_conjTranspose, Matrix.mul_assoc]
  rw [e, Matrix.l2_opNorm_conjTranspose]
  exact (norm_mul_cut_le _ _).trans hAg

/-- **Powers.** -/
lemma pow {r w : ℝ} (hr : 0 ≤ r) (hw : 1 ≤ w) {W : Matrix Λ Λ ℂ} {W₂ : Matrix Λ₂ Λ₂ ℂ} (hW₂r : Rng id r W₂)
    (hWn : ‖W‖ ≤ w) (hW₂n : ‖W₂‖ ≤ w) (hR : ∀ y : Λ, y.1 ∈ ball x ρ → y.1 ∈ Λ₂) (k : ℕ)
    (hAg : Agr h x (ρ + k * r) η W W₂) : Agr h x ρ (k * w ^ k * η) (W ^ k) (W₂ ^ k) := by
  induction k with
  | zero => simpa using (one hR : Agr h x ρ 0 1 1)
  | succ k ih =>
    have hη : 0 ≤ η := hAg.nonneg
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h1 := ih (hAg.mono_radius (by push_cast; nlinarith))
    rw [pow_succ, pow_succ]
    have h2 := h1.mul (r := k * r) (hAg.mono_radius (by push_cast; nlinarith)) (rng_pow hW₂r k)
      (norm_pow_le_of hw hW₂n k) hWn
    refine h2.mono ?_
    have hwk : 0 ≤ w ^ k := by positivity
    have h3 : w ^ k * η ≤ w ^ k * w * η := by nlinarith [mul_nonneg (mul_nonneg hwk hη) (sub_nonneg.2 hw)]
    have e : ((k + 1 : ℕ) : ℝ) * (w ^ k * w) * η = k * w ^ k * η * w + w ^ k * w * η := by
      push_cast
      ring
    rw [e]
    linarith

/-- The factor `1 - β Z^*Z` of the polynomial inverse. -/
lemma polyFactor {r z : ℝ} (β : ℂ) {Z : Matrix Λ Λ ℂ} {Z₂ : Matrix Λ₂ Λ₂ ℂ} (hZr : Rng id r Z)
    (hZ₂r : Rng id r Z₂) (hZn : ‖Z‖ ≤ z) (hZ₂n : ‖Z₂‖ ≤ z) (hR : ∀ y : Λ, y.1 ∈ ball x ρ → y.1 ∈ Λ₂)
    (hAg : Agr h x (ρ + r) η Z Z₂) :
    Agr h x ρ (‖β‖ * (2 * z * η)) (1 - β • (Zᴴ * Z)) (1 - β • (Z₂ᴴ * Z₂)) := by
  have h1 : Agr h x ρ (η * z + z * η) (Zᴴ * Z) (Z₂ᴴ * Z₂) :=
    (conjTranspose hZr hZ₂r hAg).mul hAg hZ₂r.conjTranspose (by rwa [Matrix.l2_opNorm_conjTranspose]) hZn
  have h2 := (one hR).sub (h1.smul β)
  refine h2.mono (le_of_eq ?_)
  ring

/-- **The polynomial inverse** of a matrix of range `r` (proof of Lemma 14.20). -/
lemma polyInverse {r z : ℝ} (hr : 0 ≤ r) (hz : 0 ≤ z) (β : ℂ) (k : ℕ) {Z : Matrix Λ Λ ℂ} {Z₂ : Matrix Λ₂ Λ₂ ℂ}
    (hZr : Rng id r Z) (hZ₂r : Rng id r Z₂) (hZn : ‖Z‖ ≤ z) (hZ₂n : ‖Z₂‖ ≤ z)
    (hR : ∀ y : Λ, y.1 ∈ ball x (ρ + (2 * k + 1) * r) → y.1 ∈ Λ₂)
    (hAg : Agr h x (ρ + (2 * k + 1) * r) η Z Z₂) :
    Agr h x ρ (‖β‖ * (k * ((1 + ‖β‖ * z ^ 2) ^ k * (2 * k * ‖β‖ * z ^ 2 + 1) * η)))
      (QD.polyInverse β k Z) (QD.polyInverse β k Z₂) := by
  have hη : 0 ≤ η := hAg.nonneg
  set w := 1 + ‖β‖ * z ^ 2 with hw
  have hw1 : 1 ≤ w := le_add_of_nonneg_right (by positivity)
  have hWn : ∀ (Y : Matrix Λ Λ ℂ), ‖Y‖ ≤ z → ‖1 - β • (Yᴴ * Y)‖ ≤ w := by
    intro Y hY
    refine (norm_sub_le _ _).trans (add_le_add norm_one_le ?_)
    rw [norm_smul]
    refine mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans ?_) (norm_nonneg _)
    rw [Matrix.l2_opNorm_conjTranspose, sq]
    exact mul_le_mul hY hY (norm_nonneg _) hz
  have hWn₂ : ‖1 - β • (Z₂ᴴ * Z₂)‖ ≤ w := by
    refine (norm_sub_le _ _).trans (add_le_add norm_one_le ?_)
    rw [norm_smul]
    refine mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans ?_) (norm_nonneg _)
    rw [Matrix.l2_opNorm_conjTranspose, sq]
    exact mul_le_mul hZ₂n hZ₂n (norm_nonneg _) hz
  have hW₂r : Rng id (2 * r) (1 - β • (Z₂ᴴ * Z₂)) :=
    Rng.sub' (Rng.one (by positivity)) (Rng.smul _ (Rng.mul hZ₂r.conjTranspose hZ₂r (by linarith)))
  have hterm : ∀ j ∈ Finset.range k, Agr h x ρ (w ^ k * (2 * k * ‖β‖ * z ^ 2 + 1) * η)
      ((1 - β • (Zᴴ * Z)) ^ j * Zᴴ) ((1 - β • (Z₂ᴴ * Z₂)) ^ j * Z₂ᴴ) := by
    intro j hj
    have hjk : (j : ℝ) + 1 ≤ k := by exact_mod_cast Finset.mem_range.1 hj
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hball : ∀ ρ', ρ' ≤ ρ + (2 * k + 1) * r → ∀ y : Λ, y.1 ∈ ball x ρ' → y.1 ∈ Λ₂ :=
      fun ρ' hρ' y hy => hR y (ball_mono hρ' hy)
    have hF : Agr h x (ρ + j * (2 * r)) (‖β‖ * (2 * z * η)) (1 - β • (Zᴴ * Z)) (1 - β • (Z₂ᴴ * Z₂)) :=
      polyFactor β hZr hZ₂r hZn hZ₂n (hball _ (by nlinarith))
        (hAg.mono_radius (by nlinarith))
    have hP := pow (by positivity : 0 ≤ 2 * r) hw1 hW₂r (hWn Z hZn) hWn₂ (hball _ (by nlinarith)) j hF
    have hC : Agr h x (ρ + j * (2 * r)) η Zᴴ Z₂ᴴ :=
      conjTranspose hZr hZ₂r (hAg.mono_radius (by nlinarith))
    have hM := hP.mul hC (rng_pow hW₂r j) (norm_pow_le_of hw1 hWn₂ j)
      (by rwa [Matrix.l2_opNorm_conjTranspose] : ‖Zᴴ‖ ≤ z)
    refine hM.mono ?_
    have hwj : w ^ j ≤ w ^ k := pow_le_pow_right₀ hw1 (by exact_mod_cast (Finset.mem_range.1 hj).le)
    have hb : 0 ≤ ‖β‖ := norm_nonneg β
    have hA : (j : ℝ) * w ^ j * (‖β‖ * (2 * z * η)) * z ≤ k * w ^ k * (‖β‖ * (2 * z * η)) * z := by
      have : (0 : ℝ) ≤ ‖β‖ * (2 * z * η) * z := by positivity
      have h4 : (j : ℝ) * w ^ j ≤ k * w ^ k :=
        mul_le_mul (by linarith) hwj (by positivity) (by linarith)
      nlinarith
    have hB : w ^ j * η ≤ w ^ k * η := mul_le_mul_of_nonneg_right hwj hη
    have e : w ^ k * (2 * k * ‖β‖ * z ^ 2 + 1) * η = k * w ^ k * (‖β‖ * (2 * z * η)) * z + w ^ k * η := by ring
    rw [e]
    linarith
  have hS := sum (Finset.range k) hterm
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hS
  exact hS.smul β

end Agr

end QD.Lib.M9FullCore
