module

public import QD.Proofs.M8Tail.Positive
public import QD.Lib.Walk

/-!
# Step 2 of Lemma 13.9: row masses of positive matrices

 The weighted row mass `wMass A w y T = ∑_{x ∈ T} Re A_{yx} w_x` of a matrix with nonnegative entries (`IsNonneg`).
* `wMass_continuation_split`: (13.25) in row masses, `X̄ = ∑_{i<m}𝒫^iX + 𝒫^mX̄`.
* `wMass_le_of_mulVec_le`, `wMass_pow_univ_le`, `wMass_one_le`: "Each power has row sums at most `R⁴` by the Ward bound in
  Step 1": `𝒫v ≤ θv`, `θ ≤ 1`, `d ≤ v ≤ V` give row sums of `𝒫^i` at most `V/d`.
* `wMass_first_sum_le`: "the first sum has row mass at most `mR⁸ℓ_in^{-8·10^{-8}}`".
* `wMass_mul_far`: "separate the sites outside the ball of radius `r'/2` about `y`" (far mass of a product).
* `wMass_pow_far`: "A path ending there has a step longer than `r'/(2m)`": `A w ≤ w` and the far mass `≤ φw` of one step at
  radius `b` give far mass `≤ kφw` of `A^k` at radius `kb` (the powers before and after the long step cost nothing in the
  weighted norm).
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace QD.M8Tail

section Mass

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The weighted row mass `∑_{x ∈ T} Re A_{yx} w_x`. -/
noncomputable def wMass (A : Matrix ι ι ℂ) (w : ι → ℝ) (y : ι) (T : Finset ι) : ℝ :=
  ∑ x ∈ T, (A y x).re * w x

omit [Fintype ι] [DecidableEq ι] in
lemma re_nonneg_of {A : Matrix ι ι ℂ} (hA : IsNonneg A) (y x : ι) : 0 ≤ (A y x).re :=
  (Complex.nonneg_iff.1 (hA y x)).1

omit [Fintype ι] [DecidableEq ι] in
lemma im_zero_of {A : Matrix ι ι ℂ} (hA : IsNonneg A) (y x : ι) : (A y x).im = 0 :=
  (Complex.nonneg_iff.1 (hA y x)).2.symm

omit [Fintype ι] [DecidableEq ι] in
lemma wMass_nonneg {A : Matrix ι ι ℂ} (hA : IsNonneg A) {w : ι → ℝ} (hw : 0 ≤ w) (y : ι) (T : Finset ι) :
    0 ≤ wMass A w y T :=
  Finset.sum_nonneg fun x _ => mul_nonneg (re_nonneg_of hA y x) (hw x)

omit [Fintype ι] [DecidableEq ι] in
lemma wMass_mono {A : Matrix ι ι ℂ} (hA : IsNonneg A) {w : ι → ℝ} (hw : 0 ≤ w) (y : ι) {T T' : Finset ι}
    (h : T ⊆ T') : wMass A w y T ≤ wMass A w y T' :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun x _ _ => mul_nonneg (re_nonneg_of hA y x) (hw x)

omit [Fintype ι] [DecidableEq ι] in
/-- Changing the weight: `w₁ ≤ cw₂` gives `wMass A w₁ ≤ c wMass A w₂`. -/
lemma wMass_le_weight {A : Matrix ι ι ℂ} (hA : IsNonneg A) {w₁ w₂ : ι → ℝ} {c : ℝ} (h : ∀ x, w₁ x ≤ c * w₂ x)
    (y : ι) (T : Finset ι) : wMass A w₁ y T ≤ c * wMass A w₂ y T := by
  unfold wMass
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  calc (A y x).re * w₁ x ≤ (A y x).re * (c * w₂ x) := mul_le_mul_of_nonneg_left (h x) (re_nonneg_of hA y x)
    _ = c * ((A y x).re * w₂ x) := by ring

omit [Fintype ι] [DecidableEq ι] in
lemma wMass_add (A B : Matrix ι ι ℂ) (w : ι → ℝ) (y : ι) (T : Finset ι) :
    wMass (A + B) w y T = wMass A w y T + wMass B w y T := by
  simp only [wMass, Matrix.add_apply, Complex.add_re, add_mul, Finset.sum_add_distrib]

omit [Fintype ι] [DecidableEq ι] in
lemma wMass_sum {κ : Type*} (s : Finset κ) (A : κ → Matrix ι ι ℂ) (w : ι → ℝ) (y : ι) (T : Finset ι) :
    wMass (∑ i ∈ s, A i) w y T = ∑ i ∈ s, wMass (A i) w y T := by
  simp only [wMass, Matrix.sum_apply, Complex.re_sum, Finset.sum_mul]
  exact Finset.sum_comm

omit [DecidableEq ι] in
/-- The row mass of a product: `wMass (AB) w y T = ∑_z Re A_{yz} wMass B w z T` for `A ≥ 0`. -/
lemma wMass_mul {A : Matrix ι ι ℂ} (hA : IsNonneg A) (B : Matrix ι ι ℂ) (w : ι → ℝ) (y : ι) (T : Finset ι) :
    wMass (A * B) w y T = ∑ z, (A y z).re * wMass B w z T := by
  simp only [wMass, Matrix.mul_apply, Complex.re_sum, Complex.mul_re, im_zero_of hA, zero_mul, sub_zero,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ => by ring

omit [DecidableEq ι] in
lemma wMass_mul_le_univ {A : Matrix ι ι ℂ} (hA : IsNonneg A) (B : Matrix ι ι ℂ) {w K : ι → ℝ} {T : Finset ι}
    (hK : ∀ z, wMass B w z T ≤ K z) (y : ι) : wMass (A * B) w y T ≤ wMass A K y Finset.univ := by
  rw [wMass_mul hA]
  exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hK z) (re_nonneg_of hA y z)

/-- (13.25) in row masses: `X̄ = ∑_{i<m}𝒫^iX + 𝒫^mX̄`, `𝒫 = δXS`. -/
lemma wMass_continuation_split (S : Matrix ι ι ℝ) (δ : ℝ) (X : Matrix ι ι ℂ)
    (hP : IsUnit (1 - (δ : ℂ) • (X * cplx S))) (m : ℕ) (w : ι → ℝ) (y : ι) (T : Finset ι) :
    wMass (continuation S δ X) w y T = ∑ i ∈ Finset.range m, wMass (((δ : ℂ) • (X * cplx S)) ^ i * X) w y T +
      wMass (((δ : ℂ) • (X * cplx S)) ^ m * continuation S δ X) w y T := by
  conv_lhs => rw [continuation_split S δ X hP m]
  rw [wMass_add, wMass_sum]

omit [DecidableEq ι] in
/-- A weighted bound `Av ≤ θv`, `θ ≤ 1`, `v ≥ 0` in row masses: `wMass A (Re v) y univ ≤ Re v_y`. -/
lemma wMass_le_of_mulVec_le {A : Matrix ι ι ℂ} (hA : IsNonneg A) {v : ι → ℂ} (hv : 0 ≤ v) {θ : ℝ} (hθ : θ ≤ 1)
    (hAv : A *ᵥ v ≤ (θ : ℂ) • v) (y : ι) : wMass A (fun x => (v x).re) y Finset.univ ≤ (v y).re := by
  have e : wMass A (fun x => (v x).re) y Finset.univ = ((A *ᵥ v) y).re := by
    simp only [wMass, Matrix.mulVec, dotProduct, Complex.re_sum, Complex.mul_re, im_zero_of hA, zero_mul, sub_zero]
  have h := (Complex.le_def.1 (hAv y)).1
  rw [Pi.smul_apply, smul_eq_mul, Complex.re_ofReal_mul] at h
  have hv0 : 0 ≤ (v y).re := (Complex.nonneg_iff.1 (hv y)).1
  rw [e]
  nlinarith

/-- `Aw ≤ w` in row masses passes to the powers. -/
lemma wMass_pow_univ_le {A : Matrix ι ι ℂ} (hA : IsNonneg A) {w : ι → ℝ}
    (hAw : ∀ z, wMass A w z Finset.univ ≤ w z) : ∀ (k : ℕ) (z : ι), wMass (A ^ k) w z Finset.univ ≤ w z := by
  intro k
  induction k with
  | zero =>
    intro z
    simp [wMass, Matrix.one_apply, apply_ite Complex.re]
  | succ k ih =>
    intro z
    rw [pow_succ']
    exact (wMass_mul_le_univ hA _ ih z).trans (hAw z)

/-- "Each power has row sums at most `R⁴` by the Ward bound": `Av ≤ θv` (`θ ≤ 1`), `d ≤ v`, `Re v ≤ V` give
`∑_x Re (A^k)_{zx} ≤ V/d`. -/
lemma wMass_one_le {A : Matrix ι ι ℂ} (hA : IsNonneg A) {v : ι → ℂ} (hv : 0 ≤ v) {θ : ℝ} (hθ : θ ≤ 1)
    (hAv : A *ᵥ v ≤ (θ : ℂ) • v) {d V : ℝ} (hd : 0 < d) (hvd : ∀ x, d ≤ (v x).re) (hvV : ∀ x, (v x).re ≤ V)
    (k : ℕ) (z : ι) : wMass (A ^ k) (fun _ => 1) z Finset.univ ≤ V / d := by
  have h1 : wMass (A ^ k) (fun _ => 1) z Finset.univ ≤ d⁻¹ * wMass (A ^ k) (fun x => (v x).re) z Finset.univ :=
    wMass_le_weight (isNonneg_pow hA k) (fun x => by rw [← div_eq_inv_mul, le_div_iff₀ hd, one_mul]; exact hvd x) _ _
  have h2 := wMass_pow_univ_le hA (wMass_le_of_mulVec_le hA hv hθ hAv) k z
  rw [div_eq_inv_mul]
  exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans (hvV z)) (inv_nonneg.2 hd.le))

omit [DecidableEq ι] in
/-- The first sum of (13.25): row sums of the powers `≤ κ` and row masses of `X` over `T` `≤ K` give
`∑_{i<m} wMass (𝒫^iX) w y T ≤ mκK`. -/
lemma wMass_first_sum_le [DecidableEq ι] {P X : Matrix ι ι ℂ} (hP : IsNonneg P) {w : ι → ℝ} {T : Finset ι} {κ K : ℝ}
    (hK : ∀ z, wMass X w z T ≤ K) (hPk : ∀ i z, wMass (P ^ i) (fun _ => 1) z Finset.univ ≤ κ) (hK0 : 0 ≤ K)
    (m : ℕ) (y : ι) : ∑ i ∈ Finset.range m, wMass (P ^ i * X) w y T ≤ m * (κ * K) := by
  have hi : ∀ i, wMass (P ^ i * X) w y T ≤ κ * K := by
    intro i
    have h1 := wMass_mul_le_univ (isNonneg_pow hP i) X (K := fun _ => K) hK y
    have h2 := wMass_le_weight (isNonneg_pow hP i) (w₁ := fun _ => K) (w₂ := fun _ => 1) (c := K)
      (fun _ => by rw [mul_one]) y Finset.univ
    nlinarith [hPk i y]
  calc ∑ i ∈ Finset.range m, wMass (P ^ i * X) w y T ≤ ∑ _i ∈ Finset.range m, κ * K := Finset.sum_le_sum fun i _ => hi i
    _ = m * (κ * K) := by simp

end Mass

section Far

variable {Λ : Finset (Fin 3 → ℤ)}

/-- The sites at `ℓ^∞` distance more than `r` from `y₀`. -/
def farSet (y₀ : Fin 3 → ℤ) (r : ℕ) : Finset Λ :=
  Finset.univ.filter fun x => r < supDist x.1 y₀

lemma mem_farSet {y₀ : Fin 3 → ℤ} {r : ℕ} {x : Λ} : x ∈ (farSet y₀ r : Finset Λ) ↔ r < supDist x.1 y₀ := by
  simp [farSet]

lemma sum_farSet {β : Type*} [AddCommMonoid β] (y₀ : Fin 3 → ℤ) (r : ℕ) (f : Λ → β) :
    ∑ x ∈ (farSet y₀ r : Finset Λ), f x = ∑ x, if r < supDist x.1 y₀ then f x else 0 := by
  rw [farSet, Finset.sum_filter]

/-- A site within `a` of `y`: the sites beyond `a + b` from `y` are beyond `b` from `z`. -/
lemma farSet_subset_of_near {y z : Fin 3 → ℤ} {a b : ℕ} (hz : supDist z y ≤ a) :
    (farSet y (a + b) : Finset Λ) ⊆ farSet z b := by
  intro x hx
  rw [mem_farSet] at hx ⊢
  have := Lib.Walk.supDist_triangle x.1 z y
  omega

/-- The far mass of a product (proof of Lemma 13.9, "separate the sites outside the ball"): with
`wMass B w z univ ≤ K₁ z` and
`wMass B w z (far z b) ≤ K₂ z`, `wMass (AB) w y (far y (a + b)) ≤ wMass A K₁ y (far y a) + wMass A K₂ y univ`. -/
lemma wMass_mul_far {A B : Matrix Λ Λ ℂ} (hA : IsNonneg A) (hB : IsNonneg B) {w : Λ → ℝ} (hw : 0 ≤ w)
    {K₁ K₂ : Λ → ℝ} (a b : ℕ) (hK₁ : ∀ z, wMass B w z Finset.univ ≤ K₁ z)
    (hK₂ : ∀ z : Λ, wMass B w z (farSet z.1 b) ≤ K₂ z) (y : Λ) :
    wMass (A * B) w y (farSet y.1 (a + b)) ≤ wMass A K₁ y (farSet y.1 a) + wMass A K₂ y Finset.univ := by
  rw [wMass_mul hA]
  change _ ≤ ∑ x ∈ farSet y.1 a, (A y x).re * K₁ x + ∑ x, (A y x).re * K₂ x
  rw [sum_farSet, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z _ => ?_
  have ha := re_nonneg_of hA y z
  have hK₂0 : 0 ≤ K₂ z := (wMass_nonneg hB hw z _).trans (hK₂ z)
  split_ifs with h
  · have hm : wMass B w z (farSet y.1 (a + b)) ≤ K₁ z :=
      (wMass_mono hB hw z (Finset.subset_univ _)).trans (hK₁ z)
    nlinarith [mul_le_mul_of_nonneg_left hm ha, mul_nonneg ha hK₂0]
  · have hm := (wMass_mono hB hw z (farSet_subset_of_near (b := b) (not_lt.1 h))).trans (hK₂ z)
    rw [zero_add]
    exact mul_le_mul_of_nonneg_left hm ha

/-- "A path ending there has a step longer than `r'/(2m)`" (proof of Lemma 13.9): `Aw ≤ w` and one-step far mass `≤ φw` at
radius
`b` give `wMass (A^k) w y (far y (kb)) ≤ kφw_y`. -/
lemma wMass_pow_far {A : Matrix Λ Λ ℂ} (hA : IsNonneg A) {w : Λ → ℝ} (hw : 0 ≤ w)
    (hAw : ∀ z, wMass A w z Finset.univ ≤ w z) {b : ℕ} {φ : ℝ} (hφ0 : 0 ≤ φ)
    (hφ : ∀ z : Λ, wMass A w z (farSet z.1 b) ≤ φ * w z) :
    ∀ (k : ℕ) (y : Λ), wMass (A ^ k) w y (farSet y.1 (k * b)) ≤ k * φ * w y := by
  intro k
  induction k with
  | zero =>
    intro y
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    unfold wMass
    refine le_of_eq (Finset.sum_eq_zero fun x hx => ?_)
    have hne : y ≠ x := by
      rintro rfl
      rw [mem_farSet, Lib.Walk.supDist_self] at hx
      exact lt_irrefl 0 hx
    rw [Matrix.one_apply_ne hne, Complex.zero_re, zero_mul]
  | succ k ih =>
    intro y
    have e : (k + 1) * b = b + k * b := by ring
    rw [pow_succ', e]
    have h := wMass_mul_far hA (isNonneg_pow hA k) hw (K₁ := w) (K₂ := fun z => k * φ * w z) b (k * b)
      (wMass_pow_univ_le hA hAw k) ih y
    have h2 := wMass_le_weight hA (w₁ := fun z => k * φ * w z) (w₂ := w) (c := k * φ) (fun _ => le_rfl) y Finset.univ
    have hkφ : 0 ≤ (k : ℝ) * φ := mul_nonneg (Nat.cast_nonneg k) hφ0
    have h3 := mul_le_mul_of_nonneg_left (hAw y) hkφ
    push_cast
    nlinarith [hφ y]

end Far

end QD.M8Tail
