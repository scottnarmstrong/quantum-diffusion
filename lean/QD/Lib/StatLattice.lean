module

public import QD.Lib.StatField
public import QD.Lib.MeansSeen

/-!
# Library: restricting a stationary field to a cube (§16.3, proof of Proposition 16.1)

On a sample where the form of `B_J` is the kernel form of its matrix entries, with range `N`, symmetric and translation
covariant, the rows of `B_J F` at the sites of `[-k, k]³` are the rows of the lattice form applied to `F` restricted to
`[-(k + N), k + N]³`; the bounds (16.18) on the cube and the Cauchy–Schwarz inequality for the boundary strip give
pointwise bounds. The quadratic form of `B_J` is the kernel form on finitely supported fields (the reconstructed data are linear
in the field).
-/

@[expose] public section

open MeasureTheory

namespace QD.Lib.StatLattice

open QD.Lib.StatField

section Lattice

variable {M : ℕ}

/-- The indices `(x, a)`, `x ∈ S`. -/
def idx (S : Finset Site) : Finset (Site × Option (Fin 3)) :=
  S ×ˢ Finset.univ

/-- `p` vanishes off `S`. -/
def Supp (S : Finset Site) (p : EdgeScalarField Site) : Prop :=
  ∀ x ∉ S, ∀ a, p x a = 0

/-- `‖p‖²` over the sites of `S`. -/
def ns (S : Finset Site) (p : EdgeScalarField Site) : ℝ :=
  ∑ x ∈ S, ∑ a, p x a * p x a

/-- The kernel form `∑_{(x,a),(y,b)} p(x)_a B_J(ω)_{(x,a),(y,b)} p'(y)_b` over the sites of `S`. -/
noncomputable def kform (sol : UpperSolMap M) (E J : ℝ) (ω : Input M) (S : Finset Site) (p p' : EdgeScalarField Site) : ℝ :=
  ∑ i ∈ idx S, ∑ j ∈ idx S, p i.1 i.2 * statKernel sol E J ω i.1 i.2 j.1 j.2 * p' j.1 j.2

/-- The form of `diag(c, 1)` over the sites of `S`. -/
def diagForm (ω : Input M) (S : Finset Site) (p : EdgeScalarField Site) : ℝ :=
  ∑ x ∈ S, ((∑ i : Fin 3, ω.1 x i * p x (some i) * p x (some i)) + p x none * p x none)

/-- The facts of `EllipticClaim` and of the expansion of the form at one sample: range `N`, symmetric entries, the quadratic
form
is the kernel form, coercivity `c`, bound `2`, and distance `ε` to `diag(c, 1)`, on fields vanishing off a finite set. -/
structure SampleOK (sol : UpperSolMap M) (E J : ℝ) (N : ℕ) (c ε : ℝ) (ω : Input M) : Prop where
  cnn : 0 ≤ c
  range : ∀ x a y b, N < supDist x y → statKernel sol E J ω x a y b = 0
  symm : ∀ x a y b, statKernel sol E J ω x a y b = statKernel sol E J ω y b x a
  expand : ∀ S p, Supp S p → statQuadB sol E J ω p = kform sol E J ω S p p
  coer : ∀ S p, Supp S p → c * ns S p ≤ statQuadB sol E J ω p
  bdd : ∀ S p, Supp S p → statQuadB sol E J ω p ≤ 2 * ns S p
  diag : ∀ S p, Supp S p → |statQuadB sol E J ω p - diagForm ω S p| ≤ ε * ns S p

variable {sol : UpperSolMap M} {E J : ℝ} {ω : Input M} {S : Finset Site} {N : ℕ} {c ε : ℝ}

/-! ### The kernel form -/

lemma Supp.add {p p' : EdgeScalarField Site} (hp : Supp S p) (hp' : Supp S p') : Supp S (p + p') := fun x hx a => by
  simp [hp x hx a, hp' x hx a]

lemma Supp.sub {p p' : EdgeScalarField Site} (hp : Supp S p) (hp' : Supp S p') : Supp S (p - p') := fun x hx a => by
  simp [hp x hx a, hp' x hx a]

lemma Supp.smul (t : ℝ) {p : EdgeScalarField Site} (hp : Supp S p) : Supp S (t • p) := fun x hx a => by
  simp [hp x hx a]

lemma kform_add_left (p₁ p₂ p' : EdgeScalarField Site) :
    kform sol E J ω S (p₁ + p₂) p' = kform sol E J ω S p₁ p' + kform sol E J ω S p₂ p' := by
  simp only [kform, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma kform_sub_left (p₁ p₂ p' : EdgeScalarField Site) :
    kform sol E J ω S (p₁ - p₂) p' = kform sol E J ω S p₁ p' - kform sol E J ω S p₂ p' := by
  simp only [kform, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma kform_add_right (p p₁ p₂ : EdgeScalarField Site) :
    kform sol E J ω S p (p₁ + p₂) = kform sol E J ω S p p₁ + kform sol E J ω S p p₂ := by
  simp only [kform, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma kform_sub_right (p p₁ p₂ : EdgeScalarField Site) :
    kform sol E J ω S p (p₁ - p₂) = kform sol E J ω S p p₁ - kform sol E J ω S p p₂ := by
  simp only [kform, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma kform_smul_left (t : ℝ) (p p' : EdgeScalarField Site) :
    kform sol E J ω S (t • p) p' = t * kform sol E J ω S p p' := by
  simp only [kform, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma kform_smul_right (t : ℝ) (p p' : EdgeScalarField Site) :
    kform sol E J ω S p (t • p') = t * kform sol E J ω S p p' := by
  simp only [kform, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma kform_comm (hs : ∀ x a y b, statKernel sol E J ω x a y b = statKernel sol E J ω y b x a)
    (p p' : EdgeScalarField Site) : kform sol E J ω S p p' = kform sol E J ω S p' p := by
  unfold kform
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hs j.1 j.2 i.1 i.2]
  ring

/-- The bilinear form of `B_J` is the kernel form. -/
lemma form_expand (hω : SampleOK sol E J N c ε ω) {p p' : EdgeScalarField Site} (hp : Supp S p) (hp' : Supp S p') :
    statFormB sol E J ω p p' = kform sol E J ω S p p' := by
  unfold statFormB polarize
  rw [hω.expand S _ (hp.add hp'), hω.expand S _ (hp.sub hp'), kform_add_left, kform_add_right, kform_add_right,
    kform_sub_left, kform_sub_right, kform_sub_right, kform_comm hω.symm p' p]
  ring

lemma ns_nonneg (p : EdgeScalarField Site) : 0 ≤ ns S p :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma ns_add_le (p p' : EdgeScalarField Site) : ns S (p + p') ≤ 2 * ns S p + 2 * ns S p' := by
  simp only [ns, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun a _ => by
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (p x a - p' x a)]

lemma ns_sub_le (p p' : EdgeScalarField Site) : ns S (p - p') ≤ 2 * ns S p + 2 * ns S p' := by
  simp only [ns, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun a _ => by
    simp only [Pi.sub_apply]
    nlinarith [sq_nonneg (p x a + p' x a)]

lemma ns_smul (t : ℝ) (p : EdgeScalarField Site) : ns S (t • p) = t * t * ns S p := by
  simp only [ns, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => by ring

/-- The Cauchy–Schwarz inequality for the kernel form: `|B(u, v)| ≤ t‖u‖² + ‖v‖²/t`. -/
lemma kform_abs_le (hω : SampleOK sol E J N c ε ω) {u v : EdgeScalarField Site} (hu : Supp S u) (hv : Supp S v)
    {t : ℝ} (ht : 0 < t) : |kform sol E J ω S u v| ≤ t * ns S u + ns S v / t := by
  set s := √t with hs
  have hss : s * s = t := Real.mul_self_sqrt ht.le
  have hs0 : s ≠ 0 := (Real.sqrt_pos.2 ht).ne'
  have e : kform sol E J ω S u v = kform sol E J ω S (s • u) (s⁻¹ • v) := by
    rw [kform_smul_left, kform_smul_right, ← mul_assoc, mul_inv_cancel₀ hs0, one_mul]
  have hu' := hu.smul s
  have hv' := hv.smul s⁻¹
  rw [e, ← form_expand hω hu' hv']
  unfold statFormB polarize
  have h1 := hω.bdd S _ (hu'.add hv')
  have h2 := hω.coer S _ (hu'.sub hv')
  have h3 := hω.coer S _ (hu'.add hv')
  have h4 := hω.bdd S _ (hu'.sub hv')
  have h5 := ns_add_le (S := S) (s • u) (s⁻¹ • v)
  have h6 := ns_sub_le (S := S) (s • u) (s⁻¹ • v)
  have h7 := mul_nonneg hω.cnn (ns_nonneg (S := S) (s • u - s⁻¹ • v))
  have h8 := mul_nonneg hω.cnn (ns_nonneg (S := S) (s • u + s⁻¹ • v))
  have e1 : ns S (s • u) = t * ns S u := by rw [ns_smul, hss]
  have e2 : ns S (s⁻¹ • v) = ns S v / t := by
    rw [ns_smul, ← hss]
    field_simp
  rw [e1, e2] at h5 h6
  rw [abs_le]
  constructor <;> linarith

/-! ### Restriction of a stationary field to a cube -/

/-- The lattice field `x ↦ F(τ_x ω)` on `T`, zero off `T`. -/
def lift (F : Input M → Option (Fin 3) → ℝ) (T : Finset Site) (ω : Input M) : EdgeScalarField Site :=
  fun x a => if x ∈ T then F (inputShift x ω) a else 0

lemma supp_lift (F : Input M → Option (Fin 3) → ℝ) {T : Finset Site} (hT : T ⊆ S) : Supp S (lift F T ω) :=
  fun x hx a => by
    have : x ∉ T := fun h => hx (hT h)
    simp [lift, this]

/-- `|F(τ_x ω)|²` summed over the sites of `T`. -/
def nsum (F : Input M → Option (Fin 3) → ℝ) (T : Finset Site) (ω : Input M) : ℝ :=
  ∑ x ∈ T, ∑ a, F (inputShift x ω) a * F (inputShift x ω) a

/-- The `diag(c, 1)` density `∑_i c_{0,e_i} F_i² + F_s²` of a stationary field. -/
def dfun (F : Input M → Option (Fin 3) → ℝ) (ω : Input M) : ℝ :=
  (∑ i : Fin 3, ω.1 0 i * F ω (some i) * F ω (some i)) + F ω none * F ω none

lemma ns_lift (F : Input M → Option (Fin 3) → ℝ) {T : Finset Site} (hT : T ⊆ S) :
    ns S (lift F T ω) = nsum F T ω := by
  unfold ns nsum
  rw [← Finset.sum_subset hT fun x _ hx => by simp [lift, hx]]
  exact Finset.sum_congr rfl fun x hx => by simp [lift, hx]

lemma diag_lift (F : Input M → Option (Fin 3) → ℝ) :
    diagForm ω S (lift F S ω) = ∑ x ∈ S, dfun F (inputShift x ω) := by
  unfold diagForm dfun
  exact Finset.sum_congr rfl fun x hx => by simp [lift, hx, inputShift, translate]

lemma lift_split (F : Input M → Option (Fin 3) → ℝ) {T : Finset Site} (hT : T ⊆ S) :
    lift F T ω = lift F S ω - lift F (S \ T) ω := by
  funext x a
  by_cases hx : x ∈ T
  · simp [lift, hx, hT hx]
  · by_cases hxS : x ∈ S <;> simp [lift, hx, hxS]

/-- The row of `B_J G` at a site `x` of `[-k, k]³` is the row of the lattice form on `[-(k + N), k + N]³`. -/
lemma row_eq (hω : SampleOK sol E J N c ε ω)
    (hcov : ∀ z x a y b, statKernel sol E J (inputShift z ω) x a y b = statKernel sol E J ω (x + z) a (y + z) b)
    {k : ℕ} {x : Site} (hx : x ∈ sbox k) (G : Input M → Option (Fin 3) → ℝ) (a : Option (Fin 3)) :
    statApply sol E J G (inputShift x ω) a =
      ∑ y ∈ sbox (k + N), ∑ b, statKernel sol E J ω x a y b * G (inputShift y ω) b := by
  set g : Site → ℝ := fun y => ∑ b, statKernel sol E J ω x a y b * G (inputShift y ω) b with hg
  have e : (fun y => ∑ b, statKernel sol E J (inputShift x ω) 0 a y b * G (inputShift y (inputShift x ω)) b) =
      fun y => g (Equiv.addRight x y) := by
    funext y
    simp only [hg, Equiv.coe_addRight, hcov, zero_add, shift_shift, add_comm x y]
  unfold statApply
  rw [e, finsum_comp_equiv (Equiv.addRight x)]
  refine finsum_eq_sum_of_support_subset _ fun y hy => ?_
  by_contra hyS
  refine hy (Finset.sum_eq_zero fun b _ => ?_)
  have hlt : N < supDist x y := by
    by_contra hle
    exact hyS (mem_sbox_of_supDist hx (not_lt.1 hle))
  rw [hω.range x a y b hlt, zero_mul]

/-- The sum over `[-k, k]³` of `⟨F, B_J G⟩` at the translates is the lattice form of the restrictions. -/
lemma interior_eq (hω : SampleOK sol E J N c ε ω)
    (hcov : ∀ z x a y b, statKernel sol E J (inputShift z ω) x a y b = statKernel sol E J ω (x + z) a (y + z) b)
    (F G : Input M → Option (Fin 3) → ℝ) (k : ℕ) :
    ∑ x ∈ sbox k, ∑ a, F (inputShift x ω) a * statApply sol E J G (inputShift x ω) a =
      kform sol E J ω (sbox (k + N)) (lift F (sbox k) ω) (lift G (sbox (k + N)) ω) := by
  have hsub : sbox k ⊆ sbox (k + N) := fun x hx => by
    rw [mem_sbox] at hx ⊢
    intro i
    have := hx i
    push_cast
    omega
  unfold kform idx
  simp_rw [Finset.sum_product]
  symm
  rw [← Finset.sum_subset hsub fun x _ hx => by simp [lift, hx]]
  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun a _ => ?_
  rw [row_eq hω hcov hx, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [lift, hx, hy, ite_true]
  ring

/-! ### Pointwise bounds -/

/-- `∑_{x ∈ [-k,k]³} ⟨F, B_J G⟩(τ_x ω)`. -/
noncomputable def interior (sol : UpperSolMap M) (E J : ℝ) (F G : Input M → Option (Fin 3) → ℝ) (k : ℕ)
    (ω : Input M) : ℝ :=
  ∑ x ∈ sbox k, ∑ a, F (inputShift x ω) a * statApply sol E J G (inputShift x ω) a

lemma sbox_sub (k N : ℕ) : sbox k ⊆ sbox (k + N) := fun x hx => by
  rw [mem_sbox] at hx ⊢
  intro i
  have := hx i
  push_cast
  omega

variable (hω : SampleOK sol E J N c ε ω)
  (hcov : ∀ z x a y b, statKernel sol E J (inputShift z ω) x a y b = statKernel sol E J ω (x + z) a (y + z) b)
include hω hcov

private lemma interior_split (F G : Input M → Option (Fin 3) → ℝ) (k : ℕ) :
    interior sol E J F G k ω = kform sol E J ω (sbox (k + N)) (lift F (sbox (k + N)) ω) (lift G (sbox (k + N)) ω) -
      kform sol E J ω (sbox (k + N)) (lift F (sbox (k + N) \ sbox k) ω) (lift G (sbox (k + N)) ω) := by
  rw [interior, interior_eq hω hcov, lift_split F (sbox_sub k N), kform_sub_left]

lemma pt_coer (F : Input M → Option (Fin 3) → ℝ) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    (c - 1 / t) * nsum F (sbox (k + N)) ω - t * nsum F (sbox (k + N) \ sbox k) ω ≤ interior sol E J F F k ω := by
  have hS := supp_lift (ω := ω) F (subset_refl (sbox (k + N)))
  have hB := supp_lift (ω := ω) F (Finset.sdiff_subset (s := sbox (k + N)) (t := sbox k))
  have h1 := hω.coer _ _ hS
  rw [hω.expand _ _ hS] at h1
  have h2 := abs_le.1 (kform_abs_le hω hB hS ht)
  rw [ns_lift F (subset_refl _)] at h1 h2
  rw [ns_lift F Finset.sdiff_subset] at h2
  rw [interior_split hω hcov]
  have : (c - 1 / t) * nsum F (sbox (k + N)) ω = c * nsum F (sbox (k + N)) ω - nsum F (sbox (k + N)) ω / t := by ring
  linarith [h2.2]

lemma pt_bdd (F : Input M → Option (Fin 3) → ℝ) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    interior sol E J F F k ω ≤ (2 + 1 / t) * nsum F (sbox (k + N)) ω + t * nsum F (sbox (k + N) \ sbox k) ω := by
  have hS := supp_lift (ω := ω) F (subset_refl (sbox (k + N)))
  have hB := supp_lift (ω := ω) F (Finset.sdiff_subset (s := sbox (k + N)) (t := sbox k))
  have h1 := hω.bdd _ _ hS
  rw [hω.expand _ _ hS] at h1
  have h2 := abs_le.1 (kform_abs_le hω hB hS ht)
  rw [ns_lift F (subset_refl _)] at h1 h2
  rw [ns_lift F Finset.sdiff_subset] at h2
  rw [interior_split hω hcov]
  have : (2 + 1 / t) * nsum F (sbox (k + N)) ω = 2 * nsum F (sbox (k + N)) ω + nsum F (sbox (k + N)) ω / t := by ring
  linarith [h2.1]

lemma pt_diag (F : Input M → Option (Fin 3) → ℝ) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    |interior sol E J F F k ω - ∑ x ∈ sbox (k + N), dfun F (inputShift x ω)| ≤
      (ε + 1 / t) * nsum F (sbox (k + N)) ω + t * nsum F (sbox (k + N) \ sbox k) ω := by
  have hS := supp_lift (ω := ω) F (subset_refl (sbox (k + N)))
  have hB := supp_lift (ω := ω) F (Finset.sdiff_subset (s := sbox (k + N)) (t := sbox k))
  have h1 := abs_le.1 (hω.diag _ _ hS)
  rw [hω.expand _ _ hS, diag_lift] at h1
  have h2 := abs_le.1 (kform_abs_le hω hB hS ht)
  rw [ns_lift F (subset_refl _)] at h1 h2
  rw [ns_lift F Finset.sdiff_subset] at h2
  rw [interior_split hω hcov, abs_le]
  have : (ε + 1 / t) * nsum F (sbox (k + N)) ω = ε * nsum F (sbox (k + N)) ω + nsum F (sbox (k + N)) ω / t := by ring
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

lemma pt_symm (F G : Input M → Option (Fin 3) → ℝ) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    interior sol E J F G k ω - interior sol E J G F k ω ≤
      1 / t * (nsum F (sbox (k + N)) ω + nsum G (sbox (k + N)) ω) +
        t * (nsum F (sbox (k + N) \ sbox k) ω + nsum G (sbox (k + N) \ sbox k) ω) := by
  have hSF := supp_lift (ω := ω) F (subset_refl (sbox (k + N)))
  have hBF := supp_lift (ω := ω) F (Finset.sdiff_subset (s := sbox (k + N)) (t := sbox k))
  have hSG := supp_lift (ω := ω) G (subset_refl (sbox (k + N)))
  have hBG := supp_lift (ω := ω) G (Finset.sdiff_subset (s := sbox (k + N)) (t := sbox k))
  have h1 := abs_le.1 (kform_abs_le hω hBF hSG ht)
  have h2 := abs_le.1 (kform_abs_le hω hBG hSF ht)
  rw [ns_lift F Finset.sdiff_subset, ns_lift G (subset_refl _)] at h1
  rw [ns_lift G Finset.sdiff_subset, ns_lift F (subset_refl _)] at h2
  rw [interior_split hω hcov, interior_split hω hcov, kform_comm hω.symm (lift G (sbox (k + N)) ω)]
  have : 1 / t * (nsum F (sbox (k + N)) ω + nsum G (sbox (k + N)) ω) =
      nsum F (sbox (k + N)) ω / t + nsum G (sbox (k + N)) ω / t := by ring
  linarith [h1.1, h2.2]


end Lattice

/-! ### The form of `B_J` is the kernel form on finitely supported fields -/

open QD.Lib.ReconLinear QD.Lib.MeansSeen

variable {M : ℕ}

/-! ### Homogeneity of the reconstructed data -/

lemma regionPotential_smul (Q : Finset Site) (t : ℝ) (r : BondIndex Q → ℝ) :
    regionPotential Q (t • r) = t • regionPotential Q r := by
  simp only [regionPotential, WithLp.toLp_smul, map_smul, Submodule.coe_smul, WithLp.ofLp_smul]

lemma reconU_smul (J : ℝ) (Q : Finset Site) (t : ℝ) (p : EdgeScalarField Site) (x : Site) :
    reconU J Q (t • p) x = t * reconU J Q p x := by
  have h : edgeValues Q (t • p) = t • edgeValues Q p := rfl
  unfold reconU
  split_ifs with hx
  · rw [h, regionPotential_smul, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  · rw [mul_zero]

lemma adjacentB_smul (Q Q' : Finset Site) (t : ℝ) (p : EdgeScalarField Site) :
    adjacentB Q Q' (t • p) = t * adjacentB Q Q' p := by
  have h : edgeValues (Q ∪ Q') (t • p) = t • edgeValues (Q ∪ Q') p := rfl
  simp only [adjacentB, boxMean, h, regionPotential_smul, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_div_assoc]
  ring

lemma pathB_smul (boxes : Site → Finset Site) (t : ℝ) (p : EdgeScalarField Site) (l : List Site) :
    pathB boxes (t • p) l = t * pathB boxes p l := by
  simp only [pathB, adjacentB_smul, List.sum_map_mul_left]

lemma reconB_smul (boxes : Site → Finset Site) (t : ℝ) (p : EdgeScalarField Site) (m m' : Site) :
    reconB boxes (t • p) m m' = t * reconB boxes p m m' := by
  unfold reconB
  split_ifs <;> simp only [pathB_smul, mul_zero]

/-! ### Each term of (16.13) is a bilinear form at the diagonal -/

/-- `p ↦ u_Q°(x)`. -/
noncomputable def uLin (J : ℝ) (Q : Finset Site) (x : Site) : EdgeScalarField Site →ₗ[ℝ] ℝ where
  toFun p := reconU J Q p x
  map_add' p q := reconU_add J Q p q x
  map_smul' t p := reconU_smul J Q t p x

/-- `p ↦ b_{QQ'}`. -/
noncomputable def bLin (boxes : Site → Finset Site) (m m' : Site) : EdgeScalarField Site →ₗ[ℝ] ℝ where
  toFun p := reconB boxes p m m'
  map_add' p q := reconB_add boxes p q m m'
  map_smul' t p := reconB_smul boxes t p m m'

/-- The bilinear form `(p, q) ↦ f(p) g(q)`. -/
noncomputable def prodForm (f g : EdgeScalarField Site →ₗ[ℝ] ℝ) : LinearMap.BilinForm ℝ (EdgeScalarField Site) :=
  (LinearMap.mul ℝ ℝ).compl₁₂ f g

lemma prodForm_apply (f g : EdgeScalarField Site →ₗ[ℝ] ℝ) (p q : EdgeScalarField Site) : prodForm f g p q = f p * g q :=
  rfl

/-- The bilinear form whose diagonal is the term of the pair `(m, m')`. -/
noncomputable def termForm (J : ℝ) (boxes : Site → Finset Site) (R : Site → Site → ℝ) (m m' : Site) :
    LinearMap.BilinForm ℝ (EdgeScalarField Site) :=
  (∑ x ∈ boxes m, ∑ y ∈ boxes m', R x y • prodForm (uLin J (boxes m) x) (uLin J (boxes m') y)) +
    (∑ x ∈ boxes m, ∑ y ∈ boxes m', (2 * R x y) • prodForm (bLin boxes m m') (uLin J (boxes m) x)) -
    ((1 / 2) * ∑ x ∈ boxes m, ∑ y ∈ boxes m', R x y) • prodForm (bLin boxes m m') (bLin boxes m m')

lemma term_eq (J : ℝ) (boxes : Site → Finset Site) (R : Site → Site → ℝ) (m m' : Site) (p : EdgeScalarField Site) :
    meansTerm J boxes R p m m' = termForm J boxes R m m' p p := by
  simp only [termForm, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    prodForm_apply, smul_eq_mul, meansTerm]
  have e1 : ∑ x ∈ boxes m, ∑ y ∈ boxes m', reconU J (boxes m) p x * R x y * reconU J (boxes m') p y =
      ∑ x ∈ boxes m, ∑ y ∈ boxes m', R x y * (uLin J (boxes m) x p * uLin J (boxes m') y p) :=
    Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
      change _ = R x y * (reconU J (boxes m) p x * reconU J (boxes m') p y)
      ring
  have e2 : 2 * reconB boxes p m m' * ∑ x ∈ boxes m, ∑ y ∈ boxes m', reconU J (boxes m) p x * R x y =
      ∑ x ∈ boxes m, ∑ y ∈ boxes m', 2 * R x y * (bLin boxes m m' p * uLin J (boxes m) x p) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    change _ = 2 * R x y * (reconB boxes p m m' * reconU J (boxes m) p x)
    ring
  have e3 : 1 / 2 * reconB boxes p m m' ^ 2 * ∑ x ∈ boxes m, ∑ y ∈ boxes m', R x y =
      1 / 2 * (∑ x ∈ boxes m, ∑ y ∈ boxes m', R x y) * (bLin boxes m m' p * bLin boxes m m' p) := by
    change _ = 1 / 2 * (∑ x ∈ boxes m, ∑ y ∈ boxes m', R x y) * (reconB boxes p m m' * reconB boxes p m m')
    ring
  rw [e1, e2, e3]

/-! ### The expansion of a quadratic form which is a bilinear form at the diagonal -/

lemma unitField_supp {S : Finset Site} {i : Site × Option (Fin 3)} (hi : i ∈ idx S) : Supp S (unitField i.1 i.2) :=
  fun x hx a => by
    have : x ≠ i.1 := fun h => hx (h ▸ (Finset.mem_product.1 hi).1)
    simp [unitField, this]

lemma decomp {S : Finset Site} {p : EdgeScalarField Site} (hp : Supp S p) :
    p = ∑ i ∈ idx S, p i.1 i.2 • unitField i.1 i.2 := by
  funext y b
  rw [Finset.sum_apply, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, unitField, mul_ite, mul_one, mul_zero]
  have e : ∀ i : Site × Option (Fin 3), (y = i.1 ∧ b = i.2) ↔ i = (y, b) := fun i => by
    constructor
    · rintro ⟨rfl, rfl⟩
      rfl
    · rintro rfl
      exact ⟨rfl, rfl⟩
  simp only [e]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · have hy : y ∉ S := fun hy => h (Finset.mem_product.2 ⟨hy, Finset.mem_univ _⟩)
    exact hp y hy b

/-- A quadratic form which is a bilinear form at the diagonal on the fields vanishing off `S` is, on these fields, the sum of
the polarized entries at the unit fields against the field. -/
theorem quad_expand {Q : EdgeScalarField Site → ℝ} {S : Finset Site} (B : LinearMap.BilinForm ℝ (EdgeScalarField Site))
    (hQ : ∀ p, Supp S p → Q p = B p p) {p : EdgeScalarField Site} (hp : Supp S p) :
    Q p = ∑ i ∈ idx S, ∑ j ∈ idx S, p i.1 i.2 * polarize Q (unitField i.1 i.2) (unitField j.1 j.2) * p j.1 j.2 := by
  have hpol : ∀ i ∈ idx S, ∀ j ∈ idx S, polarize Q (unitField i.1 i.2) (unitField j.1 j.2) =
      (B (unitField i.1 i.2) (unitField j.1 j.2) + B (unitField j.1 j.2) (unitField i.1 i.2)) / 2 := by
    intro i hi j hj
    unfold polarize
    rw [hQ _ ((unitField_supp hi).add (unitField_supp hj)), hQ _ ((unitField_supp hi).sub (unitField_supp hj))]
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
    ring
  have hB : B p p = ∑ i ∈ idx S, ∑ j ∈ idx S, p i.1 i.2 * B (unitField i.1 i.2) (unitField j.1 j.2) * p j.1 j.2 := by
    set v := ∑ i ∈ idx S, p i.1 i.2 • unitField i.1 i.2 with hv
    have e : p = v := decomp hp
    calc B p p = B v v := by rw [← e]
      _ = _ := by
        simp only [hv, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hQ p hp, hB]
  have hsw : ∑ i ∈ idx S, ∑ j ∈ idx S, p i.1 i.2 * B (unitField i.1 i.2) (unitField j.1 j.2) * p j.1 j.2 =
      ∑ i ∈ idx S, ∑ j ∈ idx S, p i.1 i.2 * B (unitField j.1 j.2) (unitField i.1 i.2) * p j.1 j.2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hhalf : ∑ i ∈ idx S, ∑ j ∈ idx S, p i.1 i.2 * polarize Q (unitField i.1 i.2) (unitField j.1 j.2) * p j.1 j.2 =
      (∑ i ∈ idx S, ∑ j ∈ idx S, p i.1 i.2 * B (unitField i.1 i.2) (unitField j.1 j.2) * p j.1 j.2 +
        ∑ i ∈ idx S, ∑ j ∈ idx S, p i.1 i.2 * B (unitField j.1 j.2) (unitField i.1 i.2) * p j.1 j.2) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hpol i hi j hj]
    ring
  rw [hhalf, ← hsw]
  ring

/-! ### The quadratic form of `B_J` -/

/-- The evaluation `p ↦ p(x)_a`. -/
def evalLin (x : Site) (a : Option (Fin 3)) : EdgeScalarField Site →ₗ[ℝ] ℝ :=
  (LinearMap.proj (R := ℝ) (φ := fun _ : Option (Fin 3) => ℝ) a).comp
    (LinearMap.proj (R := ℝ) (φ := fun _ : Site => Option (Fin 3) → ℝ) x)

lemma evalLin_apply (x : Site) (a : Option (Fin 3)) (p : EdgeScalarField Site) : evalLin x a p = p x a :=
  rfl

/-- The bilinear form of `diag(c, 1)` on the sites of `S`. -/
noncomputable def diagBilin (c : Cond) (S : Finset Site) : LinearMap.BilinForm ℝ (EdgeScalarField Site) :=
  ∑ x ∈ S, ((∑ i : Fin 3, c x i • prodForm (evalLin x (some i)) (evalLin x (some i))) +
    prodForm (evalLin x none) (evalLin x none))

/-- The form of `B_J` on the fields vanishing off `S`, as a bilinear form at the diagonal. -/
theorem exists_bilin (sol : UpperSolMap M) (E J : ℝ) (ω : Input M) (S : Finset Site) :
    ∃ B : LinearMap.BilinForm ℝ (EdgeScalarField Site), ∀ p, Supp S p → statQuadB sol E J ω p = B p p := by
  have hW : ∀ t : Site, ∃ W : Finset (Site × Site), ∀ q : EdgeScalarField Site, Supp S q → ∀ mm' ∉ W,
      meansTerm J (latticeBox t ⌈J⌉₊) (statBlock sol E J ω t mm'.1 mm'.2) q mm'.1 mm'.2 = 0 := by
    intro t
    obtain ⟨F, K, hFK⟩ := exists_seen (M := M) J t ⌈J⌉₊ S
    refine ⟨(F ×ˢ K).image fun a => (a.1, a.1 + a.2), fun q hq mm' hmm' => hFK sol E ω q hq _ _ ?_⟩
    by_contra hc
    push Not at hc
    refine hmm' (Finset.mem_image.2 ⟨(mm'.1, mm'.2 - mm'.1), Finset.mem_product.2 hc, ?_⟩)
    simp
  choose W hW using hW
  refine ⟨diagBilin ω.1 S + (J ^ (-2 : ℝ) * ((⌈J⌉₊ : ℝ) ^ 3)⁻¹) • ∑ t ∈ partitionTranslates ⌈J⌉₊,
    ∑ mm' ∈ W t, termForm J (latticeBox t ⌈J⌉₊) (statBlock sol E J ω t mm'.1 mm'.2) mm'.1 mm'.2, fun p hp => ?_⟩
  unfold statQuadB
  rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul]
  congr 1
  · rw [finsum_eq_sum_of_support_subset _ (s := S) fun x hx => by
      by_contra hxS
      exact hx (by simp [hp x hxS])]
    simp only [diagBilin, LinearMap.sum_apply, LinearMap.add_apply, LinearMap.smul_apply, prodForm_apply, evalLin_apply,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun x _ => by
      congr 1
      · exact Finset.sum_congr rfl fun i _ => by ring
      · ring
  · congr 1
    rw [LinearMap.sum_apply, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [finsum_eq_sum_of_support_subset _ (s := W t) fun mm' hmm' => by
      by_contra hc
      exact hmm' (hW t p hp mm' hc), LinearMap.sum_apply, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun mm' _ => term_eq _ _ _ _ _ _

/-- The form of `B_J` on a field vanishing off a finite set is its kernel form. -/
theorem quad_eq_kform (sol : UpperSolMap M) (E J : ℝ) (ω : Input M) {S : Finset Site} {p : EdgeScalarField Site}
    (hp : Supp S p) : statQuadB sol E J ω p = kform sol E J ω S p p := by
  obtain ⟨B, hB⟩ := exists_bilin sol E J ω S
  exact quad_expand B hB hp

/-- The bilinear form of `B_J` at the diagonal is its quadratic form, on fields vanishing off a finite set. -/
theorem form_self (sol : UpperSolMap M) (E J : ℝ) (ω : Input M) {S : Finset Site} {p : EdgeScalarField Site}
    (hp : Supp S p) : statFormB sol E J ω p p = statQuadB sol E J ω p := by
  obtain ⟨B, hB⟩ := exists_bilin sol E J ω S
  unfold statFormB polarize
  rw [hB _ (hp.add hp), hB _ (hp.sub hp), hB _ hp, sub_self, map_zero]
  simp only [map_add, LinearMap.add_apply]
  ring

end QD.Lib.StatLattice
