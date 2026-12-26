module

public import QD.Lib.MeansSeen
public import QD.Defs.M11.Forms
public import QD.Lib.StatField

/-!
# Library: inputs which agree near a site, and the auxiliary cubes near it (§16.2, §16.3)

Two inputs which agree on the bonds and directions of a cube give the same walk and the same cube matrix there; when the
choice of upper solutions is local in the conductances (`SolLocal`), they give the same remainder `𝓡` on the cube, the same
blocks of the stationary operator and the same masses. The translations of inputs which agree near the origin agree near the
origin, with the radius decreased by the length of the translation. The geometric facts on the boxes and the auxiliary cubes
(`near_centre`, `length_facts`, `norm_sub_le_of_mem_auxCube`) are moved unchanged from the proof of `EllipticClaim`, for
Lemma 16.9 and Lemma 16.10.
-/

@[expose] public section

namespace QD.Lib.M11CorrectorFields

open QD.Lib.MeansSeen

variable {M : ℕ}

/-! ### Boxes and auxiliary cubes (moved from the proof of `EllipticClaim`) -/

/-- A site of a box between two boxes at most `J^{0.1}` apart is close to the midpoint of their centres. -/
lemma near_centre {J : ℝ} {t m m' c x : Site} {L : ℕ} (hx : x ∈ latticeBox t L c) (hc : Btw m m' c)
    (hd : (supDist m' m : ℝ) ≤ J ^ (0.1 : ℝ)) (i : Fin 3) :
    |(x i : ℝ) - ((t i : ℝ) + L * (((m i : ℝ) + m' i) / 2) + ((L : ℝ) - 1) / 2)| ≤ L * (J ^ (0.1 : ℝ) + 1) := by
  obtain ⟨h1, h2⟩ := coord_of_mem_latticeBox hx i
  have h1' : (t i : ℝ) + L * c i ≤ x i := by exact_mod_cast h1
  have h2' : (x i : ℝ) ≤ t i + L * c i + L - 1 := by exact_mod_cast h2
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hdi : |(m' i : ℝ) - m i| ≤ J ^ (0.1 : ℝ) := by
    refine le_trans ?_ hd
    have h : (m' i - m i).natAbs ≤ supDist m' m := Finset.le_sup (f := fun i => (m' i - m i).natAbs) (Finset.mem_univ i)
    have h' : (((m' i - m i).natAbs : ℕ) : ℝ) ≤ (supDist m' m : ℝ) := Nat.cast_le.2 h
    rwa [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub] at h'
  have hci : |(c i : ℝ) - ((m i : ℝ) + m' i) / 2| ≤ J ^ (0.1 : ℝ) / 2 := by
    obtain ⟨b1, b2⟩ := hc i
    have b1' : min (m i : ℝ) (m' i) ≤ c i := by exact_mod_cast b1
    have b2' : (c i : ℝ) ≤ max (m i : ℝ) (m' i) := by exact_mod_cast b2
    obtain ⟨d1, d2⟩ := abs_le.1 hdi
    rw [abs_le]
    rcases le_total (m i : ℝ) (m' i) with h | h
    · rw [min_eq_left h] at b1'
      rw [max_eq_right h] at b2'
      constructor <;> linarith only [b1', b2', d1, d2]
    · rw [min_eq_right h] at b1'
      rw [max_eq_left h] at b2'
      constructor <;> linarith only [b1', b2', d1, d2]
  obtain ⟨e1, e2⟩ := abs_le.1 hci
  have f1 := mul_le_mul_of_nonneg_left e1 hL0
  have f2 := mul_le_mul_of_nonneg_left e2 hL0
  have hp : (0 : ℝ) ≤ L * J ^ (0.1 : ℝ) := mul_nonneg hL0 (le_trans (abs_nonneg _) hdi)
  rw [abs_le]
  constructor <;> linarith only [h1', h2', f1, f2, hp, hL0]

/-- The elementary inequalities between the powers of `J` used for the range and the input radius. -/
lemma length_facts {J : ℝ} (hJ : 18 ≤ J) :
    (⌈J⌉₊ : ℝ) * (J ^ (0.1 : ℝ) + 1) ≤ 4 * J ^ 2 ∧ 8 * J ^ 2 ≤ J ^ (101 : ℝ) ∧
      3 * ((⌈J ^ (100 : ℝ)⌉₊ : ℝ) + 4 * J ^ 2) ≤ J ^ (101 : ℝ) := by
  have hJ1 : (1 : ℝ) ≤ J := le_trans (by norm_num) hJ
  have hJ0 : (0 : ℝ) ≤ J := zero_le_one.trans hJ1
  have h100 : J ^ (100 : ℝ) = J ^ 100 := by
    rw [← Real.rpow_natCast]
    norm_num
  have h101 : J ^ (101 : ℝ) = J ^ 100 * J := by
    rw [← pow_succ, ← Real.rpow_natCast]
    norm_num
  have h2 : J ^ 2 ≤ J ^ 100 := pow_le_pow_right₀ hJ1 (by norm_num)
  have h1 : (1 : ℝ) ≤ J ^ 100 := one_le_pow₀ hJ1
  have hp : J ^ 100 * 18 ≤ J ^ 100 * J := mul_le_mul_of_nonneg_left hJ (zero_le_one.trans h1)
  have hN : (⌈J ^ (100 : ℝ)⌉₊ : ℝ) ≤ J ^ 100 + 1 := by
    rw [h100]
    exact (Nat.ceil_lt_add_one (zero_le_one.trans h1)).le
  refine ⟨?_, ?_, ?_⟩
  · have hL : (⌈J⌉₊ : ℝ) ≤ 2 * J := by
      have := Nat.ceil_lt_add_one hJ0
      linarith only [this, hJ1]
    have hr : J ^ (0.1 : ℝ) ≤ J := by
      have := Real.rpow_le_rpow_of_exponent_le hJ1 (show (0.1 : ℝ) ≤ 1 by norm_num)
      rwa [Real.rpow_one] at this
    refine (mul_le_mul hL (show J ^ (0.1 : ℝ) + 1 ≤ 2 * J by linarith only [hr, hJ1])
      (add_nonneg (Real.rpow_nonneg hJ0 _) zero_le_one) (mul_nonneg zero_le_two hJ0)).trans_eq ?_
    ring
  · rw [h101]
    linarith only [h2, h1, hp]
  · rw [h101]
    linarith only [h2, h1, hp, hN]

/-- The sites of an auxiliary cube whose centre is near `x` are near `x`. -/
lemma norm_sub_le_of_mem_auxCube {J P : ℝ} (hJ : 0 < J) {p : Fin 3 → ℝ} {x u : Site} (hp : ∀ i, |p i - x i| ≤ P)
    (hu : u ∈ auxCube J p) : Site.norm (u - x) ≤ 3 * ((⌈J ^ (100 : ℝ)⌉₊ : ℝ) + P) := by
  set N := ⌈J ^ (100 : ℝ)⌉₊ with hN
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 (Nat.ceil_pos.2 (Real.rpow_pos_of_pos hJ _))
  have hcoord : ∀ i, |((u - x) i : ℝ)| ≤ N + P := by
    intro i
    unfold auxCube cubeCenteredAt cube box at hu
    rw [← hN, Finset.mem_Icc] at hu
    have h1 : ⌊p i - ((N : ℝ) - 1) / 2⌋ - 1 + 1 ≤ u i := hu.1 i
    have h1' : ⌊p i - ((N : ℝ) - 1) / 2⌋ ≤ u i := by omega
    have h2' : u i ≤ ⌊p i - ((N : ℝ) - 1) / 2⌋ - 1 + N := hu.2 i
    have h3 : (⌊p i - ((N : ℝ) - 1) / 2⌋ : ℝ) ≤ u i := by exact_mod_cast h1'
    have h4 : (u i : ℝ) ≤ ⌊p i - ((N : ℝ) - 1) / 2⌋ - 1 + N := by exact_mod_cast h2'
    have h5 := Int.floor_le (p i - ((N : ℝ) - 1) / 2)
    have h6 := Int.lt_floor_add_one (p i - ((N : ℝ) - 1) / 2)
    obtain ⟨d1, d2⟩ := abs_le.1 (hp i)
    rw [Pi.sub_apply, Int.cast_sub, abs_le]
    constructor <;> linarith only [h3, h4, h5, h6, d1, d2, hN1]
  have h : Site.norm (u - x) ≤ ∑ i, |((u - x) i : ℝ)| := by
    unfold Site.norm Site.toE
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
    simp only [Real.norm_eq_abs]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _
  refine h.trans ((Finset.sum_le_sum fun i _ => hcoord i).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]

/-! ### The Euclidean norm of sites -/

lemma toE_add (x y : Site) : Site.toE (x + y) = Site.toE x + Site.toE y := by
  unfold Site.toE
  rw [← WithLp.toLp_add]
  congr 1
  funext i
  simp

lemma toE_neg (x : Site) : Site.toE (-x) = -Site.toE x := by
  unfold Site.toE
  rw [← WithLp.toLp_neg]
  congr 1
  funext i
  simp

lemma siteNorm_add_le (x y : Site) : Site.norm (x + y) ≤ Site.norm x + Site.norm y := by
  unfold Site.norm
  rw [toE_add]
  exact norm_add_le _ _

lemma siteNorm_neg (x : Site) : Site.norm (-x) = Site.norm x := by
  unfold Site.norm
  rw [toE_neg, norm_neg]

lemma siteNorm_zero : Site.norm 0 = 0 := by
  have e : Site.toE (0 : Site) = 0 := by
    unfold Site.toE
    rw [← WithLp.toLp_zero]
    congr 1
    funext i
    simp
  unfold Site.norm
  rw [e, norm_zero]

lemma siteNorm_coordVec (j : Fin 3) : Site.norm (coordVec j) = 1 := by
  unfold Site.norm Site.toE
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  simp only [coordVec, Real.norm_eq_abs, sq_abs]
  rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
  simp

/-- A site of the box `[-N, N]³` has Euclidean norm at most `2N`. -/
lemma siteNorm_le_of_mem_sbox {N : ℕ} {y : Site} (hy : y ∈ QD.Lib.StatField.sbox N) : Site.norm y ≤ 2 * N := by
  rw [QD.Lib.StatField.mem_sbox] at hy
  have hc : ∀ i, |(y i : ℝ)| ≤ N := fun i => by
    have h := hy i
    rw [abs_le]
    constructor <;> exact_mod_cast (by omega : _)
  unfold Site.norm Site.toE
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h : ∀ i, ‖(y i : ℝ)‖ ^ 2 ≤ (N : ℝ) ^ 2 := fun i => by
    rw [Real.norm_eq_abs, sq_abs]
    have := hc i
    nlinarith [abs_nonneg (y i : ℝ), sq_abs (y i : ℝ)]
  refine (Finset.sum_le_sum fun i _ => h i).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  nlinarith [sq_nonneg (N : ℝ)]

/-! ### Agreement of the inputs -/

/-- `sol` is local in the conductances: it depends on them only through the walk of the cube. -/
def SolLocal (sol : UpperSolMap M) : Prop :=
  ∀ (c c' : Cond) (Λ : Finset Site) (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ),
    walkMatrix c Λ = walkMatrix c' Λ → sol c Λ H' = sol c' Λ H'

/-- The inputs agree on the cube `A`: the conductances between its sites and the values of its directions. -/
def AgreeOn (A : Finset Site) (ω ω' : Input M) : Prop :=
  (∀ x ∈ A, ∀ y ∈ A, ω.1.bond x y = ω'.1.bond x y) ∧ ∀ ι : CubeDirection A M, ω.2 ι.toLattice = ω'.2 ι.toLattice

variable {A : Finset Site} {ω ω' : Input M}

lemma AgreeOn.walk (h : AgreeOn A ω ω') : walkMatrix ω.1 A = walkMatrix ω'.1 A := by
  ext x y
  unfold walkMatrix
  refine if_congr Iff.rfl (congrArg _ (Finset.sum_congr rfl fun y' hy' => ?_)) (h.1 _ x.2 _ y.2)
  exact h.1 _ x.2 _ (Finset.mem_of_mem_erase hy')

lemma AgreeOn.cubeInput (h : AgreeOn A ω ω') (s : ℝ) : cubeInputOf ω.1 ω.2 A s = cubeInputOf ω'.1 ω'.2 A s := by
  unfold cubeInputOf
  rw [h.walk]
  exact congrArg _ (Finset.sum_congr rfl fun ι _ => by rw [h.2 ι])

variable {sol : UpperSolMap M} {E J : ℝ}

lemma AgreeOn.solEq (hsol : SolLocal sol) (h : AgreeOn A ω ω') (s : ℝ) :
    sol ω.1 A (cubeInputOf ω.1 ω.2 A s) = sol ω'.1 A (cubeInputOf ω'.1 ω'.2 A s) := by
  rw [h.cubeInput s]
  exact hsol _ _ _ _ h.walk

lemma AgreeOn.auxRemainder (hsol : SolLocal sol) (h : AgreeOn A ω ω') :
    auxRemainder sol E J ω A = auxRemainder sol E J ω' A := by
  unfold QD.auxRemainder
  simp only []
  rw [AgreeOn.solEq hsol h, h.walk, h.cubeInput]

lemma AgreeOn.auxMass (hsol : SolLocal sol) {x : Site} (h : AgreeOn (auxCube J fun i => (x i : ℝ)) ω ω') :
    auxMass sol E J ω x = auxMass sol E J ω' x := by
  unfold QD.auxMass
  simp only []
  rw [AgreeOn.solEq hsol h]

/-- The auxiliary cube of the pair of boxes `(m, m')` of the partition translated by `t`. -/
noncomputable def pairCube (J : ℝ) (t m m' : Site) : Finset Site :=
  auxCube J fun i => (t i : ℝ) + ⌈J⌉₊ * (((m i : ℝ) + m' i) / 2) + ((⌈J⌉₊ : ℝ) - 1) / 2

lemma pairCube_comm (J : ℝ) (t m m' : Site) : pairCube J t m m' = pairCube J t m' m := by
  unfold pairCube
  congr 1
  funext i
  rw [add_comm (m i : ℝ)]

lemma statBlockRaw_eq (hsol : SolLocal sol) {t m m' : Site} (h : AgreeOn (pairCube J t m m') ω ω') :
    statBlockRaw sol E J ω t m m' = statBlockRaw sol E J ω' t m m' := by
  rw [pairCube] at h
  unfold statBlockRaw
  simp only []
  rw [AgreeOn.auxRemainder hsol h]

lemma statBlock_eq (hsol : SolLocal sol) {t m m' : Site} (h : AgreeOn (pairCube J t m m') ω ω') :
    statBlock sol E J ω t m m' = statBlock sol E J ω' t m m' := by
  have h' : AgreeOn (pairCube J t m' m) ω ω' := pairCube_comm J t m m' ▸ h
  unfold statBlock
  rw [statBlockRaw_eq hsol h, statBlockRaw_eq hsol h']

/-! ### Inputs which agree near a site -/

lemma InputsAgreeNear.mono {r R : ℝ} {x : Site} (h : InputsAgreeNear R x ω ω') (hr : r ≤ R) :
    InputsAgreeNear r x ω ω' := by
  refine ⟨fun y j hy => h.1 y j (hy.imp (fun h' => h'.trans hr) fun h' => h'.trans hr), fun ι hι => h.2 ι ?_⟩
  rcases ι with ⟨y, a⟩ | ⟨p, b⟩ | ⟨⟨y, j⟩, b⟩
  · exact (show Site.norm (y - x) ≤ r from hι).trans hr
  · exact (show Site.norm (p.1.1 - x) ≤ r from hι).trans hr
  · exact (show Site.norm (y - x) ≤ r ∨ Site.norm (y + coordVec j - x) ≤ r from hι).imp
      (fun h' => h'.trans hr) fun h' => h'.trans hr

/-- Inputs which agree near the origin with the radius `r + |z|` have translates by `z` which agree near the origin with the
radius `r`. -/
lemma InputsAgreeNear.shift {r : ℝ} (z : Site) (h : InputsAgreeNear (r + Site.norm z) 0 ω ω') :
    InputsAgreeNear r 0 (inputShift z ω) (inputShift z ω') := by
  have key : ∀ y : Site, Site.norm (y - 0) ≤ r → Site.norm (y + z - 0) ≤ r + Site.norm z := fun y hy => by
    rw [sub_zero] at hy ⊢
    exact (siteNorm_add_le y z).trans (by linarith)
  refine ⟨fun y j hy => ?_, fun ι hι => ?_⟩
  · change ω.1 (y + z) j = ω'.1 (y + z) j
    refine h.1 (y + z) j (hy.imp (key y) fun h' => ?_)
    have e : y + z + coordVec j = y + coordVec j + z := by abel
    rw [e]
    exact key _ h'
  · change ω.2 (LatticeDirection.shift z ι) = ω'.2 (LatticeDirection.shift z ι)
    refine h.2 _ ?_
    rcases ι with ⟨y, a⟩ | ⟨p, b⟩ | ⟨⟨y, j⟩, b⟩
    · exact key y hι
    · exact key p.1.1 hι
    · refine (show Site.norm (y - 0) ≤ r ∨ Site.norm (y + coordVec j - 0) ≤ r from hι).imp (key y) fun h' => ?_
      have e : y + z + coordVec j = y + coordVec j + z := by abel
      rw [e]
      exact key _ h'

/-- Inputs which agree near `x` agree on every cube of sites near `x`. -/
lemma InputsAgreeNear.agreeOn {R : ℝ} {x : Site} (h : InputsAgreeNear R x ω ω')
    (hA : ∀ u ∈ A, Site.norm (u - x) ≤ R) : AgreeOn A ω ω' := by
  refine ⟨fun u hu v hv => ?_, fun ι => ?_⟩
  · unfold Cond.bond
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h.1 u j (Or.inl (hA u hu)), h.1 v j (Or.inl (hA v hv))]
  · refine h.2 _ ?_
    rcases ι with ⟨y, a⟩ | ⟨p, r⟩ | ⟨b, a, a', r⟩
    exacts [hA _ y.2, hA _ p.1.1.2, Or.inl (hA _ b.1.1.2)]

/-- Inputs which agree near `x` with the radius `J^{101}` agree on the auxiliary cubes whose centres are within `4J²` of `x`. -/
lemma InputsAgreeNear.agreeOn_auxCube (hJ : 18 ≤ J) {x : Site} (h : InputsAgreeNear (J ^ (101 : ℝ)) x ω ω')
    {p : Fin 3 → ℝ} (hp : ∀ i, |p i - x i| ≤ 4 * J ^ 2) : AgreeOn (auxCube J p) ω ω' :=
  InputsAgreeNear.agreeOn h fun _ hu => (norm_sub_le_of_mem_auxCube (lt_of_lt_of_le (by norm_num) hJ) hp hu).trans
    (length_facts hJ).2.2

end QD.Lib.M11CorrectorFields
