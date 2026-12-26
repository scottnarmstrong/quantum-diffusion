module

public import QD.Defs.M11.Forms
public import QD.Proofs.EllipticClaim.Terms
public import QD.Proofs.EllipticClaim.Transport

/-!
# `EllipticClaim`: the boxes of the partitions of `ℤ³`, the range and the input radius (§16.3)

"A path used in the reconstruction lies within distance `CJ^{1.1}` of both its end boxes. Thus a row at `x` has range and input
radius at most `J^{101}`."
-/

public section

namespace QD.EllipticClaim

variable {M : ℕ}

/-- The index of the box of side `L` of the partition translated by `t` which contains `x`. -/
@[expose] def boxIndex (t : Site) (L : ℕ) (x : Site) : Site :=
  fun i => (x i - t i) / L

lemma coord_of_mem_latticeBox {t m x : Site} {L : ℕ} (hx : x ∈ latticeBox t L m) (i : Fin 3) :
    t i + L * m i ≤ x i ∧ x i ≤ t i + L * m i + L - 1 := by
  unfold latticeBox box at hx
  rw [Finset.mem_Icc] at hx
  exact ⟨hx.1 i, hx.2 i⟩

lemma boxIndex_of_mem {t m x : Site} {L : ℕ} (hx : x ∈ latticeBox t L m) : boxIndex t L x = m := by
  funext i
  obtain ⟨h1, h2⟩ := coord_of_mem_latticeBox hx i
  have hL : (L : ℤ) ≠ 0 := by omega
  have e : x i - t i = (x i - t i - L * m i) + L * m i := by ring
  unfold boxIndex
  rw [e, Int.add_mul_ediv_left _ _ hL, Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]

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

/-- Inputs which agree near `x` agree on every cube of sites near `x`. -/
lemma carries_of_near {R : ℝ} {x : Site} {ω ω' : Input M} (h : InputsAgreeNear R x ω ω') {A : Finset Site}
    (hA : ∀ u ∈ A, Site.norm (u - x) ≤ R) : Carries 0 A ω ω' := by
  refine ⟨fun u hu v hv => ?_, fun ι => ?_⟩
  · rw [add_zero, add_zero]
    unfold Cond.bond
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h.1 u j (Or.inl (hA u hu)), h.1 v j (Or.inl (hA v hv))]
  · have e : LatticeDirection.shift 0 ι.toLattice = ι.toLattice := by
      rcases ι with ⟨y, a⟩ | ⟨p, r⟩ | ⟨b, a, a', r⟩ <;>
        simp only [CubeDirection.toLattice, LatticeDirection.shift, add_zero]
    rw [e]
    refine (h.2 _ ?_).symm
    rcases ι with ⟨y, a⟩ | ⟨p, r⟩ | ⟨b, a, a', r⟩
    exacts [hA _ y.2, hA _ p.1.1.2, Or.inl (hA _ b.1.1.2)]

end QD.EllipticClaim
