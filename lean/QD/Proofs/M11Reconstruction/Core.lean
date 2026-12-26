module

public import QD.Proofs.M11Reconstruction.Path
public import QD.Defs.M11.Forms
import Mathlib.Algebra.Order.Chebyshev

/-!
# Lemma 16.6: the square sums over a system of boxes and Cauchy–Schwarz (proof of Lemma 16.6)
-/

public section

open scoped Matrix

namespace QD.M11Reconstruction

open Lib.ReconLinear

/-- The properties of the two partitions (into cubes of side `L` of `ℤ³`, and merged on a cube) which the proof uses; the box of
index `m` is empty if the index does not occur. -/
structure BoxSystem (boxes : Site → Finset Site) (L : ℕ) : Prop where
  isBox : ∀ m, (boxes m).Nonempty →
    ∃ lo hi : Site, lo ≤ hi ∧ boxes m = box lo hi ∧ ∀ i, boxSide lo hi i ≤ 3 * L
  disj : ∀ m m' x, x ∈ boxes m → x ∈ boxes m' → m = m'
  conv : ∀ m k c, (boxes m).Nonempty → (boxes (m + k)).Nonempty → Between k c → (boxes (m + c)).Nonempty
  adj : ∀ a i, (boxes a).Nonempty → (boxes (a + coordVec i)).Nonempty →
    L ^ 3 ≤ (boxes a).card ∧ L ^ 3 ≤ (boxes (a + coordVec i)).card ∧
      ∃ lo hi : Site, lo ≤ hi ∧ boxes a ∪ boxes (a + coordVec i) = box lo hi ∧ ∀ j, boxSide lo hi j ≤ 6 * L

/-- The squared norm density of a field on the region `Ω`. -/
@[expose] def density (Ω : Finset Site) (p : EdgeScalarField Site) (x : Site) : ℝ :=
  p x none ^ 2 + ∑ i : Fin 3, if x + coordVec i ∈ Ω then p x (some i) ^ 2 else 0

lemma density_nonneg (Ω : Finset Site) (p : EdgeScalarField Site) (x : Site) : 0 ≤ density Ω p x :=
  add_nonneg (sq_nonneg _) <| Finset.sum_nonneg fun _ _ => by
    split_ifs
    exacts [sq_nonneg _, le_rfl]

lemma bondEnergy_le {Q Ω : Finset Site} (h : Q ⊆ Ω) (p : EdgeScalarField Site) :
    bondEnergy Q p ≤ ∑ x ∈ Q, ∑ i : Fin 3, if x + coordVec i ∈ Ω then p x (some i) ^ 2 else 0 := by
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun i _ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h h1) h2
  · exact sq_nonneg _
  · exact le_rfl

variable {boxes : Site → Finset Site} {L : ℕ}

/-- Disjoint boxes: the sum over the boxes of a family of indices is at most the sum over the region. -/
lemma BoxSystem.sum_le (sys : BoxSystem boxes L) (G : Finset Site) (c : Site) (Ω : Finset Site)
    (hΩ : ∀ m ∈ G, boxes (m + c) ⊆ Ω) (e : Site → ℝ) (he : ∀ x, 0 ≤ e x) :
    ∑ m ∈ G, ∑ x ∈ boxes (m + c), e x ≤ ∑ x ∈ Ω, e x := by
  rw [← Finset.sum_biUnion]
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.biUnion_subset.2 hΩ) fun x _ _ => he x
  · intro m _ m' _ hne
    exact Finset.disjoint_left.2 fun x h h' => hne (add_right_cancel (sys.disj _ _ x h h'))

lemma BoxSystem.card_le (sys : BoxSystem boxes L) (m : Site) : (boxes m).card ≤ (3 * L) ^ 3 := by
  rcases (boxes m).eq_empty_or_nonempty with h | h
  · simp [h]
  obtain ⟨lo, hi, hle, hb, hs⟩ := sys.isBox m h
  have h3 : ∀ i, (Finset.Icc (lo i) (hi i)).card ≤ 3 * L := fun i => by
    have := hs i
    unfold boxSide at this
    rw [Int.card_Icc]
    omega
  rw [hb]
  change (Finset.Icc lo hi).card ≤ _
  rw [Pi.card_Icc]
  exact (Finset.prod_le_prod fun i _ => h3 i).trans_eq (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])

/-- The Poincaré bound on one box (proof of Lemma 16.6). -/
private lemma sum_sq_reconU_le (sys : BoxSystem boxes L) {J : ℝ} (hLJ : (L : ℝ) ≤ 2 * J) (m : Site)
    (Ω : Finset Site) (hm : boxes m ⊆ Ω) (p : EdgeScalarField Site) :
    ∑ x ∈ boxes m, reconU J (boxes m) p x ^ 2 ≤ 216 * J ^ 2 * ∑ x ∈ boxes m, density Ω p x := by
  rcases (boxes m).eq_empty_or_nonempty with h | h
  · simp [h]
  obtain ⟨lo, hi, hle, hb, hs⟩ := sys.isBox m h
  have hP := pot_poincare hle (N := 3 * L) (fun i => by exact_mod_cast hs i) p
  rw [← hb] at hP
  have hE := bondEnergy_le hm p
  have h1 : ∑ x ∈ boxes m, reconU J (boxes m) p x ^ 2 ≤
      2 * (∑ x ∈ boxes m, pot (boxes m) p x ^ 2) + 2 * J ^ 2 * ∑ x ∈ boxes m, p x none ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x hx => ?_
    rw [reconU_of_mem J p hx]
    nlinarith [sq_nonneg (pot (boxes m) p x - J * p x none)]
  unfold density
  rw [Finset.sum_add_distrib]
  set W := ∑ x ∈ boxes m, p x none ^ 2 with hW
  set E := ∑ x ∈ boxes m, ∑ i : Fin 3, if x + coordVec i ∈ Ω then p x (some i) ^ 2 else 0 with hEdef
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hE0 : 0 ≤ E := (bondEnergy_nonneg _ _).trans hE
  have hL2 : (L : ℝ) ^ 2 ≤ 4 * J ^ 2 := by
    have := pow_le_pow_left₀ (Nat.cast_nonneg L) hLJ 2
    linarith
  have h2 : ∑ x ∈ boxes m, pot (boxes m) p x ^ 2 ≤ 108 * J ^ 2 * E := by
    refine hP.trans ((mul_le_mul_of_nonneg_left hE (by positivity)).trans ?_)
    exact mul_le_mul_of_nonneg_right (by nlinarith) hE0
  nlinarith [mul_nonneg (sq_nonneg J) hW0]

/-- The difference of means on one adjacent pair (proof of Lemma 16.6). -/
private lemma sq_adjacentB_le (sys : BoxSystem boxes L) (hL : 0 < L) (a : Site) (i : Fin 3) (Ω : Finset Site)
    (ha : (boxes a).Nonempty) (ha' : (boxes (a + coordVec i)).Nonempty) (haΩ : boxes a ⊆ Ω)
    (haΩ' : boxes (a + coordVec i) ⊆ Ω) (p : EdgeScalarField Site) :
    adjacentB (boxes a) (boxes (a + coordVec i)) p ^ 2 ≤
      432 / L * (∑ x ∈ boxes a, density Ω p x + ∑ x ∈ boxes (a + coordVec i), density Ω p x) := by
  obtain ⟨hc, hc', lo, hi, hle, hU, hs⟩ := sys.adj a i ha ha'
  have hL' : (0 : ℝ) < L := Nat.cast_pos.2 hL
  have h := adjacentB_bound hle hU (v := (L : ℝ) ^ 3) (N := 6 * L) (by positivity)
    (fun j => by exact_mod_cast hs j) (by exact_mod_cast hc) (by exact_mod_cast hc') p
  have hE := bondEnergy_le (Finset.union_subset haΩ haΩ') p
  have hd : Disjoint (boxes a) (boxes (a + coordVec i)) := Finset.disjoint_left.2 fun x h1 h2 => by
    have := congrFun (sys.disj _ _ x h1 h2) i
    simp [coordVec] at this
  have h2 : bondEnergy (boxes a ∪ boxes (a + coordVec i)) p ≤
      ∑ x ∈ boxes a, density Ω p x + ∑ x ∈ boxes (a + coordVec i), density Ω p x := by
    refine hE.trans ?_
    rw [Finset.sum_union hd]
    exact add_le_add (Finset.sum_le_sum fun x _ => le_add_of_nonneg_left (sq_nonneg _))
      (Finset.sum_le_sum fun x _ => le_add_of_nonneg_left (sq_nonneg _))
  have h3 := h.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  set S := ∑ x ∈ boxes a, density Ω p x + ∑ x ∈ boxes (a + coordVec i), density Ω p x
  rw [div_mul_eq_mul_div, le_div_iff₀ hL']
  refine le_of_mul_le_mul_left ?_ (pow_pos hL' 2)
  nlinarith [h3]

/-- The square sum of the differences `b_{m,m+k}` (proof of Lemma 16.6). -/
private lemma sum_sq_reconB_le (sys : BoxSystem boxes L) (hL : 0 < L) (k : Site) (G Ω : Finset Site)
    (hG : ∀ m ∈ G, (boxes m).Nonempty ∧ (boxes (m + k)).Nonempty)
    (hΩ : ∀ m ∈ G, ∀ c, Between k c → boxes (m + c) ⊆ Ω) (p : EdgeScalarField Site) :
    ∑ m ∈ G, reconB boxes p m (m + k) ^ 2 ≤ 3456 * Site.norm k ^ 2 / L * ∑ x ∈ Ω, density Ω p x := by
  obtain ⟨κ, _, off, dir, hcard, hbet, hb⟩ := abs_reconB_le k
  set N := ∑ x ∈ Ω, density Ω p x with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun x _ => density_nonneg _ _ _
  have hL' : (0 : ℝ) < L := Nat.cast_pos.2 hL
  have h1 : ∀ m ∈ G, reconB boxes p m (m + k) ^ 2 ≤
      Fintype.card κ * ∑ j, adjacentB (boxes (m + off j)) (boxes (m + off j + coordVec (dir j))) p ^ 2 := by
    intro m _
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) (hb boxes p m) 2).trans ?_
    refine sq_sum_le_card_mul_sum_sq.trans (le_of_eq ?_)
    simp only [sq_abs, Finset.card_univ]
  have h2 : ∀ j, ∑ m ∈ G, adjacentB (boxes (m + off j)) (boxes (m + off j + coordVec (dir j))) p ^ 2 ≤
      864 / L * N := by
    intro j
    have h3 : ∀ m ∈ G, adjacentB (boxes (m + off j)) (boxes (m + off j + coordVec (dir j))) p ^ 2 ≤
        432 / L * (∑ x ∈ boxes (m + off j), density Ω p x +
          ∑ x ∈ boxes (m + (off j + coordVec (dir j))), density Ω p x) := by
      intro m hm
      rw [← add_assoc]
      have e := add_assoc m (off j) (coordVec (dir j))
      exact sq_adjacentB_le sys hL _ _ Ω (sys.conv m k _ (hG m hm).1 (hG m hm).2 (hbet j).1)
        (e ▸ sys.conv m k _ (hG m hm).1 (hG m hm).2 (hbet j).2) (hΩ m hm _ (hbet j).1)
        (e ▸ hΩ m hm _ (hbet j).2) p
    refine (Finset.sum_le_sum h3).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    have h4 := sys.sum_le G (off j) Ω (fun m hm => hΩ m hm _ (hbet j).1) (density Ω p) (density_nonneg Ω p)
    have h5 := sys.sum_le G (off j + coordVec (dir j)) Ω (fun m hm => hΩ m hm _ (hbet j).2) (density Ω p)
      (density_nonneg Ω p)
    refine (mul_le_mul_of_nonneg_left (add_le_add h4 h5) (by positivity)).trans_eq ?_
    rw [← hN]
    ring
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => h2 j) (Nat.cast_nonneg _)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h6 := pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2
  have h7 : 0 ≤ 864 / (L : ℝ) * N := by positivity
  calc (Fintype.card κ : ℝ) * (Fintype.card κ * (864 / L * N))
      = (Fintype.card κ : ℝ) ^ 2 * (864 / L * N) := by ring
    _ ≤ (2 * Site.norm k) ^ 2 * (864 / L * N) := mul_le_mul_of_nonneg_right h6 h7
    _ = 3456 * Site.norm k ^ 2 / L * N := by ring

/-- The polarization of one term of (16.13). -/
private lemma meansTerm_polar (J : ℝ) (R : Site → Site → ℝ) (p p' : EdgeScalarField Site) (m m' : Site) :
    (meansTerm J boxes R (p + p') m m' - meansTerm J boxes R (p - p') m m') / 4 =
      ((∑ x ∈ boxes m, ∑ y ∈ boxes m', reconU J (boxes m) p x * R x y * reconU J (boxes m') p' y) +
        ∑ x ∈ boxes m, ∑ y ∈ boxes m', reconU J (boxes m) p' x * R x y * reconU J (boxes m') p y) / 2 +
      reconB boxes p m m' * (∑ x ∈ boxes m, ∑ y ∈ boxes m', reconU J (boxes m) p' x * R x y * 1) +
      reconB boxes p' m m' * (∑ x ∈ boxes m, ∑ y ∈ boxes m', reconU J (boxes m) p x * R x y * 1) -
      reconB boxes p m m' * reconB boxes p' m m' * (∑ x ∈ boxes m, ∑ y ∈ boxes m', 1 * R x y * 1) / 2 := by
  have h1 : ∀ f g f' g' : Site → ℝ,
      (∑ x ∈ boxes m, ∑ y ∈ boxes m', (f x + g x) * R x y * (f' y + g' y)) -
        (∑ x ∈ boxes m, ∑ y ∈ boxes m', (f x - g x) * R x y * (f' y - g' y)) =
      2 * (∑ x ∈ boxes m, ∑ y ∈ boxes m', f x * R x y * g' y) +
        2 * (∑ x ∈ boxes m, ∑ y ∈ boxes m', g x * R x y * f' y) := by
    intro f g f' g'
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have h2 : ∀ f g : Site → ℝ, (∑ x ∈ boxes m, ∑ y ∈ boxes m', (f x + g x) * R x y) =
      (∑ x ∈ boxes m, ∑ y ∈ boxes m', f x * R x y) + ∑ x ∈ boxes m, ∑ y ∈ boxes m', g x * R x y := by
    intro f g
    simp only [add_mul, Finset.sum_add_distrib]
  have h3 : ∀ f g : Site → ℝ, (∑ x ∈ boxes m, ∑ y ∈ boxes m', (f x - g x) * R x y) =
      (∑ x ∈ boxes m, ∑ y ∈ boxes m', f x * R x y) - ∑ x ∈ boxes m, ∑ y ∈ boxes m', g x * R x y := by
    intro f g
    simp only [sub_mul, Finset.sum_sub_distrib]
  unfold meansTerm
  simp only [reconU_add, reconU_sub, reconB_add, reconB_sub, mul_one, one_mul]
  rw [h2, h3]
  linear_combination (1 / 4 : ℝ) * h1 (reconU J (boxes m) p) (reconU J (boxes m) p') (reconU J (boxes m') p)
    (reconU J (boxes m') p')

/-- The square root of the sum of the squares of `u_Q°` over the box of index `m`. -/
private noncomputable def normU (J : ℝ) (Q : Finset Site) (p : EdgeScalarField Site) : ℝ :=
  √(∑ x ∈ Q, reconU J Q p x ^ 2)

private lemma abs_term_le {J K : ℝ} (hK0 : 0 ≤ K) (R : Site → Site → ℝ) (p p' : EdgeScalarField Site) (m m' : Site)
    (hK : matOpNorm (Matrix.of fun x y : (boxes m ∪ boxes m' : Finset Site) =>
      if x.1 ∈ boxes m ∧ y.1 ∈ boxes m' then R x.1 y.1 else 0) ≤ K)
    {V : ℝ} (hV : ((boxes m).card : ℝ) ≤ V) (hV' : ((boxes m').card : ℝ) ≤ V) :
    |(meansTerm J boxes R (p + p') m m' - meansTerm J boxes R (p - p') m m') / 4| ≤
      K * ((normU J (boxes m) p * normU J (boxes m') p' + normU J (boxes m) p' * normU J (boxes m') p) / 2 +
        |reconB boxes p m m'| * √V * normU J (boxes m) p' + |reconB boxes p' m m'| * √V * normU J (boxes m) p +
        (|reconB boxes p m m'| * √V) * (|reconB boxes p' m m'| * √V) / 2) := by
  have hbl := fun f g => block_bound (boxes m) (boxes m') R f g hK
  have hone : √(∑ _y ∈ boxes m', (1 : ℝ) ^ 2) ≤ √V := by
    refine Real.sqrt_le_sqrt ?_
    simpa using hV'
  have hone' : √(∑ _x ∈ boxes m, (1 : ℝ) ^ 2) ≤ √V := by
    refine Real.sqrt_le_sqrt ?_
    simpa using hV
  have hT : ∀ q : EdgeScalarField Site,
      |∑ x ∈ boxes m, ∑ y ∈ boxes m', reconU J (boxes m) q x * R x y * 1| ≤ K * normU J (boxes m) q * √V :=
    fun q => (hbl _ fun _ => 1).trans (mul_le_mul_of_nonneg_left hone (mul_nonneg hK0 (Real.sqrt_nonneg _)))
  have hW : |∑ x ∈ boxes m, ∑ y ∈ boxes m', 1 * R x y * 1| ≤ K * √V * √V :=
    (hbl (fun _ => 1) fun _ => 1).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hone' hK0) hone (Real.sqrt_nonneg _)
        (mul_nonneg hK0 (Real.sqrt_nonneg _)))
  have hS : ∀ q q' : EdgeScalarField Site,
      |∑ x ∈ boxes m, ∑ y ∈ boxes m', reconU J (boxes m) q x * R x y * reconU J (boxes m') q' y| ≤
        K * normU J (boxes m) q * normU J (boxes m') q' := fun q q' => hbl _ _
  have h1 := hS p p'
  have h2 := hS p' p
  have h3 := hT p'
  have h4 := hT p
  rw [meansTerm_polar]
  set S1 := ∑ x ∈ boxes m, ∑ y ∈ boxes m', reconU J (boxes m) p x * R x y * reconU J (boxes m') p' y
  set S2 := ∑ x ∈ boxes m, ∑ y ∈ boxes m', reconU J (boxes m) p' x * R x y * reconU J (boxes m') p y
  set T1 := ∑ x ∈ boxes m, ∑ y ∈ boxes m', reconU J (boxes m) p' x * R x y * 1
  set T2 := ∑ x ∈ boxes m, ∑ y ∈ boxes m', reconU J (boxes m) p x * R x y * 1
  set W := ∑ x ∈ boxes m, ∑ y ∈ boxes m', 1 * R x y * 1
  set b := reconB boxes p m m'
  set b' := reconB boxes p' m m'
  have h5 : |b * T1| ≤ |b| * (K * normU J (boxes m) p' * √V) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
  have h6 : |b' * T2| ≤ |b'| * (K * normU J (boxes m) p * √V) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
  have h7 : |b * b' * W| ≤ |b| * |b'| * (K * √V * √V) := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left hW (by positivity)
  rw [abs_le] at h1 h2 h5 h6 h7 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h5.1, h5.2, h6.1, h6.2, h7.1, h7.2]

private lemma sum_mul_le_of_sq {ι : Type*} (s : Finset ι) (f g : ι → ℝ) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : ∑ i ∈ s, f i ^ 2 ≤ A ^ 2) (hg : ∑ i ∈ s, g i ^ 2 ≤ B ^ 2) : ∑ i ∈ s, f i * g i ≤ A * B := by
  refine (Real.sum_mul_le_sqrt_mul_sqrt s f g).trans (mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) hA)
  · exact (Real.sqrt_le_left hA).2 hf
  · exact (Real.sqrt_le_left hB).2 hg

/-- Cauchy–Schwarz over the pairs of nonempty boxes (proof of Lemma 16.6). -/
private lemma abs_sum_le (sys : BoxSystem boxes L) (hL : 0 < L) {J K : ℝ} (hJ : 1 ≤ J) (hLJ : (L : ℝ) ≤ 2 * J)
    (hK0 : 0 ≤ K) (k : Site) (R : Site → Site → ℝ)
    (hK : ∀ m, matOpNorm (Matrix.of fun x y : (boxes m ∪ boxes (m + k) : Finset Site) =>
      if x.1 ∈ boxes m ∧ y.1 ∈ boxes (m + k) then R x.1 y.1 else 0) ≤ K)
    (G Ω : Finset Site) (hG : ∀ m ∈ G, (boxes m).Nonempty ∧ (boxes (m + k)).Nonempty)
    (hΩ : ∀ m ∈ G, ∀ c, Between k c → boxes (m + c) ⊆ Ω) (p p' : EdgeScalarField Site) :
    |∑ m ∈ G, (meansTerm J boxes R (p + p') m (m + k) - meansTerm J boxes R (p - p') m (m + k)) / 4| ≤
      626 ^ 2 * (1 + Site.norm k) ^ 2 * K * J ^ 2 *
        √(∑ x ∈ Ω, density Ω p x) * √(∑ x ∈ Ω, density Ω p' x) := by
  set n := Site.norm k with hn
  have hn0 : 0 ≤ n := norm_nonneg _
  have hJ0 : 0 ≤ J := zero_le_one.trans hJ
  have hL' : (0 : ℝ) < L := Nat.cast_pos.2 hL
  set V : ℝ := (3 * L) ^ 3 with hV
  have hV0 : 0 ≤ V := by positivity
  set N : EdgeScalarField Site → ℝ := fun q => √(∑ x ∈ Ω, density Ω q x) with hN
  have hN0 : ∀ q, 0 ≤ N q := fun q => Real.sqrt_nonneg _
  have hNsq : ∀ q, N q ^ 2 = ∑ x ∈ Ω, density Ω q x := fun q =>
    Real.sq_sqrt (Finset.sum_nonneg fun x _ => density_nonneg _ _ _)
  have hk0 : Between k 0 := fun i => ⟨min_le_left _ _, le_max_left _ _⟩
  have hkk : Between k k := fun i => ⟨min_le_right _ _, le_max_right _ _⟩
  have hU : ∀ q, ∀ c, Between k c → ∑ m ∈ G, normU J (boxes (m + c)) q ^ 2 ≤ (15 * J * N q) ^ 2 := by
    intro q c hc
    have h1 : ∀ m ∈ G, normU J (boxes (m + c)) q ^ 2 ≤ 216 * J ^ 2 * ∑ x ∈ boxes (m + c), density Ω q x := by
      intro m hm
      rw [normU, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      exact sum_sq_reconU_le sys hLJ _ Ω (hΩ m hm c hc) q
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (sys.sum_le G c Ω (fun m hm => hΩ m hm c hc) _ (density_nonneg Ω q))
      (by positivity)).trans ?_
    rw [← hNsq]
    nlinarith [mul_nonneg (sq_nonneg J) (sq_nonneg (N q))]
  have hU0 : ∀ q, ∑ m ∈ G, normU J (boxes m) q ^ 2 ≤ (15 * J * N q) ^ 2 := by
    intro q
    simpa only [add_zero] using hU q 0 hk0
  set β : EdgeScalarField Site → Site → ℝ := fun q m => |reconB boxes q m (m + k)| * √V with hβ
  have hB : ∀ q, ∑ m ∈ G, β q m ^ 2 ≤ (611 * J * n * N q) ^ 2 := by
    intro q
    have h1 : ∑ m ∈ G, β q m ^ 2 = V * ∑ m ∈ G, reconB boxes q m (m + k) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hβ]
      simp only [mul_pow, sq_abs, Real.sq_sqrt hV0, mul_comm]
    rw [h1]
    refine (mul_le_mul_of_nonneg_left (sum_sq_reconB_le sys hL k G Ω hG hΩ q) hV0).trans ?_
    rw [← hNsq, ← hn]
    have h2 : V * (3456 * n ^ 2 / L * N q ^ 2) = 93312 * (L : ℝ) ^ 2 * (n * N q) ^ 2 := by
      rw [hV]
      field_simp
      ring
    have hL2 : (L : ℝ) ^ 2 ≤ 4 * J ^ 2 := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg L) hLJ 2
      linarith
    rw [h2]
    nlinarith [mul_le_mul_of_nonneg_right hL2 (sq_nonneg (n * N q)),
      mul_nonneg (sq_nonneg J) (sq_nonneg (n * N q))]
  have hA : ∀ q, 0 ≤ 15 * J * N q := fun q => mul_nonneg (by positivity) (hN0 q)
  have hBB : ∀ q, 0 ≤ 611 * J * n * N q := fun q => mul_nonneg (by positivity) (hN0 q)
  have hterm : ∀ m ∈ G,
      |(meansTerm J boxes R (p + p') m (m + k) - meansTerm J boxes R (p - p') m (m + k)) / 4| ≤
        K * ((normU J (boxes m) p * normU J (boxes (m + k)) p' +
            normU J (boxes m) p' * normU J (boxes (m + k)) p) / 2 +
          β p m * normU J (boxes m) p' + β p' m * normU J (boxes m) p + β p m * β p' m / 2) := by
    intro m _
    have hc : ∀ m, ((boxes m).card : ℝ) ≤ V := fun m => by
      rw [hV]
      exact_mod_cast sys.card_le m
    exact abs_term_le hK0 R p p' m (m + k) (hK m) (hc _) (hc _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [← Finset.mul_sum]
  simp only [Finset.sum_add_distrib, ← Finset.sum_div]
  have s1 := sum_mul_le_of_sq G _ _ (hA p) (hA p') (hU0 p) (hU p' k hkk)
  have s2 := sum_mul_le_of_sq G _ _ (hA p') (hA p) (hU0 p') (hU p k hkk)
  have s3 := sum_mul_le_of_sq G _ _ (hBB p) (hA p') (hB p) (hU0 p')
  have s4 := sum_mul_le_of_sq G _ _ (hBB p') (hA p) (hB p') (hU0 p)
  have s5 := sum_mul_le_of_sq G _ _ (hBB p) (hBB p') (hB p) (hB p')
  have htot : (15 * J + 611 * J * n) ^ 2 ≤ 626 ^ 2 * (1 + n) ^ 2 * J ^ 2 := by
    have h1 : 15 * J + 611 * J * n ≤ 626 * (1 + n) * J := by nlinarith [mul_nonneg hJ0 hn0]
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    linarith
  have hfin := mul_le_mul_of_nonneg_right htot (mul_nonneg (hN0 p) (hN0 p'))
  change _ ≤ 626 ^ 2 * (1 + n) ^ 2 * K * J ^ 2 * N p * N p'
  refine (mul_le_mul_of_nonneg_left (c := (15 * J + 611 * J * n) ^ 2 * (N p * N p')) ?_ hK0).trans ?_
  · nlinarith [mul_nonneg (mul_nonneg (hBB p) (hBB p')) zero_le_one, mul_nonneg (hA p) (hA p'),
      mul_nonneg (hA p) (hBB p'), mul_nonneg (hBB p) (hA p')]
  · refine (mul_le_mul_of_nonneg_left hfin hK0).trans_eq ?_
    ring

/-- **Lemma 16.6** for one system of boxes: the bound for the polarization of the offset form. -/
lemma abs_polarize_le (sys : BoxSystem boxes L) (hL : 0 < L) {J K : ℝ} (hJ : 1 ≤ J) (hLJ : (L : ℝ) ≤ 2 * J)
    (k : Site) (R : Site → Site → ℝ)
    (hK : ∀ m, matOpNorm (Matrix.of fun x y : (boxes m ∪ boxes (m + k) : Finset Site) =>
      if x.1 ∈ boxes m ∧ y.1 ∈ boxes (m + k) then R x.1 y.1 else 0) ≤ K)
    (F Ω : Finset Site)
    (hΩ : ∀ m ∈ F, (boxes m).Nonempty → (boxes (m + k)).Nonempty → ∀ c, Between k c → boxes (m + c) ⊆ Ω)
    (p p' : EdgeScalarField Site)
    (hadd : ∀ m ∉ F, meansTerm J boxes R (p + p') m (m + k) = 0)
    (hsub : ∀ m ∉ F, meansTerm J boxes R (p - p') m (m + k) = 0) :
    |polarize (fun q => J ^ (-2 : ℤ) * ∑ᶠ m : Site, meansTerm J boxes R q m (m + k)) p p'| ≤
      626 ^ 2 * (1 + Site.norm k) ^ 2 * K * √(∑ x ∈ Ω, density Ω p x) * √(∑ x ∈ Ω, density Ω p' x) := by
  have hJ0 : 0 < J := zero_lt_one.trans_le hJ
  have hK0 : 0 ≤ K := le_trans (norm_nonneg _) (hK 0)
  set G := F.filter fun m => (boxes m).Nonempty ∧ (boxes (m + k)).Nonempty with hGdef
  have hsum : ∀ q : EdgeScalarField Site, (∀ m ∉ F, meansTerm J boxes R q m (m + k) = 0) →
      ∑ᶠ m : Site, meansTerm J boxes R q m (m + k) = ∑ m ∈ G, meansTerm J boxes R q m (m + k) := by
    intro q hq
    refine finsum_eq_sum_of_support_subset _ fun m hm => ?_
    rw [Function.mem_support] at hm
    rw [Finset.mem_coe, hGdef, Finset.mem_filter]
    refine ⟨not_imp_comm.1 (hq m) hm, ?_, ?_⟩
    · refine Finset.nonempty_iff_ne_empty.2 fun h => hm ?_
      simp [meansTerm, h]
    · refine Finset.nonempty_iff_ne_empty.2 fun h => hm ?_
      simp [meansTerm, h]
  have h := abs_sum_le sys hL hJ hLJ hK0 k R hK G Ω (fun m hm => (Finset.mem_filter.1 hm).2)
    (fun m hm => hΩ m (Finset.mem_filter.1 hm).1 (Finset.mem_filter.1 hm).2.1 (Finset.mem_filter.1 hm).2.2) p p'
  have e : polarize (fun q => J ^ (-2 : ℤ) * ∑ᶠ m : Site, meansTerm J boxes R q m (m + k)) p p' =
      J ^ (-2 : ℤ) * ∑ m ∈ G, (meansTerm J boxes R (p + p') m (m + k) - meansTerm J boxes R (p - p') m (m + k)) / 4 := by
    dsimp only [polarize]
    rw [hsum _ hadd, hsum _ hsub, ← Finset.sum_div, Finset.sum_sub_distrib]
    ring
  rw [e, abs_mul, abs_of_pos (zpow_pos hJ0 _)]
  refine (mul_le_mul_of_nonneg_left h (zpow_pos hJ0 _).le).trans_eq ?_
  have h2 : J ^ (-2 : ℤ) * J ^ 2 = 1 := by
    rw [zpow_neg, zpow_ofNat, inv_mul_cancel₀ (pow_ne_zero 2 hJ0.ne')]
  linear_combination (626 ^ 2 * (1 + Site.norm k) ^ 2 * K * √(∑ x ∈ Ω, density Ω p x) *
    √(∑ x ∈ Ω, density Ω p' x)) * h2

end QD.M11Reconstruction
