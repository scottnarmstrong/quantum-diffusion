module

public import QD.Defs.M11.Forms
public import QD.Lib.MeansSeen
public import QD.Lib.ReconBoxes

/-!
# `CommutatorClaim`: the decomposition into cubes (§16.7)

"Partition the lattice into cubes of side length `⌈J^{101}⌉`. Only neighboring cubes interact. On each interacting pair subtract
a common value of `Y` and use (16.18). Summing the squares gives (16.32) by bounded overlap." Here the kernel
is abstract: it vanishes beyond the range `R` and it is bounded from `ℓ²` to `ℓ²` on fields supported on the enlarged box.
-/

public section

namespace QD.CommutatorClaim

open QD.Lib.MeansSeen

/-- The cube of index `n` of side `R` together with its neighbours. -/
@[expose] def nbhd (R : ℕ) (n : Site) : Finset Site :=
  box (fun i => R * n i - R) (fun i => R * n i + 2 * R - 1)

private lemma mem_nbhd {R : ℕ} {n y : Site} :
    y ∈ nbhd R n ↔ ∀ i, (R : ℤ) * n i - R ≤ y i ∧ y i ≤ R * n i + 2 * R - 1 := by
  unfold nbhd box
  rw [Finset.mem_Icc]
  exact ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩

private lemma cell_coord {R : ℕ} (hR : 0 < R) (x : Site) (i : Fin 3) :
    (R : ℤ) * boxIndex 0 R x i ≤ x i ∧ x i ≤ R * boxIndex 0 R x i + R - 1 := by
  have h := QD.Lib.ReconBoxes.ediv_bounds 0 R hR (x i)
  rw [zero_add] at h
  change (R : ℤ) * ((x i - 0) / R) ≤ x i ∧ x i ≤ R * ((x i - 0) / R) + R - 1
  omega

/-- A site lies in the neighbourhoods of at most `27` cubes. -/
private lemma card_cells_le {R : ℕ} (hR : 0 < R) (I : Finset Site) (y : Site) :
    (I.filter fun n => y ∈ nbhd R n).card ≤ 27 := by
  set m := boxIndex 0 R y with hm
  have hsub : (I.filter fun n => y ∈ nbhd R n) ⊆ Finset.Icc (fun i => m i - 1) (fun i => m i + 1) := by
    intro n hn
    have h := mem_nbhd.1 (Finset.mem_filter.1 hn).2
    have hR' : (0 : ℤ) < R := Int.natCast_pos.2 hR
    have key : ∀ i, m i - 1 ≤ n i ∧ n i ≤ m i + 1 := by
      intro i
      have c := cell_coord hR y i
      rw [← hm] at c
      constructor
      · have h1 : (R : ℤ) * m i < R * (n i + 2) := by
          rw [mul_add]
          have := (h i).2
          omega
        have := lt_of_mul_lt_mul_left h1 hR'.le
        omega
      · have h1 : (R : ℤ) * n i < R * (m i + 2) := by
          rw [mul_add]
          have := (h i).1
          omega
        have := lt_of_mul_lt_mul_left h1 hR'.le
        omega
    exact Finset.mem_Icc.2 ⟨fun i => (key i).1, fun i => (key i).2⟩
  refine (Finset.card_le_card hsub).trans_eq ?_
  have h3 : ∀ i, (m i + 1 + 1 - (m i - 1)).toNat = 3 := fun i => by omega
  simp only [Pi.card_Icc, Int.card_Icc, h3, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  norm_num

private lemma norm_le_of_coord {z : Site} {d : ℤ} (h : ∀ i, |z i| ≤ d) : Site.norm z ≤ 3 * d := by
  have h1 : Site.norm z ≤ ∑ i, |(z i : ℝ)| := by
    unfold Site.norm Site.toE
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
    simp only [Real.norm_eq_abs]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _
  have h2 : ∀ i, |(z i : ℝ)| ≤ d := fun i => by exact_mod_cast h i
  refine h1.trans ((Finset.sum_le_sum fun i _ => h2 i).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]

variable {K : Site → Option (Fin 3) → Site → Option (Fin 3) → ℝ} {R : ℕ} {S : Finset Site} {Y : Site → ℝ} {Kl : ℝ}
  {p : EdgeScalarField Site}

/-- The estimate on one cube: subtract the value of `Y` at a point `x₀` of the cube. -/
private lemma cell_bound (hR : 0 < R) (hrange : ∀ x a y b, (∃ i, (R : ℤ) < |x i - y i|) → K x a y b = 0)
    (hop : ∀ D ⊆ S, ∀ u : EdgeScalarField Site, (∀ x ∉ S, ∀ a, u x a = 0) →
      ∑ x ∈ D, ∑ a, (∑ y ∈ S, ∑ b, K x a y b * u y b) ^ 2 ≤ 4 * ∑ y ∈ S, ∑ b, u y b ^ 2)
    (hKl : 0 ≤ Kl) (hY : ∀ x ∈ S, ∀ y ∈ S, |Y x - Y y| ≤ Kl * Site.norm (x - y))
    {n x0 : Site} (hx0 : boxIndex 0 R x0 = n) (hx0S : x0 ∈ S) (hsub : nbhd R n ⊆ S) {D : Finset Site} (hDS : D ⊆ S)
    (hD : ∀ x ∈ D, boxIndex 0 R x = n) :
    ∑ x ∈ D, ∑ a, (∑ y ∈ S, ∑ b, K x a y b * ((Y y - Y x) * p y b)) ^ 2 ≤
      576 * Kl ^ 2 * R ^ 2 * ∑ y ∈ S, if y ∈ nbhd R n then ∑ b, p y b ^ 2 else 0 := by
  set u2 : EdgeScalarField Site := fun y b => if y ∈ nbhd R n then p y b else 0 with hu2
  set u1 : EdgeScalarField Site := fun y b => (Y y - Y x0) * u2 y b with hu1
  set N := ∑ y ∈ S, ∑ b, u2 y b ^ 2 with hN
  have hNe : (∑ y ∈ S, if y ∈ nbhd R n then ∑ b, p y b ^ 2 else 0) = N := by
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : y ∈ nbhd R n <;> simp [hu2, hy]
  have hin : ∀ x, boxIndex 0 R x = n → ∀ i, (R : ℤ) * n i ≤ x i ∧ x i ≤ R * n i + R - 1 := by
    intro x hx i
    rw [← hx]
    exact cell_coord hR x i
  have hosc : ∀ y ∈ S, (∀ i, |y i - x0 i| ≤ 2 * (R : ℤ)) → (Y y - Y x0) ^ 2 ≤ (6 * Kl * R) ^ 2 := by
    intro y hy h
    have h1 := hY y hy x0 hx0S
    have h2 : Site.norm (y - x0) ≤ 3 * ((2 * (R : ℤ) : ℤ) : ℝ) := norm_le_of_coord h
    have h3 : |Y y - Y x0| ≤ 6 * Kl * R := by
      refine (h1.trans (mul_le_mul_of_nonneg_left h2 hKl)).trans_eq ?_
      push_cast
      ring
    exact sq_le_sq' (abs_le.1 h3).1 (abs_le.1 h3).2
  have hsupp2 : ∀ y ∉ S, ∀ b, u2 y b = 0 := fun y hy b => ite_eq_right fun h => hy (hsub h)
  have hsupp1 : ∀ y ∉ S, ∀ b, u1 y b = 0 := fun y hy b => by simp only [hu1, hsupp2 y hy b, mul_zero]
  have h1N : ∑ y ∈ S, ∑ b, u1 y b ^ 2 ≤ (6 * Kl * R) ^ 2 * N := by
    rw [hN, Finset.mul_sum]
    refine Finset.sum_le_sum fun y hy => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    by_cases h : y ∈ nbhd R n
    · rw [show u1 y b ^ 2 = (Y y - Y x0) ^ 2 * u2 y b ^ 2 from mul_pow _ _ 2]
      refine mul_le_mul_of_nonneg_right (hosc y hy fun i => ?_) (sq_nonneg _)
      have h1 := mem_nbhd.1 h i
      have h2 := hin x0 hx0 i
      rw [abs_le]
      omega
    · have : u2 y b = 0 := ite_eq_right h
      simp [hu1, this]
  have hpt : ∀ x ∈ D, ∀ a, (∑ y ∈ S, ∑ b, K x a y b * ((Y y - Y x) * p y b)) ^ 2 ≤
      2 * (∑ y ∈ S, ∑ b, K x a y b * u1 y b) ^ 2 +
        2 * (6 * Kl * R) ^ 2 * (∑ y ∈ S, ∑ b, K x a y b * u2 y b) ^ 2 := by
    intro x hx a
    have hxc := hin x (hD x hx)
    have e : ∑ y ∈ S, ∑ b, K x a y b * ((Y y - Y x) * p y b) =
        (∑ y ∈ S, ∑ b, K x a y b * u1 y b) - (Y x - Y x0) * ∑ y ∈ S, ∑ b, K x a y b * u2 y b := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases h : y ∈ nbhd R n
      · have : u2 y b = p y b := ite_eq_left h
        simp only [hu1, this]
        ring
      · have hK : K x a y b = 0 := by
          refine hrange x a y b ?_
          by_contra hc
          push Not at hc
          refine h (mem_nbhd.2 fun i => ?_)
          have h1 := abs_le.1 (hc i)
          have h2 := hxc i
          omega
        simp [hK]
    have hx0' : (Y x - Y x0) ^ 2 ≤ (6 * Kl * R) ^ 2 := by
      refine hosc x (hDS hx) fun i => ?_
      have h1 := hxc i
      have h2 := hin x0 hx0 i
      rw [abs_le]
      omega
    rw [e]
    set A := ∑ y ∈ S, ∑ b, K x a y b * u1 y b
    set B := ∑ y ∈ S, ∑ b, K x a y b * u2 y b
    have h := mul_le_mul_of_nonneg_right hx0' (sq_nonneg B)
    rw [← mul_pow] at h
    linarith only [h, sq_nonneg (A + (Y x - Y x0) * B)]
  have hA := (hop D hDS u1 hsupp1).trans (mul_le_mul_of_nonneg_left h1N (by norm_num : (0 : ℝ) ≤ 4))
  have hB := hop D hDS u2 hsupp2
  rw [← hN] at hB
  refine (Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun a _ => hpt x hx a).trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hNe]
  refine (add_le_add (mul_le_mul_of_nonneg_left hA zero_le_two)
    (mul_le_mul_of_nonneg_left hB (mul_nonneg zero_le_two (sq_nonneg _)))).trans_eq ?_
  ring

/-- **(16.32)** in `ℓ²`, for a kernel of range `R` with norm at most `2`: sum over the cubes which meet `Q`. -/
lemma sum_comm_le {qlo qhi : Site} (hR : 0 < R) (hrange : ∀ x a y b, (∃ i, (R : ℤ) < |x i - y i|) → K x a y b = 0)
    (hS : S = box (fun i => qlo i - 10 * R) (fun i => qhi i + 10 * R))
    (hop : ∀ D ⊆ S, ∀ u : EdgeScalarField Site, (∀ x ∉ S, ∀ a, u x a = 0) →
      ∑ x ∈ D, ∑ a, (∑ y ∈ S, ∑ b, K x a y b * u y b) ^ 2 ≤ 4 * ∑ y ∈ S, ∑ b, u y b ^ 2)
    (hKl : 0 ≤ Kl) (hY : ∀ x ∈ S, ∀ y ∈ S, |Y x - Y y| ≤ Kl * Site.norm (x - y)) :
    ∑ x ∈ box qlo qhi, ∑ a, (∑ y ∈ S, ∑ b, K x a y b * ((Y y - Y x) * p y b)) ^ 2 ≤
      27 * 576 * Kl ^ 2 * R ^ 2 * ∑ y ∈ S, ∑ b, p y b ^ 2 := by
  have hmemS : ∀ y : Site, (∀ i, qlo i - 10 * (R : ℤ) ≤ y i ∧ y i ≤ qhi i + 10 * R) → y ∈ S := by
    intro y h
    rw [hS]
    exact Finset.mem_Icc.2 ⟨fun i => (h i).1, fun i => (h i).2⟩
  have hQ : ∀ x ∈ box qlo qhi, ∀ i, qlo i ≤ x i ∧ x i ≤ qhi i := fun x hx i => by
    have h := Finset.mem_Icc.1 hx
    exact ⟨h.1 i, h.2 i⟩
  have hQS : box qlo qhi ⊆ S := fun x hx => hmemS x fun i => by
    have := hQ x hx i
    omega
  set I := (box qlo qhi).image (boxIndex 0 R) with hI
  rw [← Finset.sum_fiberwise_of_maps_to (t := I) (g := boxIndex 0 R) fun x hx => Finset.mem_image_of_mem _ hx]
  have hcell : ∀ n ∈ I, ∑ x ∈ (box qlo qhi).filter (fun x => boxIndex 0 R x = n),
      ∑ a, (∑ y ∈ S, ∑ b, K x a y b * ((Y y - Y x) * p y b)) ^ 2 ≤
        576 * Kl ^ 2 * R ^ 2 * ∑ y ∈ S, if y ∈ nbhd R n then ∑ b, p y b ^ 2 else 0 := by
    intro n hn
    obtain ⟨x0, hx0, hx0n⟩ := Finset.mem_image.1 hn
    refine cell_bound hR hrange hop hKl hY hx0n (hQS hx0) (fun y hy => hmemS y fun i => ?_)
      ((Finset.filter_subset _ _).trans hQS) fun x hx => (Finset.mem_filter.1 hx).2
    have h1 := mem_nbhd.1 hy i
    have h2 := cell_coord hR x0 i
    rw [hx0n] at h2
    have h3 := hQ x0 hx0 i
    omega
  refine (Finset.sum_le_sum hcell).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hover : ∑ y ∈ S, ∑ n ∈ I, (if y ∈ nbhd R n then ∑ b, p y b ^ 2 else 0) ≤ 27 * ∑ y ∈ S, ∑ b, p y b ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_cells_le hR I y)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left hover (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _))).trans_eq ?_
  ring

end QD.CommutatorClaim
