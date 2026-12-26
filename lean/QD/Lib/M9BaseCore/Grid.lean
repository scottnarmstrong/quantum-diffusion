module

public import QD.Defs.Setting.Inputs
public import QD.Defs.M3.Band
public import QD.Lib.CubeBlocks

/-!
# The two grids of Lemma 14.21

The grid of the datum, of level `0` (§3.1), and the grid of sides comparable to `J_-^{0.6}`
on the same cube, at which Proposition 12.4 is applied a second time (proof of Lemma 14.21).
-/

@[expose] public section

namespace QD.Lib.M9BaseCore

open QD.Lib.CubeBlocks QD.Lib.Smooth

/-- A grid of level `j` consists of boxes with sides at least `J^{0.6}`, of diameter at most `6 J^{0.6}`. -/
lemma datumGrid_facts {Λ : Finset (Fin 3 → ℤ)} {𝒢 : Finpartition Λ} {J : ℝ} (hJ : 1 ≤ J) (h : IsGridOfLevel (ellOf J) Λ 𝒢) :
    (∀ Q ∈ 𝒢.parts, IsBoxWithSidesAtLeast (6⁻¹ * J ^ (0.6 : ℝ)) Q) ∧ (M3.gridDiameter 𝒢 : ℝ) ≤ 6 * J ^ (0.6 : ℝ) := by
  obtain ⟨a, n, -, P, hP, h𝒢⟩ := h
  have hx1 : 1 ≤ J ^ (0.6 : ℝ) := Real.one_le_rpow hJ (by norm_num)
  have hlow : J ^ (0.6 : ℝ) ≤ (ellOf J : ℝ) := Nat.le_ceil _
  have hup : (ellOf J : ℝ) ≤ J ^ (0.6 : ℝ) + 1 := (Nat.ceil_lt_add_one (zero_le_one.trans hx1)).le
  have hℓ : 1 ≤ ellOf J := Nat.one_le_ceil_iff.2 (zero_lt_one.trans_le hx1)
  -- every cell is a box `Icc u v` with sides between `ℓ` and `3ℓ`
  have hcell : ∀ Q ∈ 𝒢.parts, ∃ u v : Fin 3 → ℤ, u ≤ v ∧ Q = box u v ∧
      ∀ i, (ellOf J : ℤ) ≤ v i - u i + 1 ∧ v i - u i + 1 ≤ 3 * (ellOf J : ℤ) := by
    intro Q hQ
    rw [h𝒢, Finset.mem_image] at hQ
    obtain ⟨I, hI, rfl⟩ := hQ
    have hI' := Fintype.mem_piFinset.1 hI
    choose u v huv hlo hhi using fun i =>
      show ∃ u v : ℤ, I i = Finset.Icc u v ∧ ellOf J ≤ (I i).card ∧ (I i).card ≤ 3 * ellOf J from by
        obtain ⟨⟨u, v, e⟩, h1, h2⟩ := hP i (I i) (hI' i)
        exact ⟨u, v, e, h1, h2⟩
    have hc : ∀ i, (ellOf J : ℤ) ≤ v i - u i + 1 ∧ v i - u i + 1 ≤ 3 * (ellOf J : ℤ) := by
      intro i
      have h1 := hlo i
      have h2 := hhi i
      rw [huv i, Int.card_Icc] at h1 h2
      omega
    refine ⟨u, v, fun i => ?_, ?_, hc⟩
    · have h0 : (0 : ℤ) ≤ v i - u i := by
        have := (hc i).1
        omega
      exact sub_nonneg.1 h0
    · rw [box, Pi.Icc_eq]
      exact congrArg _ (funext huv)
  constructor
  · intro Q hQ
    obtain ⟨u, v, huv, e, hs⟩ := hcell Q hQ
    refine ⟨u, v, huv, e, fun i => ?_⟩
    have h1 : (ellOf J : ℝ) ≤ (boxSide u v i : ℝ) := by exact_mod_cast (hs i).1
    linarith
  · have h1 : M3.gridDiameter 𝒢 ≤ 3 * ellOf J := by
      refine Finset.sup_le fun Q hQ => Finset.sup_le fun x hx => Finset.sup_le fun y hy => Finset.sup_le fun i _ => ?_
      obtain ⟨u, v, -, e, hs⟩ := hcell Q hQ
      rw [e, box, Finset.mem_Icc] at hx hy
      have a1 : u i ≤ x i := hx.1 i
      have a2 : x i ≤ v i := hx.2 i
      have a3 : u i ≤ y i := hy.1 i
      have a4 : y i ≤ v i := hy.2 i
      have a5 := (hs i).2
      omega
    have h2 : (M3.gridDiameter 𝒢 : ℝ) ≤ 3 * (ellOf J : ℝ) := by exact_mod_cast h1
    linarith

/-- The blocks of side comparable to `L` have sides at least `L`. -/
lemma block_sides {a : Fin 3 → ℤ} {n L : ℕ} (hL : 0 < L) (hn : L ≤ n) :
    ∀ Q ∈ (blocks a n L).parts, IsBoxWithSidesAtLeast (L : ℝ) Q := by
  intro Q hQ
  obtain ⟨lo, hi, hle, e⟩ := isBox_blocks hL hn Q hQ
  refine ⟨lo, hi, hle, e, fun i => ?_⟩
  obtain ⟨y, hy, hQy⟩ := mem_blocks.1 hQ
  set k := blockIndex a n L y with hk
  have hq : 1 ≤ n / L := (Nat.one_le_div_iff hL).2 hn
  have hkq : ∀ j, k j ≤ n / L - 1 := fun j => min_le_right _ _
  have hkn : ∀ j, k j * L + L ≤ n := by
    intro j
    have h1 : k j + 1 ≤ n / L := by
      have := hkq j
      omega
    have h2 := (Nat.mul_le_mul_right L h1).trans (Nat.div_mul_le_self _ _)
    rwa [Nat.add_mul, one_mul] at h2
  have hpt : ∀ t : ℕ, t < L → (fun j => a j + 1 + ((k j * L + t : ℕ) : ℤ)) ∈ box lo hi := by
    intro t ht
    rw [← e, ← hQy, block3, Finset.mem_filter]
    refine ⟨mem_cube_iff.2 fun j => ?_, funext fun j => ?_⟩
    · have := hkn j
      omega
    · have e1 : (a j + 1 + ((k j * L + t : ℕ) : ℤ) - a j - 1).toNat = k j * L + t := by omega
      have e2 : (k j * L + t) / L = k j :=
        Nat.div_eq_of_lt_le (Nat.le_add_right _ _) (by rw [Nat.add_mul, one_mul]; omega)
      change min ((a j + 1 + ((k j * L + t : ℕ) : ℤ) - a j - 1).toNat / L) (n / L - 1) = k j
      rw [e1, e2, min_eq_left (hkq j)]
  have h1 := hpt 0 hL
  have h2 := hpt (L - 1) (by omega)
  rw [box, Finset.mem_Icc] at h1 h2
  have h3 : lo i ≤ a i + 1 + ((k i * L + 0 : ℕ) : ℤ) := h1.1 i
  have h4 : a i + 1 + ((k i * L + (L - 1) : ℕ) : ℤ) ≤ hi i := h2.2 i
  have h5 : (L : ℤ) ≤ boxSide lo hi i := by
    simp only [boxSide]
    omega
  exact_mod_cast h5

/-- The block grid at side `⌈J^{0.6}⌉`: boxes with sides at least `J^{0.6}/4`, of diameter at most `4 J^{0.6}`. -/
lemma blockGrid_facts {a : Fin 3 → ℤ} {n : ℕ} {J : ℝ} (hJ : 1 ≤ J) (hn : J ≤ n) :
    ∃ 𝒢 : Finpartition (cube a n),
      (∀ Q ∈ 𝒢.parts, IsBoxWithSidesAtLeast (4⁻¹ * J ^ (0.6 : ℝ)) Q) ∧
      (M3.gridDiameter 𝒢 : ℝ) ≤ 4 * J ^ (0.6 : ℝ) ∧
      ∀ Q ∈ 𝒢.parts, IsBox Q ∧ ∀ x ∈ Q, ∀ y ∈ Q, (supDist x y : ℝ) ≤ 4 * J := by
  have hx1 : 1 ≤ J ^ (0.6 : ℝ) := Real.one_le_rpow hJ (by norm_num)
  have hxJ : J ^ (0.6 : ℝ) ≤ J := by
    have := Real.rpow_le_rpow_of_exponent_le hJ (show (0.6 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  set L := ⌈J ^ (0.6 : ℝ)⌉₊ with hLdef
  have hL : 0 < L := Nat.ceil_pos.2 (zero_lt_one.trans_le hx1)
  have hlow : J ^ (0.6 : ℝ) ≤ (L : ℝ) := Nat.le_ceil _
  have hup : (L : ℝ) ≤ J ^ (0.6 : ℝ) + 1 := (Nat.ceil_lt_add_one (zero_le_one.trans hx1)).le
  have hLn : L ≤ n := Nat.ceil_le.2 (hxJ.trans hn)
  have hdist : ∀ Q ∈ (blocks a n L).parts, ∀ x ∈ Q, ∀ y ∈ Q, supDist x y ≤ 2 * L := by
    intro Q hQ x hx y hy
    obtain ⟨z, -, rfl⟩ := mem_blocks.1 hQ
    rw [block3, Finset.mem_filter] at hx hy
    exact supDist_le_of_block hL hLn hx.1 hy.1 (hx.2.trans hy.2.symm)
  have hdiam : M3.gridDiameter (blocks a n L) ≤ 2 * L :=
    Finset.sup_le fun Q hQ => Finset.sup_le fun x hx => Finset.sup_le fun y hy => hdist Q hQ x hx y hy
  have h2L : 2 * (L : ℝ) ≤ 4 * J ^ (0.6 : ℝ) := by linarith
  refine ⟨blocks a n L, fun Q hQ => ?_, ?_, fun Q hQ => ⟨isBox_blocks hL hLn Q hQ, fun x hx y hy => ?_⟩⟩
  · obtain ⟨lo, hi, hle, e, hs⟩ := block_sides hL hLn Q hQ
    refine ⟨lo, hi, hle, e, fun i => ?_⟩
    have := hs i
    linarith
  · have h : (M3.gridDiameter (blocks a n L) : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast hdiam
    exact h.trans h2L
  · have h : (supDist x y : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast hdist Q hQ x hx y hy
    linarith

end QD.Lib.M9BaseCore
