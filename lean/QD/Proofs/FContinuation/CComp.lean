module

public import QD.Lib.Walk
public import QD.Lib.Shells
public import QD.Lib.RootSites
public import QD.Lib.SupDist
public import QD.Proofs.FContinuation.CCutoff
public import QD.Proofs.FContinuation.CSchur

/-!
# Proposition 11.5, part (c): the complementary part of the displaced noise

Source: ("For the complementary part fix `x` and sum first over the roots within `n''/100` of both `x`
and `y`. ... Since `|x - y|_∞ > n'`, one index is farther than `n'/100` from the root. ... For all other roots the bound
`(n + M)^{-2000}` absorbs the full volume, the directions and the factor `n^{200}`. The column estimate is identical. Schur's test
on the matrix of Euclidean norms over directions bounds both concatenations").

Given the localization of Lemma 11.3 for a family of noise coefficients (entries at most `ε₁` when an index is farther
than `n₁` from the root, at most `ε₂` beyond `n₂`), the complementary part of the displacement, nonzero only at distance `> r ≥ 2n₁`,
has entries at most `K_χ (2n₂/h)^{200} ε₁` when both indices are within `n₂` of the root and `K_χ (L/h)^{200} ε₂` otherwise
(`L` the diameter of `Λ`); summing over the directions (at most `3M²` per root, `4` roots per site) and over the sites within `n₂`
gives the bound of `familyVariance` (`comp_family_bound`).
-/

@[expose] public section

open Finset
open scoped Matrix Matrix.Norms.L2Operator

namespace QD.FContinuation

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- Every root carries at most `3M²` directions. -/
lemma sum_dir_le (G : Root Λ → ℝ) (hG : ∀ r, 0 ≤ G r) :
    ∑ ι : CubeDirection Λ M, G ι.root ≤ 3 * M ^ 2 * ∑ r, G r := by
  classical
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hs : ∑ p : Λ × Fin M, G (CubeDirection.root (M := M) (.inl p)) = M * ∑ x : Λ, G (.inl x) := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [CubeDirection.root]
  have ho : ∑ q : SiteOffIndex Λ M × Bool, G (CubeDirection.root (M := M) (.inr (.inl q))) ≤
      2 * M ^ 2 * ∑ x : Λ, G (.inl x) := by
    have e : ∀ q : SiteOffIndex Λ M × Bool, G (CubeDirection.root (M := M) (.inr (.inl q))) = G (.inl q.1.1.1) :=
      fun q => rfl
    simp only [e]
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]
    rw [← Finset.mul_sum]
    have h1 : ∑ p : SiteOffIndex Λ M, G (.inl p.1.1) ≤ ∑ p : Λ × Fin M × Fin M, G (.inl p.1) := by
      rw [← Finset.sum_subtype (Finset.univ.filter fun p : Λ × Fin M × Fin M => p.2.1 < p.2.2)
        (fun p => by simp) (fun p : Λ × Fin M × Fin M => G (.inl p.1))]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p _ _ => hG _
    have h2 : ∑ p : Λ × Fin M × Fin M, G (.inl p.1) = M ^ 2 * ∑ x : Λ, G (.inl x) := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    push_cast
    linarith
  have hb : ∑ q : BondIndex Λ × Fin M × Fin M × Bool, G (CubeDirection.root (M := M) (.inr (.inr q))) =
      2 * M ^ 2 * ∑ b : BondIndex Λ, G (.inr b) := by
    have e : ∀ q : BondIndex Λ × Fin M × Fin M × Bool, G (CubeDirection.root (M := M) (.inr (.inr q))) = G (.inr q.1) :=
      fun q => rfl
    simp only [e]
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      nsmul_eq_mul]
    push_cast
    ring
  have hS0 : 0 ≤ ∑ x : Λ, G (.inl x) := Finset.sum_nonneg fun _ _ => hG _
  have hB0 : 0 ≤ ∑ b : BondIndex Λ, G (.inr b) := Finset.sum_nonneg fun _ _ => hG _
  have hM : (M : ℝ) ≤ M ^ 2 := by
    rcases Nat.eq_zero_or_pos M with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ M := by exact_mod_cast h
      nlinarith
  nlinarith

/-- The sites within `ℓ^∞` distance `k` of a site are at most `(2k + 1)³`. -/
lemma sum_near_le (x : Fin 3 → ℤ) (k : ℕ) :
    ∑ u : Λ, (if supDist u.1 x ≤ k then (1 : ℝ) else 0) ≤ (2 * k + 1) ^ 3 := by
  classical
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  have h := QD.Lib.Shells.card_box_radius x k
  have hle : #(Finset.univ.filter fun u : Λ => supDist u.1 x ≤ k) ≤
      #(box (x - fun _ => (k : ℤ)) (x + fun _ => (k : ℤ))) := by
    refine Finset.card_le_card_of_injOn (fun u => u.1) (fun u hu => ?_) fun u _ v _ e => Subtype.ext e
    exact (QD.Lib.Shells.mem_box_radius _ _ _).2 (Finset.mem_filter.1 hu).2
  rw [h] at hle
  exact_mod_cast hle

lemma card_dir_le : (Fintype.card (CubeDirection Λ M) : ℝ) ≤ 12 * M ^ 2 * Λ.card := by
  have h := sum_dir_le (Λ := Λ) (M := M) (fun _ => 1) fun _ => zero_le_one
  have h2 := QD.Lib.RootSites.sum_root_site_le (Λ := Λ) (fun _ => 1) fun _ => zero_le_one
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Fintype.card_coe] at h h2
  nlinarith [sq_nonneg (M : ℝ)]

/-- The directions whose root is within `k` of `x` are at most `12 M² (2k + 1)³`. -/
lemma sum_dir_near_le (x : Fin 3 → ℤ) (k : ℕ) :
    ∑ ι : CubeDirection Λ M, (if supDist (Root.site ι.root).1 x ≤ k then (1 : ℝ) else 0) ≤
      12 * M ^ 2 * (2 * k + 1) ^ 3 := by
  have h := sum_dir_le (Λ := Λ) (M := M) (fun r => if supDist (Root.site r).1 x ≤ k then (1 : ℝ) else 0)
    fun _ => by split_ifs <;> norm_num
  have h2 := QD.Lib.RootSites.sum_root_site_le (Λ := Λ) (fun u => if supDist u.1 x ≤ k then (1 : ℝ) else 0)
    fun _ => by split_ifs <;> norm_num
  have h3 := sum_near_le (Λ := Λ) x k
  have hM : (0 : ℝ) ≤ 3 * M ^ 2 := by positivity
  calc _ ≤ 3 * M ^ 2 * ∑ r : Root Λ, (if supDist (Root.site r).1 x ≤ k then (1 : ℝ) else 0) := h
    _ ≤ 3 * M ^ 2 * (4 * ∑ u : Λ, (if supDist u.1 x ≤ k then (1 : ℝ) else 0)) :=
        mul_le_mul_of_nonneg_left h2 hM
    _ ≤ 3 * M ^ 2 * (4 * (2 * k + 1) ^ 3) := by gcongr
    _ = 12 * M ^ 2 * (2 * k + 1) ^ 3 := by ring

lemma natAbs_le_supDist (x y : Fin 3 → ℤ) (i : Fin 3) : |((x - y) i : ℝ)| ≤ supDist x y := by
  have h : (x i - y i).natAbs ≤ supDist x y :=
    Finset.le_sup (f := fun i => (x i - y i).natAbs) (Finset.mem_univ i)
  rw [Pi.sub_apply, ← Int.cast_abs, Int.abs_eq_natAbs]
  exact_mod_cast h

/-- The bound of one entry of the complementary part. -/
noncomputable def compBound (Kχ n₂ ε₁ ε₂ L h : ℝ) (k : ℕ) (s x y : Λ) : ℝ :=
  Kχ * (if supDist x.1 s.1 ≤ k ∧ supDist y.1 s.1 ≤ k then (2 * n₂ / h) ^ 200 * ε₁ else (L / h) ^ 200 * ε₂)

/-- **An entry of the complementary part.** -/
lemma comp_entry_le {χ : (Fin 3 → ℝ) → ℝ} (hχ1 : ∀ v, ‖v‖ ≤ 1 → χ v = 1) {Kχ : ℝ} (hK : ∀ v, |1 - χ v| ≤ Kχ)
    {r h n₁ n₂ ε₁ ε₂ L : ℝ} (hh : 0 < h) (hr0 : 0 < r) (hr : 2 * n₁ ≤ r) (hn₂ : 0 ≤ n₂) (hε₁ : 0 ≤ ε₁)
    (hL : ∀ x y : Λ, (supDist x.1 y.1 : ℝ) ≤ L) (i : Fin 3) (Z : Matrix Λ Λ ℂ) (s : Λ)
    (hloc : ∀ x y : Λ,
      ((n₁ < (supDist x.1 s.1 : ℝ) ∨ n₁ < (supDist y.1 s.1 : ℝ)) → ‖Z x y‖ ≤ ε₁) ∧
      ((n₂ < (supDist x.1 s.1 : ℝ) ∨ n₂ < (supDist y.1 s.1 : ℝ)) → ‖Z x y‖ ≤ ε₂)) (x y : Λ) :
    ‖compPart χ r h i Z x y‖ ≤ compBound Kχ n₂ ε₁ ε₂ L h ⌊n₂⌋₊ s x y := by
  have hK0 : 0 ≤ Kχ := (abs_nonneg _).trans (hK 0)
  have hd := natAbs_le_supDist x.1 y.1 i
  have hent : ‖compPart χ r h i Z x y‖ =
      |1 - χ (fun j => ((x.1 - y.1) j : ℝ) / r)| * |(((x.1 - y.1) i : ℤ) : ℝ) / h| ^ 200 * ‖Z x y‖ := by
    simp only [compPart, Matrix.of_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_pow]
  have hdiv : ∀ D : ℝ, (supDist x.1 y.1 : ℝ) ≤ D → |(((x.1 - y.1) i : ℤ) : ℝ) / h| ^ 200 ≤ (D / h) ^ 200 := by
    intro D hD
    rw [abs_div, abs_of_pos hh]
    exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (hd.trans hD) hh.le) 200
  unfold compBound
  split_ifs with hnear
  · by_cases hxy : (supDist x.1 y.1 : ℝ) ≤ r
    · have h1 : χ (fun j => ((x.1 - y.1) j : ℝ) / r) = 1 := by
        refine hχ1 _ ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_)
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hr0, div_le_one hr0]
        exact (natAbs_le_supDist x.1 y.1 j).trans hxy
      rw [hent, h1, sub_self, abs_zero, zero_mul, zero_mul]
      positivity
    · have hfar : n₁ < (supDist x.1 s.1 : ℝ) ∨ n₁ < (supDist y.1 s.1 : ℝ) := by
        by_contra hc
        push Not at hc
        have ht : (supDist x.1 y.1 : ℝ) ≤ supDist x.1 s.1 + supDist y.1 s.1 := by
          have := QD.Lib.Walk.supDist_triangle x.1 s.1 y.1
          rw [QD.Lib.SupDist.supDist_comm s.1 y.1] at this
          exact_mod_cast this
        linarith
      have hk : (supDist x.1 y.1 : ℝ) ≤ 2 * n₂ := by
        have ht := QD.Lib.Walk.supDist_triangle x.1 s.1 y.1
        rw [QD.Lib.SupDist.supDist_comm s.1 y.1] at ht
        have h1 : ((⌊n₂⌋₊ : ℕ) : ℝ) ≤ n₂ := Nat.floor_le hn₂
        have h2 : (supDist x.1 y.1 : ℝ) ≤ supDist x.1 s.1 + supDist y.1 s.1 := by exact_mod_cast ht
        have h3 : (supDist x.1 s.1 : ℝ) ≤ ⌊n₂⌋₊ := by exact_mod_cast hnear.1
        have h4 : (supDist y.1 s.1 : ℝ) ≤ ⌊n₂⌋₊ := by exact_mod_cast hnear.2
        linarith
      rw [hent]
      calc _ ≤ Kχ * (2 * n₂ / h) ^ 200 * ε₁ :=
            mul_le_mul (mul_le_mul (hK _) (hdiv _ hk) (by positivity) hK0) ((hloc x y).1 hfar) (norm_nonneg _)
              (by positivity)
        _ = _ := by ring
  · have hfar : n₂ < (supDist x.1 s.1 : ℝ) ∨ n₂ < (supDist y.1 s.1 : ℝ) := by
      rcases not_and_or.1 hnear with h1 | h1
      · exact Or.inl ((Nat.floor_lt hn₂).1 (not_le.1 h1))
      · exact Or.inr ((Nat.floor_lt hn₂).1 (not_le.1 h1))
    rw [hent]
    have hL0 : 0 ≤ L := (Nat.cast_nonneg _).trans (hL x y)
    calc _ ≤ Kχ * (L / h) ^ 200 * ε₂ :=
          mul_le_mul (mul_le_mul (hK _) (hdiv _ (hL x y)) (by positivity) hK0) ((hloc x y).2 hfar) (norm_nonneg _)
            (by positivity)
      _ = _ := by ring

/-- One row of the bounds: `∑_y e ≤ K_χ (a₁ (2k + 1)³ + a₂ |Λ|)`. -/
lemma sum_compBound_one {Kχ n₂ ε₁ ε₂ L h : ℝ} (hK0 : 0 ≤ Kχ) (ha₁ : 0 ≤ (2 * n₂ / h) ^ 200 * ε₁)
    (ha₂ : 0 ≤ (L / h) ^ 200 * ε₂) (k : ℕ) (s x : Λ) :
    ∑ y : Λ, compBound Kχ n₂ ε₁ ε₂ L h k s x y ≤
      Kχ * ((2 * n₂ / h) ^ 200 * ε₁ * (2 * k + 1) ^ 3 + (L / h) ^ 200 * ε₂ * Λ.card) := by
  unfold compBound
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hK0
  have hpt : ∀ y : Λ, (if supDist x.1 s.1 ≤ k ∧ supDist y.1 s.1 ≤ k then (2 * n₂ / h) ^ 200 * ε₁
      else (L / h) ^ 200 * ε₂) ≤
      (2 * n₂ / h) ^ 200 * ε₁ * (if supDist y.1 s.1 ≤ k then (1 : ℝ) else 0) + (L / h) ^ 200 * ε₂ := by
    intro y
    split_ifs with h1 h2 <;> linarith
  refine (Finset.sum_le_sum fun y _ => hpt y).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  have := sum_near_le (Λ := Λ) s.1 k
  nlinarith

/-- All rows over the directions: `∑_ι ∑_y e ≤ K_χ (12 M² a₁ (2k + 1)⁶ + 12 M² a₂ |Λ|²)`. -/
lemma sum_compBound_all {Kχ n₂ ε₁ ε₂ L h : ℝ} (hK0 : 0 ≤ Kχ) (ha₁ : 0 ≤ (2 * n₂ / h) ^ 200 * ε₁)
    (ha₂ : 0 ≤ (L / h) ^ 200 * ε₂) (k : ℕ) (x : Λ) :
    ∑ ι : CubeDirection Λ M, ∑ y : Λ, compBound Kχ n₂ ε₁ ε₂ L h k (Root.site ι.root) x y ≤
      Kχ * (12 * M ^ 2 * ((2 * n₂ / h) ^ 200 * ε₁) * (2 * k + 1) ^ 6 +
        12 * M ^ 2 * ((L / h) ^ 200 * ε₂) * Λ.card ^ 2) := by
  set a₁ := (2 * n₂ / h) ^ 200 * ε₁
  set a₂ := (L / h) ^ 200 * ε₂
  have hpt : ∀ ι : CubeDirection Λ M, ∑ y : Λ, compBound Kχ n₂ ε₁ ε₂ L h k (Root.site ι.root) x y ≤
      Kχ * (a₁ * (2 * k + 1) ^ 3 * (if supDist (Root.site ι.root).1 x.1 ≤ k then (1 : ℝ) else 0) + a₂ * Λ.card) := by
    intro ι
    by_cases hx : supDist x.1 (Root.site ι.root).1 ≤ k
    · have hx' : supDist (Root.site ι.root).1 x.1 ≤ k := by rwa [QD.Lib.SupDist.supDist_comm]
      simp only [hx', ↓reduceIte, mul_one]
      exact sum_compBound_one hK0 ha₁ ha₂ k _ x
    · have hx' : ¬ supDist (Root.site ι.root).1 x.1 ≤ k := by rwa [QD.Lib.SupDist.supDist_comm]
      simp only [hx', ↓reduceIte, mul_zero, zero_add]
      unfold compBound
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (le_of_eq ?_) hK0
      have hc : ∀ y : Λ, ¬ (supDist x.1 (Root.site ι.root).1 ≤ k ∧ supDist y.1 (Root.site ι.root).1 ≤ k) :=
        fun y h => hx h.1
      simp only [hc, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      ring
  refine (Finset.sum_le_sum fun ι _ => hpt ι).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hK0
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h1 := sum_dir_near_le (Λ := Λ) (M := M) x.1 k
  have h2 := card_dir_le (Λ := Λ) (M := M)
  have hc : (0 : ℝ) ≤ Λ.card := Nat.cast_nonneg _
  have hk3 : (0 : ℝ) ≤ (2 * k + 1) ^ 3 := by positivity
  calc a₁ * (2 * k + 1) ^ 3 * ∑ ι : CubeDirection Λ M, (if supDist (Root.site ι.root).1 x.1 ≤ k then (1 : ℝ) else 0) +
        (Fintype.card (CubeDirection Λ M) : ℝ) * (a₂ * Λ.card)
      ≤ a₁ * (2 * k + 1) ^ 3 * (12 * M ^ 2 * (2 * k + 1) ^ 3) + 12 * M ^ 2 * Λ.card * (a₂ * Λ.card) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (mul_nonneg ha₁ hk3))
          (mul_le_mul_of_nonneg_right h2 (mul_nonneg ha₂ hc))
    _ = _ := by ring

/-- **The complementary part of a family**, by Schur's test. -/
theorem comp_family_bound {χ : (Fin 3 → ℝ) → ℝ} (hχ1 : ∀ v, ‖v‖ ≤ 1 → χ v = 1) {Kχ : ℝ}
    (hK : ∀ v, |1 - χ v| ≤ Kχ) {r h n₁ n₂ ε₁ ε₂ L : ℝ} (hh : 0 < h) (hr0 : 0 < r) (hr : 2 * n₁ ≤ r) (hn₂ : 0 ≤ n₂)
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (hL0 : 0 ≤ L) (hL : ∀ x y : Λ, (supDist x.1 y.1 : ℝ) ≤ L) (i : Fin 3)
    (N : CubeDirection Λ M → Matrix Λ Λ ℂ)
    (hloc : ∀ ι, ∀ x y : Λ,
      ((n₁ < (supDist x.1 (Root.site ι.root).1 : ℝ) ∨ n₁ < (supDist y.1 (Root.site ι.root).1 : ℝ)) →
        ‖N ι x y‖ ≤ ε₁) ∧
      ((n₂ < (supDist x.1 (Root.site ι.root).1 : ℝ) ∨ n₂ < (supDist y.1 (Root.site ι.root).1 : ℝ)) →
        ‖N ι x y‖ ≤ ε₂)) :
    familyVariance (fun ι => compPart χ r h i (N ι)) ≤
      (Kχ * (12 * M ^ 2 * ((2 * n₂ / h) ^ 200 * ε₁) * (2 * ⌊n₂⌋₊ + 1) ^ 6 +
        12 * M ^ 2 * ((L / h) ^ 200 * ε₂) * Λ.card ^ 2)) *
      (Kχ * ((2 * n₂ / h) ^ 200 * ε₁ * (2 * ⌊n₂⌋₊ + 1) ^ 3 + (L / h) ^ 200 * ε₂ * Λ.card)) := by
  classical
  have hK0 : 0 ≤ Kχ := (abs_nonneg _).trans (hK 0)
  have ha₁ : 0 ≤ (2 * n₂ / h) ^ 200 * ε₁ :=
    mul_nonneg (pow_nonneg (div_nonneg (by linarith) hh.le) _) hε₁
  have ha₂ : 0 ≤ (L / h) ^ 200 * ε₂ := mul_nonneg (pow_nonneg (div_nonneg hL0 hh.le) _) hε₂
  have hc : (0 : ℝ) ≤ Λ.card := Nat.cast_nonneg _
  have hk3 : (0 : ℝ) ≤ (2 * ⌊n₂⌋₊ + 1) ^ 3 := by positivity
  have hM2 : (0 : ℝ) ≤ 12 * M ^ 2 := by positivity
  set e : CubeDirection Λ M → Λ → Λ → ℝ := fun ι x y => compBound Kχ n₂ ε₁ ε₂ L h ⌊n₂⌋₊ (Root.site ι.root) x y
    with he_def
  have hsymm : ∀ ι x y, e ι x y = e ι y x := fun ι x y => by
    simp only [he_def, compBound, and_comm]
  have he : ∀ ι x y, ‖compPart χ r h i (N ι) x y‖ ≤ e ι x y := fun ι x y =>
    comp_entry_le hχ1 hK hh hr0 hr hn₂ hε₁ hL i (N ι) (Root.site ι.root) (hloc ι) x y
  have hRa := sum_compBound_all (M := M) hK0 ha₁ ha₂ ⌊n₂⌋₊ (Λ := Λ) (L := L) (ε₂ := ε₂)
  have hR1 : ∀ ι x, ∑ y, e ι x y ≤
      Kχ * ((2 * n₂ / h) ^ 200 * ε₁ * (2 * ⌊n₂⌋₊ + 1) ^ 3 + (L / h) ^ 200 * ε₂ * Λ.card) := fun ι x =>
    sum_compBound_one hK0 ha₁ ha₂ _ _ x
  have h0 : 0 ≤ Kχ * ((2 * n₂ / h) ^ 200 * ε₁ * (2 * ⌊n₂⌋₊ + 1) ^ 3 + (L / h) ^ 200 * ε₂ * Λ.card) :=
    mul_nonneg hK0 (add_nonneg (mul_nonneg ha₁ hk3) (mul_nonneg ha₂ hc))
  have h0' : 0 ≤ Kχ * (12 * M ^ 2 * ((2 * n₂ / h) ^ 200 * ε₁) * (2 * ⌊n₂⌋₊ + 1) ^ 6 +
      12 * M ^ 2 * ((L / h) ^ 200 * ε₂) * Λ.card ^ 2) :=
    mul_nonneg hK0 (add_nonneg (mul_nonneg (mul_nonneg hM2 ha₁) (by positivity))
      (mul_nonneg (mul_nonneg hM2 ha₂) (by positivity)))
  have h := familyVariance_le_of_entries (fun ι => compPart χ r h i (N ι)) e he hRa
    (fun y => by simpa only [hsymm _ _ y] using hRa y) hR1 (fun ι y => by simpa only [hsymm ι _ y] using hR1 ι y)
    h0 h0 h0' h0'
  rwa [max_self] at h

end QD.FContinuation
