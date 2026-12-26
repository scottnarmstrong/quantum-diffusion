module

public import QD.Lib.BlockSum
public import QD.Lib.BlockNorm
public import QD.Lib.Walk
public import QD.Lib.SupDist
public import QD.Lib.M9RemovalBlocks
public import QD.Defs.M9.Replacement

/-!
# Lemma 14.18: block sums and tails of products

"The remaining products have range at most `J^{1+γ₄/20}`": we keep for an orbital matrix `Z` a bound `R` on every block row sum
`∑_y ‖Z_{xy}‖` and a bound `t` on the part beyond a radius `r`, `∑_{|x-y| > r} ‖Z_{xy}‖` (`RowSpread`), and the same for the
columns (`Spread`, through `Zᴴ`). A product adds the radii: if `|x - y| > r₁ + r₂` then `|x - u| > r₁` or `|u - y| > r₂`.
-/

@[expose] public section

open Finset
open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M9Tails

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The block row sums of `Z` are at most `R`, and those beyond the distance `r` at most `t`. -/
def RowSpread (R r t : ℝ) (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  ∀ x : Λ, ∑ y, ‖block Z x y‖ ≤ R ∧ ∑ y ∈ univ.filter (fun y : Λ => r < (supDist x.1 y.1 : ℝ)), ‖block Z x y‖ ≤ t

/-- `RowSpread` for the rows and for the columns. -/
def Spread (R r t : ℝ) (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  RowSpread R r t Z ∧ RowSpread R r t Zᴴ

namespace RowSpread

variable {R r t R' r' t' : ℝ} {Z Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}

lemma mono (h : RowSpread R r t Z) (hR : R ≤ R') (hr : r ≤ r') (ht : t ≤ t') : RowSpread R' r' t' Z := fun x => by
  refine ⟨(h x).1.trans hR, le_trans ?_ ((h x).2.trans ht)⟩
  refine sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun _ _ _ => norm_nonneg _
  simp only [mem_filter, mem_univ, true_and] at hy ⊢
  linarith

/-- **Products add the radii.** -/
lemma mul (hZ : RowSpread R r t Z) (hY : RowSpread R' r' t' Y) :
    RowSpread (R * R') (r + r') (t * R' + R * t') (Z * Y) := by
  intro x
  have hb : ∀ y, ‖block (Z * Y) x y‖ ≤ ∑ u, ‖block Z x u‖ * ‖block Y u y‖ := fun y => by
    rw [QD.Lib.BlockSum.block_mul]
    exact (norm_sum_le _ _).trans (sum_le_sum fun u _ => norm_mul_le _ _)
  have hR0 : 0 ≤ R' := (sum_nonneg fun _ _ => norm_nonneg _).trans (hY x).1
  constructor
  · calc ∑ y, ‖block (Z * Y) x y‖ ≤ ∑ y, ∑ u, ‖block Z x u‖ * ‖block Y u y‖ := sum_le_sum fun y _ => hb y
      _ = ∑ u, ‖block Z x u‖ * ∑ y, ‖block Y u y‖ := by rw [sum_comm]; simp_rw [mul_sum]
      _ ≤ ∑ u, ‖block Z x u‖ * R' := sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hY u).1 (norm_nonneg _)
      _ = (∑ u, ‖block Z x u‖) * R' := by rw [sum_mul]
      _ ≤ R * R' := mul_le_mul_of_nonneg_right (hZ x).1 hR0
  · set F := univ.filter fun y : Λ => r + r' < (supDist x.1 y.1 : ℝ)
    set Fu := univ.filter fun u : Λ => r < (supDist x.1 u.1 : ℝ)
    have hsplit : ∀ u : Λ, ∀ y ∈ F, ‖block Z x u‖ * ‖block Y u y‖ ≤
        (if u ∈ Fu then ‖block Z x u‖ * ‖block Y u y‖ else 0) +
          (if r' < (supDist u.1 y.1 : ℝ) then ‖block Z x u‖ * ‖block Y u y‖ else 0) := by
      intro u y hy
      have h0 : 0 ≤ ‖block Z x u‖ * ‖block Y u y‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
      simp only [F, mem_filter, mem_univ, true_and] at hy
      have htri : (supDist x.1 y.1 : ℝ) ≤ supDist x.1 u.1 + supDist u.1 y.1 := by
        exact_mod_cast QD.Lib.Walk.supDist_triangle x.1 u.1 y.1
      by_cases hu : u ∈ Fu
      · simp only [hu, ↓reduceIte]
        split_ifs <;> linarith
      · have hu' : ¬ r < (supDist x.1 u.1 : ℝ) := by simpa [Fu] using hu
        have : r' < (supDist u.1 y.1 : ℝ) := by push Not at hu'; linarith
        simp [hu, this]
    calc ∑ y ∈ F, ‖block (Z * Y) x y‖ ≤ ∑ y ∈ F, ∑ u, ‖block Z x u‖ * ‖block Y u y‖ := sum_le_sum fun y _ => hb y
      _ ≤ ∑ y ∈ F, ∑ u, ((if u ∈ Fu then ‖block Z x u‖ * ‖block Y u y‖ else 0) +
            (if r' < (supDist u.1 y.1 : ℝ) then ‖block Z x u‖ * ‖block Y u y‖ else 0)) :=
          sum_le_sum fun y hy => sum_le_sum fun u _ => hsplit u y hy
      _ ≤ ∑ y, ∑ u, ((if u ∈ Fu then ‖block Z x u‖ * ‖block Y u y‖ else 0) +
            (if r' < (supDist u.1 y.1 : ℝ) then ‖block Z x u‖ * ‖block Y u y‖ else 0)) := by
          refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => sum_nonneg fun u _ => ?_
          exact add_nonneg (by split_ifs <;> positivity) (by split_ifs <;> positivity)
      _ = ∑ u, ∑ y, ((if u ∈ Fu then ‖block Z x u‖ * ‖block Y u y‖ else 0) +
            (if r' < (supDist u.1 y.1 : ℝ) then ‖block Z x u‖ * ‖block Y u y‖ else 0)) := sum_comm
      _ = ∑ u ∈ Fu, ‖block Z x u‖ * ∑ y, ‖block Y u y‖ +
            ∑ u, ‖block Z x u‖ * ∑ y ∈ univ.filter (fun y : Λ => r' < (supDist u.1 y.1 : ℝ)), ‖block Y u y‖ := by
          simp only [sum_add_distrib]
          congr 1
          · have hu : ∀ u : Λ, (∑ y, if u ∈ Fu then ‖block Z x u‖ * ‖block Y u y‖ else 0) =
                if u ∈ Fu then ‖block Z x u‖ * ∑ y, ‖block Y u y‖ else 0 := fun u => by
              split_ifs <;> simp [mul_sum]
            rw [sum_congr rfl fun u _ => hu u, sum_ite_mem, univ_inter]
          · refine sum_congr rfl fun u _ => ?_
            rw [mul_sum, sum_filter]
      _ ≤ ∑ u ∈ Fu, ‖block Z x u‖ * R' + ∑ u, ‖block Z x u‖ * t' := by
          gcongr with u hu u hu
          · exact (hY u).1
          · exact (hY u).2
      _ = (∑ u ∈ Fu, ‖block Z x u‖) * R' + (∑ u, ‖block Z x u‖) * t' := by rw [sum_mul, sum_mul]
      _ ≤ t * R' + R * t' := by
          have ht0 : 0 ≤ t' := (sum_nonneg fun _ _ => norm_nonneg _).trans (hY x).2
          exact add_le_add (mul_le_mul_of_nonneg_right (hZ x).2 hR0) (mul_le_mul_of_nonneg_right (hZ x).1 ht0)

lemma add (hZ : RowSpread R r t Z) (hY : RowSpread R' r t' Y) : RowSpread (R + R') r (t + t') (Z + Y) := fun x => by
  have hb : ∀ y, ‖block (Z + Y) x y‖ ≤ ‖block Z x y‖ + ‖block Y x y‖ := fun y => by
    rw [QD.Lib.M9RemovalBlocks.block_add]
    exact norm_add_le _ _
  constructor
  · exact (sum_le_sum fun y _ => hb y).trans (by rw [sum_add_distrib]; exact add_le_add (hZ x).1 (hY x).1)
  · exact (sum_le_sum fun y _ => hb y).trans (by rw [sum_add_distrib]; exact add_le_add (hZ x).2 (hY x).2)

lemma neg (hZ : RowSpread R r t Z) : RowSpread R r t (-Z) := fun x => by
  have hb : ∀ y, ‖block (-Z) x y‖ = ‖block Z x y‖ := fun y => by
    rw [show block (-Z) x y = -block Z x y from rfl, norm_neg]
  simp only [hb]
  exact hZ x

lemma zero (r : ℝ) : RowSpread 0 r 0 (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) := fun x => by
  have hb : ∀ y, block (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) x y = 0 := fun y => rfl
  simp [hb]

lemma sum {ι : Type*} (s : Finset ι) {Zs : ι → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {Rs ts : ι → ℝ}
    (h : ∀ i ∈ s, RowSpread (Rs i) r (ts i) (Zs i)) : RowSpread (∑ i ∈ s, Rs i) r (∑ i ∈ s, ts i) (∑ i ∈ s, Zs i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero r
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun i hi => h i (mem_insert_of_mem hi))

/-- Entrywise bounds: every block at most `b`, and those beyond `r` at most `ε`. -/
lemma of_bounds {b ε : ℝ} (hb : ∀ x y : Λ, ‖block Z x y‖ ≤ b)
    (hε : ∀ x y : Λ, r < (supDist x.1 y.1 : ℝ) → ‖block Z x y‖ ≤ ε) (hε0 : 0 ≤ ε) :
    RowSpread (Λ.card * b) r (Λ.card * ε) Z := fun x => by
  constructor
  · calc ∑ y, ‖block Z x y‖ ≤ ∑ _y : Λ, b := sum_le_sum fun y _ => hb x y
      _ = Λ.card * b := by rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
  · calc ∑ y ∈ univ.filter (fun y : Λ => r < (supDist x.1 y.1 : ℝ)), ‖block Z x y‖
        ≤ ∑ y ∈ univ.filter (fun y : Λ => r < (supDist x.1 y.1 : ℝ)), ε :=
          sum_le_sum fun y hy => hε x y (mem_filter.1 hy).2
      _ ≤ ∑ _y : Λ, ε := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => hε0
      _ = Λ.card * ε := by rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]

/-- A matrix of operator norm at most `b`. -/
lemma of_norm {b : ℝ} (hZ : ‖Z‖ ≤ b) (r : ℝ) : RowSpread (Λ.card * b) r (Λ.card * b) Z :=
  of_bounds (fun x y => (QD.Lib.norm_block_le Z x y).trans hZ) (fun x y _ => (QD.Lib.norm_block_le Z x y).trans hZ)
    ((norm_nonneg _).trans hZ)

end RowSpread

lemma block_one_eq (x y : Λ) :
    block (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) x y = if x = y then 1 else 0 := by
  ext a b
  by_cases h : x = y
  · subst h
    simp [block, Matrix.one_apply]
  · simp [block, h]

lemma norm_one_block_le : ‖(1 : Matrix (Fin M) (Fin M) ℂ)‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos M with h | h
  · subst h
    simp [Subsingleton.elim (1 : Matrix (Fin 0) (Fin 0) ℂ) 0]
  · have : Nonempty (Fin M) := ⟨⟨0, h⟩⟩
    exact norm_one.le

/-- The identity has block row sums at most one and nothing beyond the distance `0`. -/
lemma rowSpread_one : RowSpread 1 0 0 (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) := fun x => by
  constructor
  · rw [sum_eq_single x (fun y _ hy => by rw [block_one_eq]; simp [Ne.symm hy]) (by simp)]
    rw [block_one_eq]
    simpa using norm_one_block_le
  · refine (sum_eq_zero fun y hy => ?_).le
    have hxy : x ≠ y := by
      rintro rfl
      simp [QD.Lib.Walk.supDist_self] at hy
    rw [block_one_eq]
    simp [hxy]

/-- Powers: `Z^k` has row sums at most `R^k`, radius `k r` and tails at most `k R^k t` (for `R ≥ 1`). -/
lemma RowSpread.pow {R r t : ℝ} {Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (h : RowSpread R r t Z) (hR : 1 ≤ R) (ht : 0 ≤ t)
    (k : ℕ) : RowSpread (R ^ k) (k * r) (k * R ^ k * t) (Z ^ k) := by
  induction k with
  | zero => simpa using rowSpread_one
  | succ k ih =>
    rw [pow_succ]
    refine (ih.mul h).mono le_rfl (le_of_eq (by push_cast; ring)) ?_
    have hRk : R ^ k ≤ R ^ (k + 1) := pow_le_pow_right₀ hR (Nat.le_succ k)
    have h0 : 0 ≤ (k : ℝ) * R ^ (k + 1) * t := by positivity
    calc (k : ℝ) * R ^ k * t * R + R ^ k * t = k * R ^ (k + 1) * t + R ^ k * t := by ring
      _ ≤ k * R ^ (k + 1) * t + R ^ (k + 1) * t := by gcongr
      _ = ((k + 1 : ℕ) : ℝ) * R ^ (k + 1) * t := by push_cast; ring

/-- A site diagonal with entries at most `b`. -/
lemma rowSpread_orbDiag {d : Λ → ℂ} {b : ℝ} (hd : ∀ u, ‖d u‖ ≤ b) (hb : 0 ≤ b) :
    RowSpread b 0 0 (orbDiag (M := M) d) := by
  intro x
  have hblk : ∀ y, block (orbDiag (M := M) d) x y = d x • block (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) x y := fun y => by
    ext a c
    simp [block, orbDiag, Matrix.diagonal_apply, Matrix.one_apply, Prod.ext_iff]
  have := rowSpread_one (Λ := Λ) (M := M) x
  simp only [hblk, norm_smul] at this ⊢
  constructor
  · rw [← mul_sum]
    calc ‖d x‖ * ∑ y, ‖block (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) x y‖ ≤ b * 1 :=
          mul_le_mul (hd x) this.1 (sum_nonneg fun _ _ => norm_nonneg _) hb
      _ = b := mul_one b
  · rw [← mul_sum]
    have h0 := this.2
    have h1 : ∑ y ∈ univ.filter (fun y : Λ => (0 : ℝ) < (supDist x.1 y.1 : ℝ)),
        ‖block (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) x y‖ = 0 :=
      le_antisymm h0 (sum_nonneg fun _ _ => norm_nonneg _)
    rw [h1, mul_zero]

namespace Spread

variable {R r t R' r' t' : ℝ} {Z Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}

lemma mono (h : Spread R r t Z) (hR : R ≤ R') (hr : r ≤ r') (ht : t ≤ t') : Spread R' r' t' Z :=
  ⟨h.1.mono hR hr ht, h.2.mono hR hr ht⟩

lemma mul (hZ : Spread R r t Z) (hY : Spread R' r' t' Y) : Spread (R * R') (r + r') (t * R' + R * t') (Z * Y) := by
  refine ⟨hZ.1.mul hY.1, ?_⟩
  rw [Matrix.conjTranspose_mul]
  exact (hY.2.mul hZ.2).mono (by rw [mul_comm]) (by rw [add_comm]) (by linarith [mul_comm t' R, mul_comm R' t])

lemma add (hZ : Spread R r t Z) (hY : Spread R' r t' Y) : Spread (R + R') r (t + t') (Z + Y) := by
  refine ⟨hZ.1.add hY.1, ?_⟩
  rw [Matrix.conjTranspose_add]
  exact hZ.2.add hY.2

lemma neg (hZ : Spread R r t Z) : Spread R r t (-Z) := by
  refine ⟨hZ.1.neg, ?_⟩
  rw [Matrix.conjTranspose_neg]
  exact hZ.2.neg

lemma sub (hZ : Spread R r t Z) (hY : Spread R' r t' Y) : Spread (R + R') r (t + t') (Z - Y) := by
  rw [sub_eq_add_neg]
  exact hZ.add hY.neg

lemma sum {ι : Type*} (s : Finset ι) {Zs : ι → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {Rs ts : ι → ℝ}
    (h : ∀ i ∈ s, Spread (Rs i) r (ts i) (Zs i)) : Spread (∑ i ∈ s, Rs i) r (∑ i ∈ s, ts i) (∑ i ∈ s, Zs i) := by
  refine ⟨RowSpread.sum s fun i hi => (h i hi).1, ?_⟩
  rw [Matrix.conjTranspose_sum]
  exact RowSpread.sum s fun i hi => (h i hi).2

lemma pow (h : Spread R r t Z) (hR : 1 ≤ R) (ht : 0 ≤ t) (k : ℕ) : Spread (R ^ k) (k * r) (k * R ^ k * t) (Z ^ k) := by
  refine ⟨h.1.pow hR ht k, ?_⟩
  rw [Matrix.conjTranspose_pow]
  exact h.2.pow hR ht k

/-- Entrywise bounds. -/
lemma of_bounds {b ε : ℝ} (hb : ∀ x y : Λ, ‖block Z x y‖ ≤ b)
    (hε : ∀ x y : Λ, r < (supDist x.1 y.1 : ℝ) → ‖block Z x y‖ ≤ ε) (hε0 : 0 ≤ ε) :
    Spread (Λ.card * b) r (Λ.card * ε) Z := by
  refine ⟨RowSpread.of_bounds hb hε hε0, RowSpread.of_bounds (fun x y => ?_) (fun x y hxy => ?_) hε0⟩
  · rw [QD.Lib.M9RemovalBlocks.norm_block_conjTranspose]
    exact hb y x
  · rw [QD.Lib.M9RemovalBlocks.norm_block_conjTranspose]
    exact hε y x (by rwa [QD.Lib.SupDist.supDist_comm])

/-- A matrix of operator norm at most `b`. -/
lemma of_norm {b : ℝ} (hZ : ‖Z‖ ≤ b) (r : ℝ) : Spread (Λ.card * b) r (Λ.card * b) Z := by
  refine ⟨RowSpread.of_norm hZ r, RowSpread.of_norm ?_ r⟩
  rwa [Matrix.l2_opNorm_conjTranspose]

/-- A site diagonal. -/
lemma orbDiag {d : Λ → ℂ} {b : ℝ} (hd : ∀ u, ‖d u‖ ≤ b) (hb : 0 ≤ b) : Spread b 0 0 (orbDiag (M := M) d) := by
  refine ⟨rowSpread_orbDiag hd hb, ?_⟩
  have e : (QD.orbDiag (M := M) d)ᴴ = QD.orbDiag (M := M) (fun u => star (d u)) := by
    rw [QD.orbDiag, Matrix.diagonal_conjTranspose]
    rfl
  rw [e]
  exact rowSpread_orbDiag (fun u => by rw [norm_star]; exact hd u) hb

/-- **The tails** of `QD.BlockTailsAtMost`. -/
lemma blockTails (h : Spread R r t Z) (ht : 0 ≤ t) : BlockTailsAtMost r t Z := by
  constructor
  · refine Real.iSup_le (fun x => ?_) ht
    exact (h.1 x).2
  · refine Real.iSup_le (fun y => ?_) ht
    have := (h.2 y).2
    refine le_trans (le_of_eq ?_) this
    refine sum_congr ?_ fun x _ => ?_
    · ext x
      simp [QD.Lib.SupDist.supDist_comm]
    · change ‖block Z x y‖ = ‖block Zᴴ y x‖
      rw [QD.Lib.M9RemovalBlocks.norm_block_conjTranspose]

end Spread

end QD.M9Tails
