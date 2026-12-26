module

public import QD.Defs.M2.Directions
public import QD.Lib.Shells
public import QD.Lib.Approx

/-!
# Lemma 10.7, Steps 2–4 (generic): the box geometry

"Partition `Λ` into boxes of side about `h₀M^{0.002}` … the coefficients from a single group are supported, up to an error,
within distance `D` of its chosen site."

The cells of side `ℓ`: `cellKey ℓ x = ⌊x/ℓ⌋` coordinatewise, `Cell Λ ℓ` the cells meeting `Λ` (the box index `β` of
`horizon_run`), `rootCell ℓ r` the cell of the site of a root (the map `box`), `cellBox ℓ D k` the cell enlarged by `D` on each
side (the sets `U₁ = cellBox ℓ D₁`, `U₂ = cellBox ℓ D₂`), `cellAnchor ℓ b` a site of the cell (the anchor `o`). Facts: the
`D`-ball of every site of a cell lies in `cellBox ℓ D` (`mem_cellBox_of_near`, the `hgeo` of `midCut_le_of_near`), sides
`ℓ + 2D`, overlap `≤ (2(D/ℓ + 1) + 1)³`, `≤ (ℓ + 2D)³` sites, `≤ 4ℓ³` roots and `≤ 5M²·4ℓ³` directions per cell.
-/

@[expose] public section

open Finset

namespace QD.M6Relative

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The cell index `⌊x/ℓ⌋` of a site, coordinatewise. -/
def cellKey (ℓ : ℕ) (x : Fin 3 → ℤ) : Fin 3 → ℤ := fun i => x i / ℓ

/-- The cells of side `ℓ` meeting `Λ`. -/
abbrev Cell (Λ : Finset (Fin 3 → ℤ)) (ℓ : ℕ) : Type := {k // k ∈ Λ.image (cellKey ℓ)}

/-- The cell of a site of `Λ`. -/
def cellOf (ℓ : ℕ) (x : Λ) : Cell Λ ℓ := ⟨cellKey ℓ x.1, mem_image_of_mem _ x.2⟩

/-- The cell of the site of a root. -/
def rootCell (ℓ : ℕ) (r : Root Λ) : Cell Λ ℓ := cellOf ℓ r.site

/-- The cell `k` enlarged by `D` on each side. -/
def cellBox (ℓ D : ℕ) (k : Fin 3 → ℤ) : Finset (Fin 3 → ℤ) :=
  box (fun i => ℓ * k i - D) (fun i => ℓ * k i + ℓ - 1 + D)

/-- A site of `Λ` in the cell. -/
noncomputable def cellAnchor (ℓ : ℕ) (b : Cell Λ ℓ) : Λ :=
  ⟨(mem_image.1 b.2).choose, (mem_image.1 b.2).choose_spec.1⟩

lemma cellKey_cellAnchor (ℓ : ℕ) (b : Cell Λ ℓ) : cellKey ℓ (cellAnchor ℓ b).1 = b.1 :=
  (mem_image.1 b.2).choose_spec.2

/-- A coordinate lies in its cell: `ℓ⌊a/ℓ⌋ ≤ a ≤ ℓ⌊a/ℓ⌋ + ℓ - 1`. -/
lemma cell_coord {ℓ : ℕ} (hℓ : 0 < ℓ) (a : ℤ) : (ℓ : ℤ) * (a / ℓ) ≤ a ∧ a ≤ (ℓ : ℤ) * (a / ℓ) + ℓ - 1 := by
  have h1 := Int.emod_add_mul_ediv a ℓ
  have h2 := Int.emod_nonneg a (by exact_mod_cast hℓ.ne' : (ℓ : ℤ) ≠ 0)
  have h3 := Int.emod_lt_of_pos a (by exact_mod_cast hℓ : (0 : ℤ) < ℓ)
  generalize (ℓ : ℤ) * (a / ℓ) = c at h1 ⊢
  omega

/-- The `D`-ball of a site of a cell lies in the enlarged cell. -/
lemma mem_cellBox_of_near {ℓ : ℕ} (hℓ : 0 < ℓ) (D : ℕ) {x y : Fin 3 → ℤ} (h : supDist y x ≤ D) :
    y ∈ cellBox ℓ D (cellKey ℓ x) := by
  rw [← Lib.Shells.mem_box_radius] at h
  simp only [box, mem_Icc, Pi.le_def, Pi.sub_apply, Pi.add_apply] at h
  simp only [cellBox, box, mem_Icc, Pi.le_def, cellKey]
  refine ⟨fun i => ?_, fun i => ?_⟩ <;>
  · have hc := cell_coord hℓ (x i)
    have h1 := h.1 i
    have h2 := h.2 i
    generalize (ℓ : ℤ) * (x i / ℓ) = c at hc ⊢
    omega

/-- A site lies in its enlarged cell. -/
lemma mem_cellBox_self {ℓ : ℕ} (hℓ : 0 < ℓ) (D : ℕ) (x : Fin 3 → ℤ) : x ∈ cellBox ℓ D (cellKey ℓ x) :=
  mem_cellBox_of_near hℓ D (by simp [supDist])

lemma cellBox_mono (ℓ : ℕ) {D D' : ℕ} (h : D ≤ D') (k : Fin 3 → ℤ) : cellBox ℓ D k ⊆ cellBox ℓ D' k := by
  intro y hy
  simp only [cellBox, box, mem_Icc, Pi.le_def] at hy ⊢
  have h' : (D : ℤ) ≤ D' := by exact_mod_cast h
  exact ⟨fun i => by linarith [hy.1 i], fun i => by linarith [hy.2 i]⟩

/-- The enlarged cell is a box with sides `ℓ + 2D`. -/
lemma isBoxWithSidesAtMost_cellBox {ℓ : ℕ} (hℓ : 0 < ℓ) (D : ℕ) (k : Fin 3 → ℤ) :
    IsBoxWithSidesAtMost ((ℓ : ℝ) + 2 * D) (cellBox ℓ D k) := by
  refine ⟨_, _, fun i => ?_, rfl, fun i => ?_⟩
  · have : (1 : ℤ) ≤ ℓ := by exact_mod_cast hℓ
    change (ℓ : ℤ) * k i - D ≤ ℓ * k i + ℓ - 1 + D
    omega
  · simp only [boxSide]
    push_cast
    linarith

/-- The number of sites of the enlarged cell. -/
lemma card_cellBox {ℓ : ℕ} (hℓ : 0 < ℓ) (D : ℕ) (k : Fin 3 → ℤ) : #(cellBox ℓ D k) = (ℓ + 2 * D) ^ 3 := by
  unfold cellBox box
  rw [Pi.card_Icc]
  have : ∀ i : Fin 3, #(Icc ((ℓ : ℤ) * k i - D) (ℓ * k i + ℓ - 1 + D)) = ℓ + 2 * D := by
    intro i
    rw [Int.card_Icc]
    generalize (ℓ : ℤ) * k i = c
    omega
  refine (prod_congr rfl fun i _ => this i).trans ?_
  rw [prod_const, card_univ, Fintype.card_fin]

/-- At most `(ℓ + 2D)³` sites of `Λ` lie in an enlarged cell (the `N₂` of `horizon_run`). -/
lemma card_sites_cellBox_le {ℓ : ℕ} (hℓ : 0 < ℓ) (D : ℕ) (k : Fin 3 → ℤ) :
    ((univ.filter fun x : Λ => x.1 ∈ cellBox ℓ D k).card : ℝ) ≤ ((ℓ : ℝ) + 2 * D) ^ 3 := by
  have h : (univ.filter fun x : Λ => x.1 ∈ cellBox ℓ D k).card ≤ #(cellBox ℓ D k) :=
    card_le_card_of_injOn Subtype.val (fun x hx => (mem_filter.1 hx).2) (fun x _ y _ h => Subtype.ext h)
  rw [card_cellBox hℓ] at h
  exact_mod_cast h

/-- A site lies in the enlarged cells of at most `(2(D/ℓ + 1) + 1)³` cells. -/
lemma hasOverlapAtMost_cellBox {ℓ : ℕ} (hℓ : 0 < ℓ) (D : ℕ) :
    HasOverlapAtMost ((2 * (D / ℓ + 1) + 1) ^ 3) (fun b : Cell Λ ℓ => cellBox ℓ D b.1) := by
  intro x
  set j := D / ℓ + 1
  have hsub : ∀ b ∈ (univ.filter fun b : Cell Λ ℓ => x ∈ cellBox ℓ D b.1),
      b.1 ∈ box (cellKey ℓ x - fun _ => (j : ℤ)) (cellKey ℓ x + fun _ => (j : ℤ)) := by
    intro b hb
    have hx := (mem_filter.1 hb).2
    simp only [cellBox, box, mem_Icc, Pi.le_def] at hx
    simp only [box, mem_Icc, Pi.le_def, Pi.sub_apply, Pi.add_apply, cellKey]
    have hD := Nat.mod_add_div D ℓ
    have hr := Nat.mod_lt D hℓ
    have hl : (0 : ℤ) < ℓ := by exact_mod_cast hℓ
    have hDz : (D : ℤ) = (D % ℓ : ℕ) + ℓ * (D / ℓ : ℕ) := by exact_mod_cast hD.symm
    have hrz : ((D % ℓ : ℕ) : ℤ) < ℓ := by exact_mod_cast hr
    have hjz : (j : ℤ) = (D / ℓ : ℕ) + 1 := by simp [j]
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have hc := cell_coord hℓ (x i)
      have h2 := hx.2 i
      have : (ℓ : ℤ) * (x i / ℓ) < ℓ * (b.1 i + j + 1) := by
        rw [hjz]; nlinarith
      have := lt_of_mul_lt_mul_left this hl.le
      omega
    · have hc := cell_coord hℓ (x i)
      have h1 := hx.1 i
      have : (ℓ : ℤ) * b.1 i < ℓ * (x i / ℓ + j + 1) := by
        rw [hjz]; nlinarith
      have := lt_of_mul_lt_mul_left this hl.le
      omega
  have h := card_le_card_of_injOn Subtype.val hsub (fun a _ b _ h => Subtype.ext h)
  rwa [Lib.Shells.card_box_radius] at h

/-- At most `ℓ³` sites of `Λ` lie in a cell. -/
lemma card_cell_sites_le {ℓ : ℕ} (hℓ : 0 < ℓ) (b : Cell Λ ℓ) :
    (univ.filter fun x : Λ => cellOf ℓ x = b).card ≤ ℓ ^ 3 := by
  have h : (univ.filter fun x : Λ => cellOf ℓ x = b).card ≤ #(cellBox ℓ 0 b.1) := by
    refine card_le_card_of_injOn Subtype.val (fun x hx => ?_) (fun x _ y _ h => Subtype.ext h)
    have e : cellKey ℓ x.1 = b.1 := congrArg Subtype.val (mem_filter.1 hx).2
    have := mem_cellBox_self hℓ 0 x.1
    rwa [e] at this
  rw [card_cellBox hℓ] at h
  simpa using h

/-- At most four roots have a given site (the site and three bonds from it). -/
lemma card_roots_le (f : Λ → Prop) [DecidablePred f] :
    (univ.filter fun r : Root Λ => f r.site).card ≤ 4 * (univ.filter f).card := by
  let g : Root Λ → Λ × Option (Fin 3) := fun r => match r with
    | .inl x => (x, none)
    | .inr b => (b.1.1, some b.1.2)
  have hg : Set.InjOn g (univ.filter fun r : Root Λ => f r.site : Finset (Root Λ)) := by
    intro r _ s _ h
    rcases r with x | ⟨⟨x, i⟩, hx⟩ <;> rcases s with y | ⟨⟨y, j⟩, hy⟩ <;>
      simp only [g, Prod.mk.injEq, reduceCtorEq, and_false, Option.some.injEq] at h
    · rw [h.1]
    · obtain ⟨h1, h2⟩ := h
      subst h1 h2
      rfl
  have hmap : ∀ r ∈ (univ.filter fun r : Root Λ => f r.site), g r ∈ (univ.filter f) ×ˢ (univ : Finset (Option (Fin 3))) := by
    intro r hr
    have := (mem_filter.1 hr).2
    rcases r with x | ⟨⟨x, i⟩, hx⟩ <;> simpa [g, Root.site] using this
  refine (card_le_card_of_injOn g hmap hg).trans ?_
  rw [card_product, card_univ, Fintype.card_option, Fintype.card_fin, mul_comm]

/-- At most `4ℓ³` roots lie in a cell. -/
lemma card_rootCell_le {ℓ : ℕ} (hℓ : 0 < ℓ) (b : Cell Λ ℓ) :
    (univ.filter fun r : Root Λ => rootCell ℓ r = b).card ≤ 4 * ℓ ^ 3 :=
  (card_roots_le fun x => cellOf ℓ x = b).trans (Nat.mul_le_mul_left 4 (card_cell_sites_le hℓ b))

/-- The directions whose root satisfies `f` are at most `5M²` per root. -/
lemma card_dirs_le (f : Root Λ → Prop) [DecidablePred f] :
    (univ.filter fun ι : CubeDirection Λ M => f ι.root).card ≤ 5 * M ^ 2 * (univ.filter f).card := by
  classical
  have e : (univ.filter fun ι : CubeDirection Λ M => f ι.root) =
      (univ.filter f).biUnion fun r => (M7.directionSet r : Finset (CubeDirection Λ M)) := by
    ext ι
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, M7.directionSet]
    exact ⟨fun h => ⟨ι.root, h, rfl⟩, fun ⟨r, hr, h⟩ => h ▸ hr⟩
  rw [e, mul_comm]
  exact card_biUnion_le_card_mul _ _ _ fun r _ => Lib.Approx.card_directionSet_le r

/-- At most `5M²·4ℓ³` directions have their root in a cell. -/
lemma card_dirCell_le {ℓ : ℕ} (hℓ : 0 < ℓ) (b : Cell Λ ℓ) :
    (univ.filter fun ι : CubeDirection Λ M => rootCell ℓ ι.root = b).card ≤ 5 * M ^ 2 * (4 * ℓ ^ 3) :=
  (card_dirs_le fun r => rootCell ℓ r = b).trans (Nat.mul_le_mul_left _ (card_rootCell_le hℓ b))

/-- The anchor and the enlargements of a cell: `U₁ ⊆ U₂` and the anchor in `U₁` (the `hU` of `horizon_run`). -/
lemma cellBox_anchor {ℓ : ℕ} (hℓ : 0 < ℓ) {D₁ D₂ : ℕ} (h : D₁ ≤ D₂) (b : Cell Λ ℓ) :
    cellBox ℓ D₁ b.1 ⊆ cellBox ℓ D₂ b.1 ∧ (cellAnchor ℓ b).1 ∈ cellBox ℓ D₁ b.1 := by
  refine ⟨cellBox_mono ℓ h _, ?_⟩
  have := mem_cellBox_self hℓ D₁ (cellAnchor ℓ b).1
  rwa [cellKey_cellAnchor] at this

/-- The `D`-ball of the site of a root of the cell `b` lies in `cellBox ℓ D b` (the `hgeo` of `midCut_le_of_near`). -/
lemma near_rootCell {ℓ : ℕ} (hℓ : 0 < ℓ) (D : ℕ) {r : Root Λ} {b : Cell Λ ℓ} (hr : rootCell ℓ r = b) :
    ∀ x : Fin 3 → ℤ, (supDist x r.site.1 : ℝ) ≤ D → x ∈ cellBox ℓ D b.1 := by
  intro x hx
  have e : cellKey ℓ r.site.1 = b.1 := congrArg Subtype.val hr
  rw [← e]
  exact mem_cellBox_of_near hℓ D (by exact_mod_cast hx)

end QD.M6Relative
