module

public import QD.Proofs.M14Exterior.ExtPaths

/-!
# Lemma 19.6, Step 2: the candidate regions

Source: ("Join the sites of Step 1 to a fixed central cube about `x₀` by coordinate paths,
following the axes in a fixed order. Thicken each path by taking a cube of fixed side at each vertex."). In the coordinates
of the corner `x₀ - R`, `R = R_c + r₀`, the targets are the sites of `A` (within `R_c` of `x₀`) and the corner of the cube of
side `2r₀ + 1` about `x₀`. The candidate region `regionOf` is the union of the cubes of side `w = 2r₀ + 1` along the paths
from `0`; `Ω = extRegion` deletes the ball. It lies in the cube of side `2L + 1` about `x₀` (`siteAt_mem`), contains the cube
of radius `r₀` about `x₀` (`box_sub`) and the sites of `A` (`target_sub`), and has at most `w³(1 + (|A| + 1) 3L)` points.
-/

@[expose] public section

namespace QD.M14Exterior

open QD.Lib.PathRegion QD.Lib.RegionPaths

/-- The corner `x₀ - R`. -/
def cornerOf (x₀ : Fin 3 → ℤ) (R : ℕ) : Fin 3 → ℤ := fun i => x₀ i - R

/-- The coordinates of a site from the corner. -/
def coordOf (x₀ : Fin 3 → ℤ) (R : ℕ) (a : Fin 3 → ℤ) : Fin 3 → ℕ := fun i => (a i - cornerOf x₀ R i).toNat

/-- The side of the cube of coordinates. -/
def sideOf (Rc r₀ : ℕ) : ℕ := 2 * (Rc + r₀) + (2 * r₀ + 1) + 1

/-- The targets: the sites of `A` and the corner of the cube of radius `r₀` about `x₀`. -/
def targetsOf (x₀ : Fin 3 → ℤ) (Rc r₀ : ℕ) (A : Finset (Fin 3 → ℤ)) : Finset (Fin 3 → ℕ) :=
  A.image (coordOf x₀ (Rc + r₀)) ∪ {fun _ => Rc}

/-- The candidate region in coordinates. -/
def regionOf (x₀ : Fin 3 → ℤ) (Rc r₀ : ℕ) (A : Finset (Fin 3 → ℤ)) : Finset (Fin 3 → ℕ) :=
  region (sideOf Rc r₀) (2 * r₀ + 1) (targetsOf x₀ Rc r₀ A)

lemma siteAt_coordOf {x₀ a : Fin 3 → ℤ} {R : ℕ} (h : ∀ i, |a i - x₀ i| ≤ R) :
    siteAt (cornerOf x₀ R) unitDir (coordOf x₀ R a) = a := by
  funext i
  rw [siteAt_unitDir_apply, coordOf, cornerOf]
  have := abs_le.1 (h i)
  rw [Int.toNat_of_nonneg (by omega)]
  ring

lemma coordOf_lt {x₀ a : Fin 3 → ℤ} {Rc r₀ : ℕ} (h : ∀ i, |a i - x₀ i| ≤ Rc) (i : Fin 3) :
    coordOf x₀ (Rc + r₀) a i < sideOf Rc r₀ := by
  have := abs_le.1 (h i)
  have h1 : (coordOf x₀ (Rc + r₀) a i : ℤ) = a i - x₀ i + (Rc + r₀) := by
    rw [coordOf, cornerOf, Int.toNat_of_nonneg (by push_cast; omega)]
    push_cast
    ring
  have h2 : ((coordOf x₀ (Rc + r₀) a i : ℕ) : ℤ) < (sideOf Rc r₀ : ℤ) := by
    rw [h1, sideOf]
    push_cast
    omega
  exact_mod_cast h2

lemma targets_lt {x₀ : Fin 3 → ℤ} {Rc r₀ : ℕ} {A : Finset (Fin 3 → ℤ)} (hA : ∀ a ∈ A, ∀ i, |a i - x₀ i| ≤ Rc) :
    ∀ τ ∈ targetsOf x₀ Rc r₀ A, ∀ i, τ i < sideOf Rc r₀ := by
  intro τ hτ i
  rcases Finset.mem_union.1 hτ with h | h
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h
    exact coordOf_lt (hA a ha) i
  · rw [Finset.mem_singleton.1 h, sideOf]
    change Rc < _
    omega

/-- The region lies in the cube of radius `sideOf` about `x₀`. -/
lemma siteAt_mem {x₀ : Fin 3 → ℤ} {Rc r₀ : ℕ} {A : Finset (Fin 3 → ℤ)} {t : Fin 3 → ℕ} (ht : t ∈ regionOf x₀ Rc r₀ A)
    (i : Fin 3) : |siteAt (cornerOf x₀ (Rc + r₀)) unitDir t i - x₀ i| ≤ sideOf Rc r₀ := by
  have hw : 2 * r₀ + 1 ≤ sideOf Rc r₀ := by rw [sideOf]; omega
  have h := region_subset_range hw (targetsOf x₀ Rc r₀ A) ht
  rw [Fintype.mem_piFinset] at h
  have hti := Finset.mem_range.1 (h i)
  rw [siteAt_unitDir_apply, cornerOf, abs_le]
  have : (t i : ℤ) < sideOf Rc r₀ := by exact_mod_cast hti
  have hs : ((Rc + r₀ : ℕ) : ℤ) ≤ sideOf Rc r₀ := by rw [sideOf]; push_cast; omega
  constructor <;> omega

/-- The cube of radius `r₀` about `x₀` lies in the region. -/
lemma box_sub (x₀ : Fin 3 → ℤ) (Rc r₀ : ℕ) (A : Finset (Fin 3 → ℤ)) (y : Fin 3 → ℤ) (hy : ∀ i, |y i - x₀ i| ≤ r₀) :
    ∃ t ∈ regionOf x₀ Rc r₀ A, siteAt (cornerOf x₀ (Rc + r₀)) unitDir t = y := by
  have hy' : ∀ i, |y i - x₀ i| ≤ ((Rc + r₀ : ℕ) : ℤ) := fun i => (hy i).trans (by push_cast; omega)
  refine ⟨coordOf x₀ (Rc + r₀) y, ?_, siteAt_coordOf hy'⟩
  refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨fun _ => Rc, Finset.mem_union_right _
    (Finset.mem_singleton_self _), Finset.mem_biUnion.2 ⟨fun _ => Rc, mem_latPath_self _, mem_cube.2 fun i => ?_⟩⟩)
  have h1 : clampTo (sideOf Rc r₀) (2 * r₀ + 1) (fun _ => Rc) i = Rc := by
    rw [clampTo, sideOf]
    omega
  rw [h1]
  have := abs_le.1 (hy i)
  have h2 : (coordOf x₀ (Rc + r₀) y i : ℤ) = y i - x₀ i + (Rc + r₀) := by
    rw [coordOf, cornerOf, Int.toNat_of_nonneg (by push_cast; omega)]
    push_cast
    ring
  constructor
  · have : (Rc : ℤ) ≤ coordOf x₀ (Rc + r₀) y i := by rw [h2]; omega
    exact_mod_cast this
  · have : (coordOf x₀ (Rc + r₀) y i : ℤ) < Rc + (2 * r₀ + 1) := by rw [h2]; omega
    exact_mod_cast this

/-- The sites of `A` lie in the region. -/
lemma target_sub {x₀ : Fin 3 → ℤ} {Rc r₀ : ℕ} {A : Finset (Fin 3 → ℤ)} (hA : ∀ a ∈ A, ∀ i, |a i - x₀ i| ≤ Rc)
    {a : Fin 3 → ℤ} (ha : a ∈ A) :
    ∃ t ∈ regionOf x₀ Rc r₀ A, siteAt (cornerOf x₀ (Rc + r₀)) unitDir t = a := by
  have ha' : ∀ i, |a i - x₀ i| ≤ ((Rc + r₀ : ℕ) : ℤ) := fun i => (hA a ha i).trans (by push_cast; omega)
  refine ⟨coordOf x₀ (Rc + r₀) a, ?_, siteAt_coordOf ha'⟩
  exact target_mem_region (by omega) (by rw [sideOf]; omega)
    (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha)) fun i => coordOf_lt (hA a ha) i

/-- The size of the region. -/
lemma card_regionOf_le {x₀ : Fin 3 → ℤ} {Rc r₀ : ℕ} {A : Finset (Fin 3 → ℤ)} (hA : ∀ a ∈ A, ∀ i, |a i - x₀ i| ≤ Rc) :
    (regionOf x₀ Rc r₀ A).card ≤ (2 * r₀ + 1) ^ 3 * (1 + (A.card + 1) * (3 * sideOf Rc r₀)) := by
  refine (card_region_le (targets_lt hA)).trans ?_
  gcongr
  exact (Finset.card_union_le _ _).trans (by rw [Finset.card_singleton]; gcongr; exact Finset.card_image_le)

end QD.M14Exterior
