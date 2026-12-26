module

public import QD.Defs.M9.Removal

/-!
# Lemma 14.20: the subcubes of side `⌈J^{80}⌉`

Source: ("Cover `Λ` by the subcubes `Λₓ` of side `⌈J^{80}⌉`, `x ∈ Λ`, each inside `Λ` and centred at `x`
as far as the faces of `Λ` allow"): the subcube `inwardSubcube a₀ n x m` lies in the cube `cube a₀ n` for `m ≤ n`, and contains
every site of the cube within `(m + 1)/2 - 1` of its centre `x`.
-/

@[expose] public section

namespace QD.Lib.M9FullCore

lemma mem_cube_iff {a y : Fin 3 → ℤ} {n : ℕ} : y ∈ cube a n ↔ ∀ i, a i + 1 ≤ y i ∧ y i ≤ a i + n := by
  simp only [cube, box, Finset.mem_Icc, Pi.le_def]
  exact ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩

lemma isCubeOfSide_inwardSubcube (a₀ : Fin 3 → ℤ) (n : ℕ) (x : Fin 3 → ℤ) (m : ℕ) :
    IsCubeOfSide (inwardSubcube a₀ n x m) m :=
  ⟨_, rfl⟩

lemma inwardSubcube_subset {a₀ : Fin 3 → ℤ} {n m : ℕ} (x : Fin 3 → ℤ) (hm : m ≤ n) :
    inwardSubcube a₀ n x m ⊆ cube a₀ n := by
  intro y hy
  rw [inwardSubcube, mem_cube_iff] at hy
  rw [mem_cube_iff]
  intro i
  have h := hy i
  have hmn : (m : ℤ) ≤ n := by exact_mod_cast hm
  constructor
  · have := le_max_left (a₀ i) (min (x i - ((m + 1) / 2 : ℕ)) (a₀ i + n - m))
    linarith [h.1]
  · have : max (a₀ i) (min (x i - ((m + 1) / 2 : ℕ)) (a₀ i + n - m)) ≤ a₀ i + n - m :=
      max_le (by linarith) (min_le_right _ _)
    linarith [h.2]

/-- **The subcube contains the sites of the cube near its centre.** -/
lemma mem_inwardSubcube_of_near {a₀ w y : Fin 3 → ℤ} {n m : ℕ} (hw : w ∈ cube a₀ n)
    (hwy : supDist w y + 1 ≤ (m + 1) / 2) : w ∈ inwardSubcube a₀ n y m := by
  rw [mem_cube_iff] at hw
  rw [inwardSubcube, mem_cube_iff]
  intro i
  have hi : (w i - y i).natAbs ≤ supDist w y := Finset.le_sup (f := fun i => (w i - y i).natAbs) (Finset.mem_univ i)
  have hh : ((m + 1) / 2 : ℕ) * 2 ≤ m + 1 := Nat.div_mul_le_self _ _
  set h : ℕ := (m + 1) / 2 with hhdef
  have hρ : (|w i - y i| : ℤ) + 1 ≤ h := by
    rw [Int.abs_eq_natAbs]
    have : (w i - y i).natAbs + 1 ≤ h := by omega
    exact_mod_cast this
  have h2 : (2 * h : ℤ) ≤ m + 1 := by exact_mod_cast (show 2 * h ≤ m + 1 by omega)
  have hab := abs_le.1 (show |w i - y i| ≤ (h : ℤ) - 1 by linarith)
  have hw1 := (hw i).1
  have hw2 := (hw i).2
  rcases le_total (y i - h) (a₀ i + n - m) with hmin | hmin
  · rw [min_eq_left hmin]
    rcases le_total (a₀ i) (y i - h) with hmax | hmax
    · rw [max_eq_right hmax]
      constructor <;> linarith
    · rw [max_eq_left hmax]
      constructor <;> linarith
  · rw [min_eq_right hmin]
    rcases le_total (a₀ i) (a₀ i + n - m) with hmax | hmax
    · rw [max_eq_right hmax]
      constructor <;> linarith
    · rw [max_eq_left hmax]
      constructor <;> linarith

end QD.Lib.M9FullCore
