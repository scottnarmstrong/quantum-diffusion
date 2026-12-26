module

public import QD.Lib.M11CorrectorFields.Contract
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Lemma 16.10: lattice fields in `ℓ²`

"In `ℓ²` each term of order `k` in the iteration has norm bounded by `Cq^k|Q|^{1/2}`." The lattice `ℤ³` with counting measure
and the translations `x ↦ x + z` is a measure preserving action of `ℤ³`, so the bounds of `QD.Lib.M11CorrectorFields` apply to
square summable lattice fields. A finitely supported field is square summable and its integral is a finite sum
(`integral_of_supp`). An operator of range `r` with an `ℓ²` bound `L` satisfies the local bound
`∑_{x ∈ A}|Tf(x)|² ≤ L ∑_{x ∈ A_r}|f(x)|²` for every field `f`, where `A_r` is the enlargement of `A` by `r` (`local_le`).
-/

@[expose] public section

open MeasureTheory

namespace QD.M11Averages

/-- The translation of the lattice by `z`. -/
def latSh (z x : Site) : Site := x + z

lemma latSh_zero (x : Site) : latSh 0 x = x := add_zero x

lemma latSh_add (z z' x : Site) : latSh z (latSh z' x) = latSh (z + z') x := by
  simp only [latSh]
  abel

/-- The translations preserve counting measure. -/
lemma latSh_mp (z : Site) : MeasurePreserving (latSh z) (Measure.count : Measure Site) Measure.count :=
  measurePreserving_add_right _ z

/-- A field vanishing off `S`, restricted. -/
def res {κ : Type*} (A : Finset Site) (f : Site → κ → ℝ) : Site → κ → ℝ :=
  fun x c => if x ∈ A then f x c else 0

lemma res_eq_sum {A : Finset Site} (g : Site → ℝ) :
    (fun x => if x ∈ A then g x else 0) = fun x => ∑ y ∈ A, ({y} : Set Site).indicator (fun _ => g y) x := by
  funext x
  by_cases hx : x ∈ A
  · simp only [hx, ite_true]
    rw [Finset.sum_eq_single x (fun y _ hyx => by
      rw [Set.indicator_of_notMem (by simpa using (Ne.symm hyx))]) (fun h => absurd hx h)]
    simp
  · simp only [hx, ite_false]
    refine (Finset.sum_eq_zero fun y hy => ?_).symm
    rw [Set.indicator_of_notMem]
    rintro rfl
    exact hx hy

/-- A field vanishing off a finite set is square summable. -/
lemma memLp_of_supp {S : Finset Site} {g : Site → ℝ} (hg : ∀ x ∉ S, g x = 0) :
    MemLp g 2 (Measure.count : Measure Site) := by
  have e : g = fun x => if x ∈ S then g x else 0 := funext fun x => by
    by_cases hx : x ∈ S
    · simp only [hx, ite_true]
    · simp only [hx, ite_false, hg x hx]
  rw [e, res_eq_sum]
  exact memLp_finsetSum _ fun y _ =>
    memLp_indicator_const 2 (measurableSet_singleton y) (g y) (Or.inr (by simp))

/-- The integral of a field vanishing off a finite set is the finite sum. -/
lemma integral_of_supp {S : Finset Site} {g : Site → ℝ} (hg : ∀ x ∉ S, g x = 0) :
    ∫ x, g x ∂(Measure.count : Measure Site) = ∑ x ∈ S, g x := by
  have e : g = fun x => if x ∈ S then g x else 0 := funext fun x => by
    by_cases hx : x ∈ S
    · simp only [hx, ite_true]
    · simp only [hx, ite_false, hg x hx]
  rw [e, res_eq_sum, integral_finsetSum _ fun y _ =>
    (integrable_indicator_iff (measurableSet_singleton y)).2 (by simp [IntegrableOn])]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [integral_indicator_const _ (measurableSet_singleton y)]
  simp [hy]

/-- A finite sum of a nonnegative integrable field is at most its integral. -/
lemma sum_le_integral {g : Site → ℝ} (hg : Integrable g (Measure.count : Measure Site)) (hg0 : ∀ x, 0 ≤ g x)
    (A : Finset Site) : ∑ x ∈ A, g x ≤ ∫ x, g x ∂(Measure.count : Measure Site) := by
  have hs : ∀ x ∉ A, (fun y => if y ∈ A then g y else 0) x = 0 := fun x hx => by simp [hx]
  have h1 := integral_of_supp hs
  have e : ∑ x ∈ A, (if x ∈ A then g x else 0) = ∑ x ∈ A, g x := Finset.sum_congr rfl fun x hx => by simp [hx]
  rw [e] at h1
  rw [← h1]
  refine integral_mono_of_nonneg (ae_of_all _ fun x => ?_) hg (ae_of_all _ fun x => ?_)
  · by_cases hx : x ∈ A <;> simp [hx, hg0 x]
  · by_cases hx : x ∈ A <;> simp [hx, hg0 x]

/-! ### Enlargements -/

/-- The sites within sup-distance `r` of `x`. -/
def nbhd (r : ℕ) (x : Site) : Finset Site :=
  Finset.Icc (x - fun _ => (r : ℤ)) (x + fun _ => (r : ℤ))

lemma supDist_le_iff {x y : Site} {r : ℕ} : supDist x y ≤ r ↔ ∀ i, |x i - y i| ≤ r := by
  unfold supDist
  rw [Finset.sup_le_iff]
  refine forall_congr' fun i => ?_
  simp only [Finset.mem_univ, true_imp_iff]
  rw [Int.abs_eq_natAbs]
  exact_mod_cast Iff.rfl

lemma mem_nbhd {r : ℕ} {x y : Site} : y ∈ nbhd r x ↔ supDist x y ≤ r := by
  rw [nbhd, Finset.mem_Icc, supDist_le_iff, Pi.le_def, Pi.le_def, ← forall_and]
  refine forall_congr' fun i => ?_
  simp only [Pi.sub_apply, Pi.add_apply, abs_le]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The enlargement `A_r` of `A`: the sites within sup-distance `r` of `A`. -/
def enl (A : Finset Site) (r : ℕ) : Finset Site :=
  A.biUnion (nbhd r)

lemma mem_enl {A : Finset Site} {r : ℕ} {y : Site} : y ∈ enl A r ↔ ∃ x ∈ A, supDist x y ≤ r := by
  simp only [enl, Finset.mem_biUnion, mem_nbhd]

lemma supDist_triangle (x y z : Site) : supDist x z ≤ supDist x y + supDist y z := by
  rw [supDist_le_iff]
  intro i
  have h1 := (supDist_le_iff (r := supDist x y)).1 le_rfl i
  have h2 := (supDist_le_iff (r := supDist y z)).1 le_rfl i
  push_cast
  calc |x i - z i| = |(x i - y i) + (y i - z i)| := by ring_nf
    _ ≤ |x i - y i| + |y i - z i| := abs_add_le _ _
    _ ≤ _ := add_le_add h1 h2

lemma self_subset_enl (A : Finset Site) (r : ℕ) : A ⊆ enl A r := fun x hx =>
  mem_enl.2 ⟨x, hx, by simp [supDist]⟩

lemma enl_mono {A B : Finset Site} (h : A ⊆ B) {r s : ℕ} (hrs : r ≤ s) : enl A r ⊆ enl B s := fun y hy => by
  obtain ⟨x, hx, hxy⟩ := mem_enl.1 hy
  exact mem_enl.2 ⟨x, h hx, hxy.trans hrs⟩

lemma enl_enl (A : Finset Site) (r s : ℕ) : enl (enl A r) s ⊆ enl A (r + s) := fun z hz => by
  obtain ⟨y, hy, hyz⟩ := mem_enl.1 hz
  obtain ⟨x, hx, hxy⟩ := mem_enl.1 hy
  exact mem_enl.2 ⟨x, hx, (supDist_triangle x y z).trans (add_le_add hxy hyz)⟩

/-! ### The local bound -/

variable {κ κ' : Type*} [Fintype κ] [Fintype κ']

/-- An operator on lattice fields has range `r`: its value at `x` uses only the sites within sup-distance `r` of `x`. -/
def HasRange (T : (Site → κ → ℝ) → Site → κ' → ℝ) (r : ℕ) : Prop :=
  ∀ f g x, (∀ y, supDist x y ≤ r → f y = g y) → T f x = T g x

/-- An operator has the `ℓ²` bound `L` on finitely supported fields. -/
def HasL2Bound (T : (Site → κ → ℝ) → Site → κ' → ℝ) (L : ℝ) : Prop :=
  ∀ (S : Finset Site) (g : Site → κ → ℝ), (∀ x ∉ S, ∀ c, g x c = 0) →
    (∀ c', MemLp (fun x => T g x c') 2 (Measure.count : Measure Site)) ∧
      ∑ c', ∫ x, T g x c' ^ 2 ∂(Measure.count : Measure Site) ≤
        L * ∑ c, ∫ x, g x c ^ 2 ∂(Measure.count : Measure Site)

/-- **The local bound**: `∑_{x ∈ A}|Tf(x)|² ≤ L ∑_{x ∈ A_r}|f(x)|²`. -/
lemma local_le {T : (Site → κ → ℝ) → Site → κ' → ℝ} {r : ℕ} {L : ℝ} (hT : HasRange T r) (hL : HasL2Bound T L)
    (A : Finset Site) (f : Site → κ → ℝ) :
    ∑ x ∈ A, ∑ c', T f x c' ^ 2 ≤ L * ∑ x ∈ enl A r, ∑ c, f x c ^ 2 := by
  set g := res (enl A r) f with hg
  have hgs : ∀ c, ∀ x ∉ enl A r, g x c = 0 := fun c x hx => by simp [hg, res, hx]
  obtain ⟨hTm, hTb⟩ := hL (enl A r) g fun x hx c => hgs c x hx
  have heq : ∀ x ∈ A, T f x = T g x := fun x hx => hT f g x fun y hy => by
    have hy' : y ∈ enl A r := mem_enl.2 ⟨x, hx, hy⟩
    funext c
    simp [hg, res, hy']
  have h1 : ∑ x ∈ A, ∑ c', T f x c' ^ 2 = ∑ c', ∑ x ∈ A, T g x c' ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun x hx => by rw [heq x hx]
  have h2 : ∀ c', ∑ x ∈ A, T g x c' ^ 2 ≤ ∫ x, T g x c' ^ 2 ∂(Measure.count : Measure Site) := fun c' =>
    sum_le_integral (hTm c').integrable_sq (fun x => sq_nonneg _) A
  have h3 : ∑ c, ∫ x, g x c ^ 2 ∂(Measure.count : Measure Site) = ∑ x ∈ enl A r, ∑ c, f x c ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [integral_of_supp (S := enl A r) fun x hx => by rw [hgs c x hx]; ring]
    exact Finset.sum_congr rfl fun x hx => by simp [hg, res, hx]
  rw [h1, ← h3]
  exact (Finset.sum_le_sum fun c' _ => h2 c').trans hTb

end QD.M11Averages
