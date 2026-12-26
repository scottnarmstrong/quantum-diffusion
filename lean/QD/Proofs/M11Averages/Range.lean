module

public import QD.Proofs.M11Averages.Ops
public import Mathlib.Algebra.MonoidAlgebra.Support
public import QD.Lib.StatField
public import QD.Lib.InputShift

/-!
# Lemma 16.10: the range of polynomials in the differences (§16.6)

"`𝒫_R` has range at most `CR`." An element of `ℝ[ℤ³]` supported in the sup-ball of radius `r` acts on lattice fields with range
`r` (`hasRange_actL`); the differences have support radius `1`, `𝓛` radius `2`, and a polynomial of degree `d` in `𝓛` radius
`2d`. The action on stationary fields evaluated along the orbit `x ↦ τ_x ω` is the action on lattice fields (`lat_actHom`).
-/

@[expose] public section

open MeasureTheory Polynomial

namespace QD.M11Averages

open QD.Lib.M11CorrectorFields QD.Lib.StatField QD.Lib.InputShift

/-- `a ∈ ℝ[ℤ³]` is supported in the sup-ball of radius `r`. -/
def SuppIn (r : ℕ) (a : Grp) : Prop :=
  ∀ z ∈ a.coeff.support, supDist 0 z ≤ r

lemma supDist_add_left (x z : Site) : supDist x (x + z) = supDist 0 z := by
  unfold supDist
  congr 1
  funext i
  simp

lemma supDist_zero_add (z w : Site) : supDist 0 (z + w) ≤ supDist 0 z + supDist 0 w := by
  have h := supDist_triangle 0 z (z + w)
  rwa [supDist_add_left] at h

lemma SuppIn.mono {r s : ℕ} {a : Grp} (h : SuppIn r a) (hrs : r ≤ s) : SuppIn s a := fun z hz => (h z hz).trans hrs

lemma suppIn_single (z : Site) (c : ℝ) : SuppIn (supDist 0 z) (AddMonoidAlgebra.single z c) := fun w hw => by
  rw [AddMonoidAlgebra.coeff_single] at hw
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hw)]

lemma suppIn_one : SuppIn 0 (1 : Grp) := fun w hw => by
  rw [AddMonoidAlgebra.one_def] at hw
  exact (suppIn_single 0 1 w hw).trans (by simp [supDist])

lemma SuppIn.add {r : ℕ} {a b : Grp} (ha : SuppIn r a) (hb : SuppIn r b) : SuppIn r (a + b) := fun z hz => by
  rw [AddMonoidAlgebra.coeff_add] at hz
  rcases Finset.mem_union.1 (Finsupp.support_add hz) with h | h
  · exact ha z h
  · exact hb z h

lemma SuppIn.sub {r : ℕ} {a b : Grp} (ha : SuppIn r a) (hb : SuppIn r b) : SuppIn r (a - b) := fun z hz => by
  rw [AddMonoidAlgebra.coeff_sub] at hz
  rcases Finset.mem_union.1 (Finsupp.support_sub hz) with h | h
  · exact ha z h
  · exact hb z h

lemma SuppIn.smul {r : ℕ} {a : Grp} (c : ℝ) (ha : SuppIn r a) : SuppIn r (c • a) := fun z hz => by
  rw [AddMonoidAlgebra.coeff_smul] at hz
  exact ha z (Finsupp.support_smul hz)

lemma SuppIn.mul {r s : ℕ} {a b : Grp} (ha : SuppIn r a) (hb : SuppIn s b) : SuppIn (r + s) (a * b) := fun z hz => by
  classical
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.1 (AddMonoidAlgebra.support_coeff_mul_subset a b hz)
  exact (supDist_zero_add x y).trans (add_le_add (ha x hx) (hb y hy))

lemma suppIn_sum {ι : Type*} (s : Finset ι) {r : ℕ} {a : ι → Grp} (h : ∀ i ∈ s, SuppIn r (a i)) :
    SuppIn r (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro z hz; simp at hz
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma supDist_zero_coordVec (j : Fin 3) : supDist 0 (coordVec j) ≤ 1 := by
  rw [supDist_le_iff]
  intro i
  by_cases h : i = j <;> simp [coordVec, h]

lemma suppIn_dF (j : Fin 3) : SuppIn 1 (dF j) :=
  ((suppIn_single _ 1).mono (supDist_zero_coordVec j)).sub (suppIn_one.mono (Nat.zero_le 1))

lemma suppIn_dB (j : Fin 3) : SuppIn 1 (dB j) := by
  have h : supDist 0 (-coordVec j) ≤ 1 := by
    rw [supDist_le_iff]
    intro i
    by_cases h : i = j <;> simp [coordVec, h]
  exact ((suppIn_single _ 1).mono h).sub (suppIn_one.mono (Nat.zero_le 1))

lemma suppIn_lap : SuppIn 2 lap :=
  suppIn_sum _ fun j _ => (suppIn_dB j).mul (suppIn_dF j)

lemma suppIn_lap_pow (n : ℕ) : SuppIn (2 * n) (lap ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact suppIn_one
  | succ n ih =>
    rw [pow_succ]
    exact (ih.mul suppIn_lap).mono (by omega)

lemma suppIn_aeval (p : ℝ[X]) : SuppIn (2 * p.natDegree) (aeval lap p) := by
  rw [aeval_eq_sum_range]
  refine suppIn_sum _ fun n hn => ((suppIn_lap_pow n).smul _).mono ?_
  have := Finset.mem_range.1 hn
  omega

/-- **An element supported in radius `r` acts with range `r`.** -/
lemma actL_congr {r : ℕ} {a : Grp} (ha : SuppIn r a) {f g : Site → ℝ} {x : Site}
    (h : ∀ y, supDist x y ≤ r → f y = g y) : actL a f x = actL a g x := by
  rw [actHom_apply, actHom_apply]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [h (latSh z x) (by rw [latSh, supDist_add_left]; exact ha z hz)]

/-- **The lattice field of `a·F` is `a` applied to the lattice field of `F`.** -/
lemma lat_actHom {M : ℕ} (a : Grp) (f : Input M → ℝ) (ω : Input M) (x : Site) :
    actHom inputShift_zero inputShift_inputShift a f (inputShift x ω) = actL a (fun y => f (inputShift y ω)) x := by
  rw [actHom_apply, actHom_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [shift_shift, latSh]

end QD.M11Averages
