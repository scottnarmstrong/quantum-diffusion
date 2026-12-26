module

public import QD.Defs.Background.Walk
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.FiniteSupport.Basic

/-!
# Library: the walk acting on finitely supported functions of sites

* `op c f`: the walk `S = QD.walk c` acting on a function, `(S f)(x) = ∑_z S_xz f(z)`, written through the seven sites
  `x`, `x ± e_j` where `S_x·` can be nonzero; `opPow c k f = S^k f`.
* `walkPow_col`: the column `z ↦ (S^k)_{zy}` is `S^k δ_y`.
* Finite support, nonnegativity, conservation of the sum, linearity, self-adjointness, and the finite speed of
  propagation of `S^k`.
-/

@[expose] public section

open Function

namespace QD.Lib.WalkOps

/-- The walk `S = QD.walk c` acting on a function of sites: `(S f)(x) = (1 - ∑_y c_xy) f(x) + ∑_j c_{x,x+e_j} f(x+e_j)
+ ∑_j c_{x-e_j,x} f(x - e_j)`. -/
noncomputable def op (c : Cond) (f : Site → ℝ) (x : Site) : ℝ :=
  (1 - c.degree x) * f x +
    ∑ j, (c x j * f (x + coordVec j) + c (x - coordVec j) j * f (x - coordVec j))

/-- The iterates `S^k f`. -/
noncomputable def opPow (c : Cond) : ℕ → (Site → ℝ) → Site → ℝ
  | 0, f => f
  | k + 1, f => op c (opPow c k f)

/-- The point mass `δ_y`. -/
def delta (y : Site) (x : Site) : ℝ :=
  if x = y then 1 else 0

lemma coordVec_ne_zero (j : Fin 3) : coordVec j ≠ 0 := by
  intro h
  have := congrFun h j
  simp [coordVec] at this

lemma ne_sub_coordVec (x : Site) (j : Fin 3) : x ≠ x - coordVec j := by
  intro h
  have h2 : coordVec j = x - (x - coordVec j) := by abel
  rw [← h, sub_self] at h2
  exact coordVec_ne_zero j h2

lemma coordVec_apply (j i : Fin 3) : coordVec j i = if i = j then 1 else 0 := by
  simp [coordVec, Pi.single_apply]

/-- The entries of the walk matrix through the seven sites `x`, `x ± e_j`. -/
lemma walk_eq (c : Cond) (x z : Site) :
    walk c x z = (if z = x then 1 - c.degree x else 0) +
      ∑ j, ((if z = x + coordVec j then c x j else 0) +
        (if z = x - coordVec j then c (x - coordVec j) j else 0)) := by
  unfold walk Cond.bond
  by_cases h : x = z
  · subst h
    simp [coordVec_ne_zero, ne_sub_coordVec]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    by_cases hz : z = x - coordVec j
    · subst hz
      simp
    · have hx : x ≠ z + coordVec j := fun h' => hz (by rw [h']; abel)
      rw [ite_eq_right hx, ite_eq_right hz]

lemma mem_box_self (x : Site) : x ∈ box (x - 1) (x + 1) := by
  simp only [box, Finset.mem_Icc, Pi.le_def, Pi.sub_apply, Pi.add_apply, Pi.one_apply]
  exact ⟨fun i => by omega, fun i => by omega⟩

lemma mem_box_add (x : Site) (j : Fin 3) : x + coordVec j ∈ box (x - 1) (x + 1) := by
  simp only [box, Finset.mem_Icc, Pi.le_def, Pi.sub_apply, Pi.add_apply, Pi.one_apply, coordVec_apply]
  refine ⟨fun i => ?_, fun i => ?_⟩ <;> split_ifs <;> omega

lemma mem_box_sub (x : Site) (j : Fin 3) : x - coordVec j ∈ box (x - 1) (x + 1) := by
  simp only [box, Finset.mem_Icc, Pi.le_def, Pi.sub_apply, Pi.add_apply, Pi.one_apply, coordVec_apply]
  refine ⟨fun i => ?_, fun i => ?_⟩ <;> split_ifs <;> omega

/-- The sum over the unit box in the recursion of `walkPow` is `op`. -/
lemma box_sum_walk (c : Cond) (f : Site → ℝ) (x : Site) :
    ∑ z ∈ box (x - 1) (x + 1), walk c x z * f z = op c f x := by
  simp only [walk_eq, add_mul, Finset.sum_mul, ite_mul, zero_mul, Finset.sum_add_distrib]
  rw [Finset.sum_comm, Finset.sum_comm (s := box (x - 1) (x + 1))]
  simp only [Finset.sum_ite_eq', mem_box_self, mem_box_add, mem_box_sub, ite_true, op,
    Finset.sum_add_distrib]

lemma walkPow_succ (c : Cond) (k : ℕ) (x y : Site) :
    walkPow c (k + 1) x y = op c (fun z => walkPow c k z y) x :=
  box_sum_walk c (fun z => walkPow c k z y) x

/-- The column `z ↦ (S^k)_{zy}` is `S^k δ_y`. -/
lemma walkPow_col (c : Cond) (k : ℕ) (y : Site) : (fun x => walkPow c k x y) = opPow c k (delta y) := by
  induction k with
  | zero =>
    funext x
    simp [walkPow, opPow, delta]
  | succ k ih =>
    funext x
    rw [walkPow_succ, ih]
    rfl

lemma opPow_add_iter (c : Cond) (k m : ℕ) (f : Site → ℝ) : opPow c (k + m) f = opPow c k (opPow c m f) := by
  induction k with
  | zero => simp [opPow]
  | succ k ih =>
    rw [Nat.add_right_comm, opPow, ih]
    rfl

/-! ### Finite support -/

lemma fs_shift {f : Site → ℝ} (hf : f.HasFiniteSupport) (a : Site) : (fun x => f (x + a)).HasFiniteSupport :=
  hf.comp_of_injective (add_left_injective a)

lemma fs_shift_sub {f : Site → ℝ} (hf : f.HasFiniteSupport) (a : Site) :
    (fun x => f (x - a)).HasFiniteSupport :=
  hf.comp_of_injective (sub_left_injective)

lemma fs_add {F G : Site → ℝ} (hF : F.HasFiniteSupport) (hG : G.HasFiniteSupport) :
    (fun x => F x + G x).HasFiniteSupport :=
  hF.add hG

lemma fs_sum {ι : Type*} (s : Finset ι) {F : ι → Site → ℝ} (h : ∀ j, (F j).HasFiniteSupport) :
    (fun x => ∑ j ∈ s, F j x).HasFiniteSupport := by
  have := HasFiniteSupport.sum h s
  convert this using 1

lemma fs_sub {F G : Site → ℝ} (hF : F.HasFiniteSupport) (hG : G.HasFiniteSupport) :
    (fun x => F x - G x).HasFiniteSupport :=
  hF.sub hG

lemma fs_sq {F : Site → ℝ} (hF : F.HasFiniteSupport) : (fun x => F x ^ 2).HasFiniteSupport :=
  hF.fun_comp (g := fun t : ℝ => t ^ 2) (by norm_num)

lemma fs_cmul {F : Site → ℝ} (hF : F.HasFiniteSupport) (a : ℝ) : (fun x => a * F x).HasFiniteSupport :=
  hF.mul_right _

lemma fs_delta (y : Site) : (delta y).HasFiniteSupport := by
  refine (Set.finite_singleton y).subset fun x hx => ?_
  simp only [mem_support, delta, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hx
  exact hx

lemma fs_op (c : Cond) {f : Site → ℝ} (hf : f.HasFiniteSupport) : (op c f).HasFiniteSupport := by
  have h1 : (fun x => (1 - c.degree x) * f x).HasFiniteSupport := hf.mul_right _
  have h2 : ∀ j : Fin 3, (fun x => c x j * f (x + coordVec j) +
      c (x - coordVec j) j * f (x - coordVec j)).HasFiniteSupport := fun j =>
    ((fs_shift hf _).mul_right _).add ((fs_shift_sub hf _).mul_right _)
  exact fs_add h1 (fs_sum Finset.univ h2)

lemma fs_opPow (c : Cond) (k : ℕ) {f : Site → ℝ} (hf : f.HasFiniteSupport) : (opPow c k f).HasFiniteSupport := by
  induction k with
  | zero => exact hf
  | succ k ih => exact fs_op c ih

/-! ### Linearity, positivity -/

lemma op_add (c : Cond) (f g : Site → ℝ) : op c (f + g) = op c f + op c g := by
  funext x
  simp only [op, Pi.add_apply]
  rw [← add_add_add_comm, ← Finset.sum_add_distrib]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun j _ => by ring

lemma opPow_add (c : Cond) (k : ℕ) (f g : Site → ℝ) : opPow c k (f + g) = opPow c k f + opPow c k g := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [opPow, ih, op_add]

lemma op_nonneg {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {f : Site → ℝ}
    (hf : ∀ x, 0 ≤ f x) (x : Site) : 0 ≤ op c f x := by
  unfold op
  refine add_nonneg (mul_nonneg (by linarith [hdeg x]) (hf x)) (Finset.sum_nonneg fun j _ => ?_)
  exact add_nonneg (mul_nonneg (hc _ _) (hf _)) (mul_nonneg (hc _ _) (hf _))

lemma opPow_nonneg {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (k : ℕ)
    {f : Site → ℝ} (hf : ∀ x, 0 ≤ f x) (x : Site) : 0 ≤ opPow c k f x := by
  induction k generalizing x with
  | zero => exact hf x
  | succ k ih => exact op_nonneg hc hdeg ih x

/-! ### Finite speed of propagation -/

lemma abs_coordVec_le (s : ℤ) (hs : |s| ≤ 1) (j i : Fin 3) : |s * coordVec j i| ≤ 1 := by
  rw [abs_mul]
  rw [coordVec_apply]
  split_ifs <;> simp [hs]

/-- If `f` vanishes on `{s xᵢ > a}`, then `S^k f` vanishes on `{s xᵢ > a + k}`. -/
lemma opPow_eq_zero (c : Cond) {s : ℤ} (hs : |s| ≤ 1) (i : Fin 3) {a : ℝ} {f : Site → ℝ}
    (hf : ∀ x : Site, a < ((s * x i : ℤ) : ℝ) → f x = 0) (k : ℕ) :
    ∀ x : Site, a + k < ((s * x i : ℤ) : ℝ) → opPow c k f x = 0 := by
  induction k with
  | zero =>
    intro x hx
    simpa [opPow] using hf x (by simpa using hx)
  | succ k ih =>
    intro x hx
    have hnb : ∀ (j : Fin 3) (t : ℤ), |s * t| ≤ 1 → a + k < ((s * (x i + t) : ℤ) : ℝ) := by
      intro j t ht
      have h1 : (-1 : ℝ) ≤ ((s * t : ℤ) : ℝ) := by
        have := (abs_le.mp ht).1
        exact_mod_cast this
      push_cast at hx h1 ⊢
      linarith
    have hplus : ∀ j, opPow c k f (x + coordVec j) = 0 := fun j => by
      refine ih _ ?_
      have := hnb j (coordVec j i) (abs_coordVec_le s hs j i)
      simpa using this
    have hminus : ∀ j, opPow c k f (x - coordVec j) = 0 := fun j => by
      refine ih _ ?_
      have := hnb j (-coordVec j i) (by rw [mul_neg, abs_neg]; exact abs_coordVec_le s hs j i)
      simpa [sub_eq_add_neg] using this
    have hself : opPow c k f x = 0 := by
      refine ih _ ?_
      have := hnb 0 0 (by simp)
      simpa using this
    simp only [opPow, op, hplus, hminus, hself, mul_zero, add_zero, Finset.sum_const_zero]

/-! ### Sums over the lattice -/

lemma finsum_shift (F : Site → ℝ) (a : Site) : ∑ᶠ x, F (x + a) = ∑ᶠ x, F x :=
  finsum_comp_equiv (Equiv.addRight a)

lemma finsum_shift_sub (F : Site → ℝ) (a : Site) : ∑ᶠ x, F (x - a) = ∑ᶠ x, F x :=
  finsum_comp_equiv (Equiv.subRight a)

/-- The walk conserves the sum of a finitely supported function. -/
lemma finsum_op (c : Cond) {f : Site → ℝ} (hf : f.HasFiniteSupport) : ∑ᶠ x, op c f x = ∑ᶠ x, f x := by
  have h1 : (fun x => (1 - c.degree x) * f x).HasFiniteSupport := hf.mul_right _
  have hA : ∀ j : Fin 3, (fun x => c x j * f (x + coordVec j)).HasFiniteSupport := fun j =>
    (fs_shift hf _).mul_right _
  have hB : ∀ j : Fin 3, (fun x => c (x - coordVec j) j * f (x - coordVec j)).HasFiniteSupport := fun j =>
    (fs_shift_sub hf _).mul_right _
  have hA' : ∀ j : Fin 3, ∑ᶠ x, c x j * f (x + coordVec j) = ∑ᶠ x, c (x - coordVec j) j * f x := by
    intro j
    rw [← finsum_shift_sub (fun x => c x j * f (x + coordVec j)) (coordVec j)]
    simp
  have hB' : ∀ j : Fin 3, ∑ᶠ x, c (x - coordVec j) j * f (x - coordVec j) = ∑ᶠ x, c x j * f x := by
    intro j
    exact finsum_shift_sub (fun x => c x j * f x) (coordVec j)
  unfold op
  rw [finsum_add_distrib h1 (fs_sum Finset.univ (fun j => fs_add (hA j) (hB j))),
    finsum_sum_comm _ _ (fun j _ => fs_add (hA j) (hB j))]
  simp_rw [finsum_add_distrib (hA _) (hB _), hA', hB']
  have hC : ∀ j : Fin 3, (fun x => c (x - coordVec j) j * f x).HasFiniteSupport := fun j => hf.mul_right _
  have hD : ∀ j : Fin 3, (fun x => c x j * f x).HasFiniteSupport := fun j => hf.mul_right _
  simp_rw [← finsum_add_distrib (hC _) (hD _)]
  rw [← finsum_sum_comm _ _ (fun j _ => fs_add (hC j) (hD j)),
    ← finsum_add_distrib h1 (fs_sum Finset.univ (fun j => fs_add (hC j) (hD j)))]
  refine finsum_congr fun x => ?_
  simp only [Cond.degree, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  ring

/-- The pairing `∑_x (S f)(x) g(x)` written bond by bond. -/
lemma finsum_op_mul (c : Cond) (f : Site → ℝ) {g : Site → ℝ} (hg : g.HasFiniteSupport) :
    ∑ᶠ x, op c f x * g x = ∑ᶠ x, (1 - c.degree x) * f x * g x +
      ∑ j, (∑ᶠ x, c x j * f (x + coordVec j) * g x + ∑ᶠ x, c x j * f x * g (x + coordVec j)) := by
  have h1 : (fun x => (1 - c.degree x) * f x * g x).HasFiniteSupport := hg.mul_right _
  have hA : ∀ j : Fin 3, (fun x => c x j * f (x + coordVec j) * g x).HasFiniteSupport := fun j =>
    hg.mul_right _
  have hB : ∀ j : Fin 3, (fun x => c (x - coordVec j) j * f (x - coordVec j) * g x).HasFiniteSupport :=
    fun j => hg.mul_right _
  have hB' : ∀ j : Fin 3, ∑ᶠ x, c (x - coordVec j) j * f (x - coordVec j) * g x =
      ∑ᶠ x, c x j * f x * g (x + coordVec j) := by
    intro j
    rw [← finsum_shift (fun x => c (x - coordVec j) j * f (x - coordVec j) * g x) (coordVec j)]
    simp
  have e : ∀ x, op c f x * g x = (1 - c.degree x) * f x * g x +
      ∑ j, (c x j * f (x + coordVec j) * g x + c (x - coordVec j) j * f (x - coordVec j) * g x) := by
    intro x
    simp only [op, add_mul, Finset.sum_mul]
  simp_rw [e]
  rw [finsum_add_distrib h1 (fs_sum Finset.univ (fun j => fs_add (hA j) (hB j))),
    finsum_sum_comm _ _ (fun j _ => fs_add (hA j) (hB j))]
  simp_rw [finsum_add_distrib (hA _) (hB _), hB']

/-- The walk is self-adjoint on finitely supported functions. -/
lemma finsum_op_mul_comm (c : Cond) {f g : Site → ℝ} (hf : f.HasFiniteSupport) (hg : g.HasFiniteSupport) :
    ∑ᶠ x, op c f x * g x = ∑ᶠ x, f x * op c g x := by
  simp_rw [mul_comm (f _) (op c g _)]
  rw [finsum_op_mul c f hg, finsum_op_mul c g hf]
  congr 1
  · exact finsum_congr fun x => by ring
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [add_comm]
    congr 1 <;> exact finsum_congr fun x => by ring

end QD.Lib.WalkOps
