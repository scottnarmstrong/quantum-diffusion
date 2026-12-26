module

public import QD.Defs.M1.Walk
public import QD.Defs.Background.Walk
public import QD.Lib.Walk
public import QD.Lib.Box
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Library: the walk of a box is the folding of a walk on `ℤ³`

The reflected bonds of the folded walk receive the conductance `c_*`; this is enough for the lifting identity and keeps the
folded walk lazy and elliptic (proof of Lemma 5.5).
-/

@[expose] public section

namespace QD.Lib.Folding

open QD.Lib.Box

open Finset

/-- One coordinate of the folding onto `{lo, …, hi}`. -/
def fc (lo hi t : ℤ) : ℤ :=
  foldCoord (lo - 1) (hi - lo + 1).toNat t

lemma fc_eq {lo hi : ℤ} (h : lo ≤ hi) (t : ℤ) :
    fc lo hi t = if (t - lo) % (2 * (hi - lo + 1)) < hi - lo + 1 then lo + (t - lo) % (2 * (hi - lo + 1))
      else lo + 2 * (hi - lo + 1) - 1 - (t - lo) % (2 * (hi - lo + 1)) := by
  have hn : (((hi - lo + 1).toNat : ℕ) : ℤ) = hi - lo + 1 := Int.toNat_of_nonneg (by omega)
  unfold fc foldCoord
  simp only [hn, sub_add_cancel]
  split_ifs <;> omega

lemma emod_shift {m : ℤ} (a d : ℤ) (h0 : 0 ≤ a % m + d) (h1 : a % m + d < m) :
    (a + d) % m = a % m + d := by
  have : a + d = (a % m + d) + m * (a / m) := by
    have := Int.emod_add_mul_ediv a m
    omega
  rw [this, Int.add_mul_emod_self_left, Int.emod_eq_of_lt h0 h1]

lemma fc_mem {lo hi : ℤ} (h : lo ≤ hi) (t : ℤ) : lo ≤ fc lo hi t ∧ fc lo hi t ≤ hi := by
  have h0 := Int.emod_nonneg (t - lo) (b := 2 * (hi - lo + 1)) (by omega)
  have h1 := Int.emod_lt_of_pos (t - lo) (b := 2 * (hi - lo + 1)) (by omega)
  rw [fc_eq h]
  split_ifs <;> omega

lemma fc_nbr {lo hi : ℤ} (h : lo ≤ hi) (t : ℤ) :
    (fc lo hi (t + 1) = min hi (fc lo hi t + 1) ∧ fc lo hi (t - 1) = max lo (fc lo hi t - 1)) ∨
      (fc lo hi (t + 1) = max lo (fc lo hi t - 1) ∧ fc lo hi (t - 1) = min hi (fc lo hi t + 1)) := by
  have hm : 0 < 2 * (hi - lo + 1) := by omega
  have h0 := Int.emod_nonneg (t - lo) (b := 2 * (hi - lo + 1)) (by omega)
  have h1 := Int.emod_lt_of_pos (t - lo) hm
  have hp : (t + 1 - lo) % (2 * (hi - lo + 1)) =
      if (t - lo) % (2 * (hi - lo + 1)) + 1 = 2 * (hi - lo + 1) then 0 else (t - lo) % (2 * (hi - lo + 1)) + 1 := by
    rw [show t + 1 - lo = (t - lo) + 1 by ring]
    split_ifs with hc
    · rw [← Int.emod_add_emod, hc, Int.emod_self]
    · exact emod_shift _ _ (by omega) (by omega)
  have hq : (t - 1 - lo) % (2 * (hi - lo + 1)) =
      if (t - lo) % (2 * (hi - lo + 1)) = 0 then 2 * (hi - lo + 1) - 1 else (t - lo) % (2 * (hi - lo + 1)) - 1 := by
    rw [show t - 1 - lo = (t - lo) + (-1) by ring]
    split_ifs with hc
    · rw [← Int.emod_add_emod, hc, zero_add, ← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
      ring
    · exact emod_shift _ _ (by omega) (by omega)
  rw [fc_eq h, fc_eq h, fc_eq h, hp, hq]
  generalize (t - lo) % (2 * (hi - lo + 1)) = u at *
  split_ifs <;> omega

lemma fc_id {lo hi t : ℤ} (h0 : lo ≤ t) (h1 : t ≤ hi) : fc lo hi t = t := by
  rw [fc_eq (h0.trans h1), Int.emod_eq_of_lt (by omega) (by omega)]
  split_ifs <;> omega

lemma fc_lip {lo hi : ℤ} (h : lo ≤ hi) (s t : ℤ) : (fc lo hi t - fc lo hi s).natAbs ≤ (t - s).natAbs := by
  have step : ∀ u, (fc lo hi (u + 1) - fc lo hi u).natAbs ≤ 1 := by
    intro u
    have := fc_mem h u
    rcases fc_nbr h u with ⟨h1, -⟩ | ⟨h1, -⟩ <;> omega
  have up : ∀ (a : ℤ) (d : ℕ), (fc lo hi (a + d) - fc lo hi a).natAbs ≤ d := by
    intro a d
    induction d with
    | zero => simp
    | succ d ih =>
      have := step (a + d)
      rw [Nat.cast_succ, ← add_assoc]
      omega
  rcases le_total s t with hst | hst
  · have := up s (t - s).toNat
    rw [show s + ((t - s).toNat : ℤ) = t by omega] at this
    omega
  · have := up t (s - t).toNat
    rw [show t + ((s - t).toNat : ℤ) = s by omega] at this
    omega

/-! ### The folded walk -/

/-- The folding of `ℤ³` onto `box lo hi`. -/
def phi (lo hi x : Fin 3 → ℤ) : Fin 3 → ℤ :=
  fun i => fc (lo i) (hi i) (x i)

/-- The conductances of the folded walk. -/
noncomputable def fcond (cf : Cond) (cstar : ℝ) (lo hi : Fin 3 → ℤ) : Cond :=
  fun x j => if phi lo hi x = phi lo hi (x + coordVec j) then cstar
    else cf.bond (phi lo hi x) (phi lo hi (x + coordVec j))

lemma add_coordVec (x : Fin 3 → ℤ) (j : Fin 3) : x + coordVec j = Function.update x j (x j + 1) := by
  funext i
  unfold coordVec
  by_cases h : i = j
  · subst h
    simp
  · simp [h]

lemma sub_coordVec (x : Fin 3 → ℤ) (j : Fin 3) : x - coordVec j = Function.update x j (x j - 1) := by
  funext i
  unfold coordVec
  by_cases h : i = j
  · subst h
    simp
  · simp [h]

lemma phi_update (lo hi x : Fin 3 → ℤ) (j : Fin 3) (t : ℤ) :
    phi lo hi (Function.update x j t) = Function.update (phi lo hi x) j (fc (lo j) (hi j) t) := by
  funext i
  unfold phi
  by_cases h : i = j
  · subst h
    simp
  · simp [h]

lemma bond_up (cf : Cond) (v : Fin 3 → ℤ) (j : Fin 3) : cf.bond v (v + coordVec j) = cf v j := by
  have h1 : ∀ i : Fin 3, (v + coordVec j = v + coordVec i) ↔ i = j := by
    intro i
    constructor
    · intro h
      have := congrFun (add_left_cancel h) i
      unfold coordVec at this
      by_contra hne
      rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at this
      exact one_ne_zero this.symm
    · rintro rfl
      rfl
  have h2 : ∀ i : Fin 3, v ≠ v + coordVec j + coordVec i := by
    intro i h
    have := congrFun h i
    unfold coordVec at this
    rw [Pi.add_apply, Pi.add_apply, Pi.single_eq_same, Pi.single_apply] at this
    split_ifs at this <;> omega
  unfold Cond.bond
  simp only [h1, h2, ite_false, add_zero, sum_ite_eq', mem_univ, ite_true]

lemma bond_down (cf : Cond) (v : Fin 3 → ℤ) (j : Fin 3) : cf.bond v (v - coordVec j) = cf (v - coordVec j) j := by
  rw [Lib.Walk.bond_comm]
  conv_lhs => arg 3; rw [← sub_add_cancel v (coordVec j)]
  rw [bond_up]

lemma bond_self (cf : Cond) (v : Fin 3 → ℤ) : cf.bond v v = 0 := by
  have h : ∀ i : Fin 3, v ≠ v + coordVec i := by
    intro i h
    have := congrFun h i
    unfold coordVec at this
    rw [Pi.add_apply, Pi.single_eq_same] at this
    omega
  unfold Cond.bond
  simp [h]

section Folded

variable {cf : Cond} {cstar : ℝ} {lo hi : Fin 3 → ℤ}
  (hlo : lo ≤ hi) (hc0 : 0 < cstar) (hell : ∀ x j, cstar ≤ cf x j) (hdeg : ∀ x, cf.degree x ≤ 1 / 2)
include hlo

/-- The bonds from the image of `x` in the two directions of the coordinate `j`. -/
lemma phi_nbr (x : Fin 3 → ℤ) (j : Fin 3) :
    let v := phi lo hi x
    let up := Function.update v j (min (hi j) (v j + 1))
    let dn := Function.update v j (max (lo j) (v j - 1))
    (phi lo hi (x + coordVec j) = up ∧ phi lo hi (x - coordVec j) = dn) ∨
      (phi lo hi (x + coordVec j) = dn ∧ phi lo hi (x - coordVec j) = up) := by
  intro v up dn
  rw [add_coordVec, sub_coordVec, phi_update, phi_update]
  rcases fc_nbr (hlo j) (x j) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    rw [h1, h2]
    exact ⟨rfl, rfl⟩
  · right
    rw [h1, h2]
    exact ⟨rfl, rfl⟩

omit hlo in
lemma fcond_down (x : Fin 3 → ℤ) (j : Fin 3) :
    fcond cf cstar lo hi (x - coordVec j) j =
      if phi lo hi x = phi lo hi (x - coordVec j) then cstar
        else cf.bond (phi lo hi x) (phi lo hi (x - coordVec j)) := by
  unfold fcond
  rw [sub_add_cancel]
  simp only [eq_comm, Lib.Walk.bond_comm]

include hc0 hell

lemma le_fcond (x : Fin 3 → ℤ) (j : Fin 3) : cstar ≤ fcond cf cstar lo hi x j := by
  unfold fcond
  split_ifs with h
  · exact le_rfl
  have hm := fc_mem (hlo j) (x j)
  have h0 : ∀ y j, 0 ≤ cf y j := fun y j => hc0.le.trans (hell y j)
  have key : phi lo hi (x + coordVec j) = phi lo hi x + coordVec j ∨
      phi lo hi (x + coordVec j) = phi lo hi x - coordVec j := by
    have e : phi lo hi (x + coordVec j) = Function.update (phi lo hi x) j (fc (lo j) (hi j) (x j + 1)) := by
      rw [add_coordVec, phi_update]
    have hne : fc (lo j) (hi j) (x j + 1) ≠ fc (lo j) (hi j) (x j) := by
      intro hc
      apply h
      rw [e, hc]
      exact (Function.update_eq_self j _).symm
    have : fc (lo j) (hi j) (x j + 1) = fc (lo j) (hi j) (x j) + 1 ∨
        fc (lo j) (hi j) (x j + 1) = fc (lo j) (hi j) (x j) - 1 := by
      rcases fc_nbr (hlo j) (x j) with ⟨h1, -⟩ | ⟨h1, -⟩ <;> omega
    rcases this with h1 | h1
    · left
      rw [e, add_coordVec, h1]
      rfl
    · right
      rw [e, sub_coordVec, h1]
      rfl
  rcases key with k | k
  · rw [k, bond_up]
    exact hell _ _
  · rw [k, bond_down]
    exact hell _ _

omit hc0 in
lemma fcond_degree (hdeg : ∀ x, cf.degree x ≤ 1 / 2) (x : Fin 3 → ℤ) : (fcond cf cstar lo hi).degree x ≤ 1 / 2 := by
  refine le_trans ?_ (hdeg (phi lo hi x))
  unfold Cond.degree
  refine sum_le_sum fun j _ => ?_
  set v := phi lo hi x with hv
  let g : (Fin 3 → ℤ) → ℝ := fun w => if v = w then cstar else cf.bond v w
  have hm : lo j ≤ v j ∧ v j ≤ hi j := fc_mem (hlo j) (x j)
  have gup : g (Function.update v j (min (hi j) (v j + 1))) ≤ cf v j := by
    rcases lt_or_ge (v j) (hi j) with hh | hh
    · have e : Function.update v j (min (hi j) (v j + 1)) = v + coordVec j := by
        rw [add_coordVec, min_eq_right (by omega)]
      have hne : v ≠ v + coordVec j := by
        intro hc
        have := congrFun hc j
        rw [add_coordVec, Function.update_self] at this
        omega
      simp only [g, e, hne, ite_false, bond_up]
      exact le_rfl
    · have e : Function.update v j (min (hi j) (v j + 1)) = v := by
        rw [min_eq_left (by omega), show hi j = v j by omega, Function.update_eq_self]
      simp only [g, e, ite_true]
      exact hell _ _
  have gdn : g (Function.update v j (max (lo j) (v j - 1))) ≤ cf (v - coordVec j) j := by
    rcases lt_or_ge (lo j) (v j) with hh | hh
    · have e : Function.update v j (max (lo j) (v j - 1)) = v - coordVec j := by
        rw [sub_coordVec, max_eq_right (by omega)]
      have hne : v ≠ v - coordVec j := by
        intro hc
        have := congrFun hc j
        rw [sub_coordVec, Function.update_self] at this
        omega
      simp only [g, e, hne, ite_false, bond_down]
      exact le_rfl
    · have e : Function.update v j (max (lo j) (v j - 1)) = v := by
        rw [max_eq_left (by omega), show lo j = v j by omega, Function.update_eq_self]
      simp only [g, e, ite_true]
      exact hell _ _
  have e1 : fcond cf cstar lo hi x j = g (phi lo hi (x + coordVec j)) := rfl
  have e2 : fcond cf cstar lo hi (x - coordVec j) j = g (phi lo hi (x - coordVec j)) := fcond_down x j
  rw [e1, e2]
  rcases phi_nbr hlo x j with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
    exact add_le_add gup gdn
  · rw [h1, h2, add_comm]
    exact add_le_add gup gdn

end Folded

/-! ### The lifting identity -/

/-- A sum of the conductances from `v` against `g` over a finite set of sites, one bond at a time. -/
lemma sum_bond_mul (cf : Cond) (s : Finset (Fin 3 → ℤ)) (v : Fin 3 → ℤ) (g : (Fin 3 → ℤ) → ℝ) :
    ∑ w ∈ s, cf.bond v w * g w =
      ∑ j : Fin 3, ((if v + coordVec j ∈ s then cf v j * g (v + coordVec j) else 0) +
        (if v - coordVec j ∈ s then cf (v - coordVec j) j * g (v - coordVec j) else 0)) := by
  unfold Cond.bond
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  have h2 : ∀ w : Fin 3 → ℤ, (v = w + coordVec j) ↔ w = v - coordVec j := by
    intro w
    rw [eq_sub_iff_add_eq, eq_comm]
  simp only [h2, add_mul, ite_mul, zero_mul]
  rw [sum_add_distrib, sum_ite_eq', sum_ite_eq']

lemma walk_step (c : Cond) (x : Fin 3 → ℤ) (g : (Fin 3 → ℤ) → ℝ) :
    ∑ z ∈ box (x - 1) (x + 1), walk c x z * g z =
      g x + ∑ j : Fin 3, (c x j * (g (x + coordVec j) - g x) +
        c (x - coordVec j) j * (g (x - coordVec j) - g x)) := by
  have hx : x ∈ box (x - 1) (x + 1) := by
    rw [mem_box_iff]
    intro i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.one_apply]
    omega
  have hc : ∀ (j : Fin 3) (i : Fin 3), coordVec j i = 0 ∨ coordVec j i = 1 := by
    intro j i
    unfold coordVec
    rw [Pi.single_apply]
    split_ifs <;> simp
  have hp : ∀ j : Fin 3, x + coordVec j ∈ box (x - 1) (x + 1) ∧ x - coordVec j ∈ box (x - 1) (x + 1) := by
    intro j
    simp only [mem_box_iff, Pi.sub_apply, Pi.add_apply, Pi.one_apply]
    constructor <;> intro i <;> rcases hc j i with h | h <;> omega
  have h1 : ∀ z, walk c x z * g z = (if x = z then (1 - c.degree x) * g x else 0) + c.bond x z * g z := by
    intro z
    unfold walk
    split_ifs with h
    · subst h
      rw [bond_self]
      ring
    · ring
  simp_rw [h1]
  rw [sum_add_distrib, sum_ite_eq, ite_eq_left hx, sum_bond_mul]
  simp only [fun j => (hp j).1, fun j => (hp j).2, ite_true]
  unfold Cond.degree
  simp only [Fin.sum_univ_three]
  ring

section Lift

variable {cf : Cond} {cstar : ℝ} {lo hi : Fin 3 → ℤ} (hlo : lo ≤ hi)
include hlo

/-- One step: `S̃(u ∘ φ) = (S u) ∘ φ`. -/
lemma lift_step (u : (Fin 3 → ℤ) → ℝ) (x : Fin 3 → ℤ) (v : box lo hi) (hv : phi lo hi x = v.1) :
    ∑ z ∈ box (x - 1) (x + 1), walk (fcond cf cstar lo hi) x z * u (phi lo hi z) =
      ∑ w : box lo hi, walkMatrix cf (box lo hi) v w * u w.1 := by
  set F : (Fin 3 → ℤ) → ℝ := fun w => cf.bond v.1 w * (u w - u v.1) with hF
  have hF0 : F v.1 = 0 := by simp [hF]
  have hrhs : ∑ w : box lo hi, walkMatrix cf (box lo hi) v w * u w.1 = u v.1 + ∑ w ∈ box lo hi, F w := by
    have h1 : ∀ w : box lo hi, walkMatrix cf (box lo hi) v w * u w.1 =
        walkMatrix cf (box lo hi) v w * u v.1 + F w.1 := by
      intro w
      by_cases h : v = w
      · subst h
        rw [hF0, add_zero]
      · have : walkMatrix cf (box lo hi) v w = cf.bond v.1 w.1 := by
          unfold walkMatrix
          rw [ite_eq_right h]
        rw [this, hF]
        ring
    simp_rw [h1]
    rw [sum_add_distrib, ← sum_mul, Lib.Walk.walkMatrix_row_sum, one_mul, sum_coe_sort]
  rw [hrhs, walk_step (fcond cf cstar lo hi) x (fun z => u (phi lo hi z)), hv]
  congr 1
  have hsum : ∑ w ∈ box lo hi, F w = ∑ j : Fin 3,
      (F (Function.update v.1 j (min (hi j) (v.1 j + 1))) + F (Function.update v.1 j (max (lo j) (v.1 j - 1)))) := by
    have h0 := sum_bond_mul cf (box lo hi) v.1 (fun w => u w - u v.1)
    refine h0.trans (sum_congr rfl fun j _ => ?_)
    have hvm := (mem_box_iff _ _ _).1 v.2
    have hj := hvm j
    have hup : (if v.1 + coordVec j ∈ box lo hi then cf v.1 j * (u (v.1 + coordVec j) - u v.1) else 0) =
        F (Function.update v.1 j (min (hi j) (v.1 j + 1))) := by
      split_ifs with h
      · have h2 := (mem_box_iff _ _ _).1 h j
        rw [add_coordVec, Function.update_self] at h2
        rw [min_eq_right h2.2, ← add_coordVec, hF]
        simp only [bond_up]
      · have h2 : v.1 j = hi j := by
          by_contra hne
          apply h
          rw [mem_box_iff]
          intro i
          rw [add_coordVec]
          by_cases hi' : i = j
          · subst hi'
            rw [Function.update_self]
            omega
          · rw [Function.update_of_ne hi']
            exact hvm i
        rw [min_eq_left (by omega), ← h2, Function.update_eq_self, hF0]
    have hdn : (if v.1 - coordVec j ∈ box lo hi then cf (v.1 - coordVec j) j * (u (v.1 - coordVec j) - u v.1)
        else 0) = F (Function.update v.1 j (max (lo j) (v.1 j - 1))) := by
      split_ifs with h
      · have h2 := (mem_box_iff _ _ _).1 h j
        rw [sub_coordVec, Function.update_self] at h2
        rw [max_eq_right h2.1, ← sub_coordVec, hF]
        simp only [bond_down]
      · have h2 : v.1 j = lo j := by
          by_contra hne
          apply h
          rw [mem_box_iff]
          intro i
          rw [sub_coordVec]
          by_cases hi' : i = j
          · subst hi'
            rw [Function.update_self]
            omega
          · rw [Function.update_of_ne hi']
            exact hvm i
        rw [max_eq_left (by omega), ← h2, Function.update_eq_self, hF0]
    rw [hup, hdn]
  rw [hsum]
  refine sum_congr rfl fun j _ => ?_
  have key : ∀ (a : ℝ) (w : Fin 3 → ℤ), a = (if v.1 = w then cstar else cf.bond v.1 w) →
      a * (u w - u v.1) = F w := by
    intro a w ha
    rw [ha, hF]
    split_ifs with h
    · rw [← h]
      ring
    · rfl
  have k1 := key (fcond cf cstar lo hi x j) (phi lo hi (x + coordVec j)) (by rw [← hv]; rfl)
  have k2 := key (fcond cf cstar lo hi (x - coordVec j) j) (phi lo hi (x - coordVec j))
    (by rw [← hv]; exact fcond_down x j)
  have hn := phi_nbr hlo x j
  rw [hv] at hn
  rw [k1, k2]
  rcases hn with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, add_comm]

end Lift

end QD.Lib.Folding
