module

public import QD.Defs.M1.Walk
public import QD.Statements.Background.DelmotteHeatKernel
public import QD.Lib.Walk
public import QD.Lib.Box
public import QD.Lib.Folding
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Step 2 of Lemma 5.5: the walk of a box is the folding of a walk on `ℤ³`

The reflected bonds of the folded walk receive the conductance `c_*`; this is enough for the lifting identity and keeps the
folded walk lazy and elliptic.
-/

public section

namespace QD.M1Walk

open QD.Lib.Box QD.Lib.Folding

open Finset

lemma fc_preimage {lo hi : ℤ} (h : lo ≤ hi) {t y : ℤ} (ht : fc lo hi t = y) :
    (t - lo) % (2 * (hi - lo + 1)) = y - lo ∨
      (t - lo) % (2 * (hi - lo + 1)) = 2 * (hi - lo + 1) - 1 - (y - lo) := by
  rw [fc_eq h] at ht
  split_ifs at ht <;> omega

/-! ### Gaussian sums over an arithmetic progression -/

lemma sum_exp_neg_mul_le {β : ℝ} (hβ : 0 < β) (N : ℕ) :
    ∑ j ∈ range N, Real.exp (-(β * j)) ≤ 1 + 1 / β := by
  have hr1 : Real.exp (-β) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  have e : ∀ j : ℕ, Real.exp (-(β * j)) = Real.exp (-β) ^ j := by
    intro j
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  simp_rw [e]
  have h1 : Real.exp (-β) ≤ (1 + β)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp β])
  have h2 : (∑ j ∈ range N, Real.exp (-β) ^ j) * (1 - Real.exp (-β)) ≤ 1 := by
    rw [geom_sum_mul_neg]
    linarith [pow_nonneg (Real.exp_pos (-β)).le N]
  have h3 : β / (1 + β) ≤ 1 - Real.exp (-β) := by
    have : β / (1 + β) = 1 - (1 + β)⁻¹ := by
      field_simp
      ring
    linarith
  have h4 : (∑ j ∈ range N, Real.exp (-β) ^ j) * (β / (1 + β)) ≤ 1 :=
    (mul_le_mul_of_nonneg_left h3 (sum_nonneg fun _ _ => pow_nonneg (Real.exp_pos _).le _)).trans h2
  have h5 : 1 + 1 / β = 1 / (β / (1 + β)) := by
    field_simp
    ring
  rw [h5, le_div_iff₀ (by positivity)]
  exact h4

lemma sum_gauss_le {a : ℝ} (ha : 0 < a) (N : ℕ) :
    ∑ j ∈ range N, Real.exp (-(a * (j : ℝ) ^ 2)) ≤ Real.exp (1 / 4) * (1 + 1 / √a) := by
  have hs : 0 < √a := Real.sqrt_pos.2 ha
  refine le_trans (sum_le_sum fun j _ => ?_)
    (le_of_eq_of_le (mul_sum (range N) (fun j : ℕ => Real.exp (-(√a * j))) (Real.exp (1 / 4))).symm
      (mul_le_mul_of_nonneg_left (sum_exp_neg_mul_le hs N) (Real.exp_pos _).le))
  rw [← Real.exp_add, Real.exp_le_exp]
  have e : a * (j : ℝ) ^ 2 = (√a * j) ^ 2 := by rw [mul_pow, Real.sq_sqrt ha.le]
  nlinarith [sq_nonneg (√a * (j : ℝ) - 1 / 2)]

lemma sum_preimage_le {lo hi : ℤ} (h : lo ≤ hi) (x y : ℤ) (k : ℕ) {β : ℝ} (hβ : 0 < β) :
    ∑ t ∈ (Icc (x - k) (x + k)).filter (fun t => fc lo hi t = y), Real.exp (-(β * ((x - t : ℤ) : ℝ) ^ 2)) ≤
      4 * (Real.exp (1 / 4) * (1 + 1 / (2 * ((hi - lo + 1 : ℤ) : ℝ) * √β))) := by
  set m : ℕ := (2 * (hi - lo + 1)).toNat with hm
  have hmz : (m : ℤ) = 2 * (hi - lo + 1) := Int.toNat_of_nonneg (by omega)
  have hmr : (m : ℝ) = 2 * ((hi - lo + 1 : ℤ) : ℝ) := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hmz
    push_cast at this ⊢
    exact this
  have hm0 : 0 < m := by omega
  set T := (Icc (x - k) (x + k)).filter (fun t => fc lo hi t = y) with hT
  let code : ℤ → Bool × Bool × ℕ := fun t =>
    (decide (x ≤ t), decide ((t - lo) % (2 * (hi - lo + 1)) = y - lo), (t - x).natAbs / m)
  have hinj : Set.InjOn code T := by
    intro t ht t' ht' he
    simp only [code, Prod.mk.injEq, decide_eq_decide] at he
    obtain ⟨hs, hr, hq⟩ := he
    have p := fc_preimage h (mem_filter.1 ht).2
    have p' := fc_preimage h (mem_filter.1 ht').2
    have hres : (t - lo) % (m : ℤ) = (t' - lo) % (m : ℤ) := by
      rw [hmz]
      omega
    have hdvd : (m : ℤ) ∣ (t' - lo) - (t - lo) := Int.ModEq.dvd hres
    have e1 := Nat.div_add_mod (t - x).natAbs m
    have e2 := Nat.div_add_mod (t' - x).natAbs m
    have l1 := Nat.mod_lt (t - x).natAbs hm0
    have l2 := Nat.mod_lt (t' - x).natAbs hm0
    rw [hq] at e1
    have hlt : ((t' - lo) - (t - lo)).natAbs < (m : ℤ).natAbs := by
      rw [Int.natAbs_natCast]
      omega
    have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd hlt
    omega
  have hle : ∀ t ∈ T, Real.exp (-(β * ((x - t : ℤ) : ℝ) ^ 2)) ≤
      Real.exp (-(β * (m : ℝ) ^ 2 * (((t - x).natAbs / m : ℕ) : ℝ) ^ 2)) := by
    intro t _
    rw [Real.exp_le_exp, neg_le_neg_iff, mul_assoc, ← mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ hβ.le
    have h1 : m * ((t - x).natAbs / m) ≤ (t - x).natAbs := Nat.mul_div_le _ _
    have h2 : (m : ℝ) * (((t - x).natAbs / m : ℕ) : ℝ) ≤ ((t - x).natAbs : ℝ) := by exact_mod_cast h1
    have h3 : (((t - x).natAbs : ℕ) : ℝ) ^ 2 = ((x - t : ℤ) : ℝ) ^ 2 := by
      rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
      push_cast
      ring
    rw [← h3]
    exact pow_le_pow_left₀ (by positivity) h2 2
  set N := T.sup (fun t => (t - x).natAbs / m) + 1 with hN
  have hmaps : T.image code ⊆ (univ : Finset Bool) ×ˢ (univ : Finset Bool) ×ˢ range N := by
    intro p hp
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hp
    simp only [code, mem_product, mem_univ, true_and, mem_range, hN]
    exact Nat.lt_succ_of_le (le_sup (f := fun t => (t - x).natAbs / m) ht)
  have ha : 0 < β * (m : ℝ) ^ 2 := by
    have : (0 : ℝ) < m := by exact_mod_cast hm0
    positivity
  have hsqrt : √(β * (m : ℝ) ^ 2) = 2 * ((hi - lo + 1 : ℤ) : ℝ) * √β := by
    rw [Real.sqrt_mul hβ.le, Real.sqrt_sq (Nat.cast_nonneg _), hmr, mul_comm]
  let g : Bool × Bool × ℕ → ℝ := fun p => Real.exp (-(β * (m : ℝ) ^ 2 * (p.2.2 : ℝ) ^ 2))
  calc ∑ t ∈ T, Real.exp (-(β * ((x - t : ℤ) : ℝ) ^ 2)) ≤ ∑ t ∈ T, g (code t) := sum_le_sum hle
    _ = ∑ p ∈ T.image code, g p := (sum_image hinj).symm
    _ ≤ ∑ p ∈ (univ : Finset Bool) ×ˢ (univ : Finset Bool) ×ˢ range N, g p :=
        sum_le_sum_of_subset_of_nonneg hmaps fun _ _ _ => (Real.exp_pos _).le
    _ = 4 * ∑ j ∈ range N, Real.exp (-(β * (m : ℝ) ^ 2 * (j : ℝ) ^ 2)) := by
        simp only [g, sum_product, sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ _ := by
        rw [← hsqrt]
        exact mul_le_mul_of_nonneg_left (sum_gauss_le ha N) (by norm_num)

lemma walkPow_support (c : Cond) (k : ℕ) (x y : Fin 3 → ℤ) (h : walkPow c k x y ≠ 0) :
    y ∈ box (x - fun _ => (k : ℤ)) (x + fun _ => (k : ℤ)) := by
  induction k generalizing x with
  | zero =>
    unfold walkPow at h
    split_ifs at h with hxy
    · subst hxy
      rw [mem_box_iff]
      intro i
      simp
    · exact absurd rfl h
  | succ k ih =>
    rw [walkPow] at h
    obtain ⟨z, hz, hne⟩ := exists_ne_zero_of_sum_ne_zero h
    have h2 := (mem_box_iff _ _ _).1 (ih z (right_ne_zero_of_mul hne))
    rw [mem_box_iff] at hz ⊢
    intro i
    have a := hz i
    have b := h2 i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.one_apply] at a b ⊢
    push_cast
    omega

section Lift

variable {cf : Cond} {cstar : ℝ} {lo hi : Fin 3 → ℤ} (hlo : lo ≤ hi)
include hlo

lemma lift_pow (u : (Fin 3 → ℤ) → ℝ) (k : ℕ) (x : Fin 3 → ℤ) (v : box lo hi) (hv : phi lo hi x = v.1) :
    ∑ z ∈ box (x - fun _ => (k : ℤ)) (x + fun _ => (k : ℤ)),
        walkPow (fcond cf cstar lo hi) k x z * u (phi lo hi z) =
      ∑ w : box lo hi, (walkMatrix cf (box lo hi) ^ k) v w * u w.1 := by
  induction k generalizing x v with
  | zero =>
    have e : box (x - fun _ => ((0 : ℕ) : ℤ)) (x + fun _ => ((0 : ℕ) : ℤ)) = {x} := by
      have z : (fun _ : Fin 3 => ((0 : ℕ) : ℤ)) = 0 := by
        funext i
        simp
      rw [z, sub_zero, add_zero]
      exact Icc_self x
    rw [e, sum_singleton]
    simp [walkPow, hv, Matrix.one_apply]
  | succ k ih =>
    have hz : ∀ z ∈ box (x - 1) (x + 1),
        ∑ y ∈ box (x - fun _ => ((k + 1 : ℕ) : ℤ)) (x + fun _ => ((k + 1 : ℕ) : ℤ)),
          walkPow (fcond cf cstar lo hi) k z y * u (phi lo hi y) =
        ∑ w : box lo hi, (walkMatrix cf (box lo hi) ^ k) ⟨phi lo hi z, (mem_box_iff _ _ _).2
          fun i => fc_mem (hlo i) (z i)⟩ w * u w.1 := by
      intro z hz
      rw [← ih z ⟨phi lo hi z, _⟩ rfl]
      symm
      refine sum_subset ?_ ?_
      · intro y hy
        rw [mem_box_iff] at hz hy ⊢
        intro i
        have a := hz i
        have b := hy i
        simp only [Pi.sub_apply, Pi.add_apply, Pi.one_apply] at a b ⊢
        push_cast
        omega
      · intro y _ hy
        have : walkPow (fcond cf cstar lo hi) k z y = 0 := by
          by_contra hne
          exact hy (walkPow_support _ _ _ _ hne)
        rw [this, zero_mul]
    let U : (Fin 3 → ℤ) → ℝ := fun y => if h : y ∈ box lo hi then
      ∑ w : box lo hi, (walkMatrix cf (box lo hi) ^ k) ⟨y, h⟩ w * u w.1 else 0
    have hU : ∀ z, U (phi lo hi z) = ∑ w : box lo hi, (walkMatrix cf (box lo hi) ^ k) ⟨phi lo hi z,
        (mem_box_iff _ _ _).2 fun i => fc_mem (hlo i) (z i)⟩ w * u w.1 :=
      fun z => dite_eq_left _
    simp only [walkPow, sum_mul, mul_assoc]
    rw [sum_comm]
    have h1 : ∀ z ∈ box (x - 1) (x + 1),
        ∑ y ∈ box (x - fun _ => ((k + 1 : ℕ) : ℤ)) (x + fun _ => ((k + 1 : ℕ) : ℤ)),
          walk (fcond cf cstar lo hi) x z * (walkPow (fcond cf cstar lo hi) k z y * u (phi lo hi y)) =
        walk (fcond cf cstar lo hi) x z * U (phi lo hi z) := by
      intro z hz'
      rw [← mul_sum, hz z hz', hU]
    rw [sum_congr rfl h1, lift_step hlo U x v hv]
    have h2 : ∀ w : box lo hi, U w.1 = ∑ w' : box lo hi, (walkMatrix cf (box lo hi) ^ k) w w' * u w'.1 :=
      fun w => dite_eq_left w.2
    simp_rw [h2, mul_sum, pow_succ', Matrix.mul_apply, sum_mul]
    rw [sum_comm]
    simp only [mul_assoc]

end Lift

/-! ### The heat bound (5.10) -/

theorem heat (hD : QD.DelmotteHeatKernel.Stmt) (cstar : ℝ) (hc0 : 0 < cstar) (A : ℝ) (hA : 1 ≤ A) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ lo hi : Fin 3 → ℤ, ∀ n : ℕ, lo ≤ hi → 1 ≤ n → (∀ i, (n : ℝ) ≤ A * boxSide lo hi i) →
      ∀ cf : Cond, (∀ x j, cstar ≤ cf x j) → (∀ x, cf.degree x ≤ 1 / 2) →
      ∀ k : ℕ, 1 ≤ k → ∀ x y : box lo hi,
        (walkMatrix cf (box lo hi) ^ k) x y ≤
          C * ((1 + (k : ℝ)) ^ (-(3 / 2 : ℝ)) + (n : ℝ) ^ (-(3 : ℝ))) *
            Real.exp (-c * (supDist x.1 y.1 : ℝ) ^ 2 / k) := by
  obtain ⟨CD, cD, hCD, hcD, hD⟩ := hD cstar hc0
  set B : ℝ := 1 + A / (2 * √(cD / 6)) with hB
  set P : ℝ := 4 * Real.exp (1 / 4) * B with hP
  have hA0 : 0 < A := by linarith
  have hsq : 0 < √(cD / 6) := Real.sqrt_pos.2 (by positivity)
  have hB1 : 1 ≤ B := by
    have : 0 ≤ A / (2 * √(cD / 6)) := by positivity
    rw [hB]
    linarith
  have hP0 : 0 < P := by positivity
  refine ⟨CD * P ^ 3 * 4 * (2 : ℝ) ^ (3 / 2 : ℝ), cD / 2, by positivity, by positivity, ?_⟩
  intro lo hi n hlo hn hside cf hell hdeg k hk x y
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set ct := fcond cf cstar lo hi with hct
  have hxm := (mem_box_iff _ _ _).1 x.2
  have hphix : phi lo hi x.1 = x.1 := funext fun i => fc_id (hxm i).1 (hxm i).2
  -- the kernel of `S` as a sum over the preimages of `y`
  set T : Fin 3 → Finset ℤ := fun i =>
    (Icc (x.1 i - k) (x.1 i + k)).filter (fun t => fc (lo i) (hi i) t = y.1 i) with hT
  have hrep : (walkMatrix cf (box lo hi) ^ k) x y = ∑ z ∈ Fintype.piFinset T, walkPow ct k x.1 z := by
    have h := lift_pow (cf := cf) (cstar := cstar) hlo (fun w => if w = y.1 then 1 else 0) k x.1 x hphix
    have e1 : ∑ w : box lo hi, (walkMatrix cf (box lo hi) ^ k) x w * (if w.1 = y.1 then 1 else 0) =
        (walkMatrix cf (box lo hi) ^ k) x y := by
      simp
    rw [e1] at h
    rw [← h]
    simp only [mul_ite, mul_one, mul_zero]
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext z
    simp only [mem_filter, mem_box_iff, Fintype.mem_piFinset, hT, mem_Icc, funext_iff, phi, forall_and,
      Pi.sub_apply, Pi.add_apply]
  set D : ℝ := (supDist x.1 y.1 : ℝ) with hDdef
  set β : ℝ := cD / 6 / k with hβ
  have hβ0 : 0 < β := by positivity
  have hterm : ∀ z ∈ Fintype.piFinset T, walkPow ct k x.1 z ≤
      CD * (k : ℝ) ^ (-(3 / 2 : ℝ)) * Real.exp (-(cD / 2) * D ^ 2 / k) *
        ∏ i, Real.exp (-(β * ((x.1 i - z i : ℤ) : ℝ) ^ 2)) := by
    intro z hz
    refine (hD ct (fun x j => le_fcond hlo hc0 hell x j) (fun x => fcond_degree hlo hell hdeg x)
      k hk x.1 z).trans ?_
    rw [mul_assoc (CD * (k : ℝ) ^ (-(3 / 2 : ℝ)))]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hCD.le (Real.rpow_nonneg hk0.le _))
    rw [← Real.exp_sum, ← Real.exp_add, Real.exp_le_exp]
    set d : ℝ := (supDist x.1 z : ℝ) with hd
    have hDd : D ≤ d := by
      rw [hDdef, hd, Nat.cast_le]
      refine Finset.sup_le fun i hi' => ?_
      have hzi := (mem_filter.1 (Fintype.mem_piFinset.1 hz i)).2
      have h1 := fc_lip (hlo i) (z i) (x.1 i)
      rw [fc_id (hxm i).1 (hxm i).2, hzi] at h1
      exact h1.trans (le_sup (f := fun i => (x.1 i - z i).natAbs) hi')
    have hD0 : 0 ≤ D := Nat.cast_nonneg _
    have hcoord : ∀ i, ((x.1 i - z i : ℤ) : ℝ) ^ 2 ≤ d ^ 2 := by
      intro i
      have h1 : (x.1 i - z i).natAbs ≤ supDist x.1 z := le_sup (f := fun i => (x.1 i - z i).natAbs) (mem_univ i)
      have h2 : ((x.1 i - z i).natAbs : ℝ) ≤ d := by
        rw [hd]
        exact_mod_cast h1
      rw [Nat.cast_natAbs, Int.cast_abs] at h2
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    have hs : ∑ i, -(β * ((x.1 i - z i : ℤ) : ℝ) ^ 2) = -(β * ∑ i, ((x.1 i - z i : ℤ) : ℝ) ^ 2) := by
      rw [mul_sum, sum_neg_distrib]
    have hsum : ∑ i, ((x.1 i - z i : ℤ) : ℝ) ^ 2 ≤ 3 * d ^ 2 := by
      rw [Fin.sum_univ_three]
      linarith [hcoord 0, hcoord 1, hcoord 2]
    have hsq' : D ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ hD0 hDd 2
    have h3 : β * ∑ i, ((x.1 i - z i : ℤ) : ℝ) ^ 2 ≤ β * (3 * d ^ 2) := mul_le_mul_of_nonneg_left hsum hβ0.le
    have h4 : cD / 2 * D ^ 2 / k ≤ cD / 2 * d ^ 2 / k := by gcongr
    have h5 : cD * d ^ 2 / k = cD / 2 * d ^ 2 / k + β * (3 * d ^ 2) := by
      rw [hβ]
      ring
    have h6 : -(cD / 2) * D ^ 2 / k = -(cD / 2 * D ^ 2 / k) := by ring
    rw [hs, h6]
    linarith
  set q : ℝ := √k / n with hq
  have hq0 : 0 ≤ q := by positivity
  have hfac : ∀ i, ∑ t ∈ T i, Real.exp (-(β * ((x.1 i - t : ℤ) : ℝ) ^ 2)) ≤ P * (1 + q) := by
    intro i
    refine (sum_preimage_le (hlo i) (x.1 i) (y.1 i) k hβ0).trans ?_
    have hL : (n : ℝ) ≤ A * ((hi i - lo i + 1 : ℤ) : ℝ) := hside i
    set L : ℝ := ((hi i - lo i + 1 : ℤ) : ℝ) with hLdef
    have hL0 : 0 < L := by
      have : 0 < hi i - lo i + 1 := by
        have : lo i ≤ hi i := hlo i
        omega
      rw [hLdef]
      exact_mod_cast this
    have hsb : √β = √(cD / 6) / √k := by rw [hβ, Real.sqrt_div (by positivity)]
    have hk' : 0 < √(k : ℝ) := Real.sqrt_pos.2 hk0
    have h1 : 1 / (2 * L * √β) ≤ A / (2 * √(cD / 6)) * q := by
      have e : 1 / (2 * L * √β) = √k / (2 * √(cD / 6)) * (1 / L) := by
        rw [hsb]
        field_simp
      have h2 : 1 / L ≤ A / n := by
        rw [div_le_div_iff₀ hL0 hn0]
        linarith
      rw [e]
      refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_
      rw [hq]
      ring
    have h3 : 1 + 1 / (2 * L * √β) ≤ B * (1 + q) := by
      have h4 : 0 ≤ A / (2 * √(cD / 6)) := by positivity
      rw [hB]
      nlinarith
    rw [hP]
    have := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 4 * Real.exp (1 / 4) by positivity)
    linarith
  have hprod : ∑ z ∈ Fintype.piFinset T, ∏ i, Real.exp (-(β * ((x.1 i - z i : ℤ) : ℝ) ^ 2)) ≤
      (P * (1 + q)) ^ 3 := by
    rw [← prod_univ_sum T (fun i t => Real.exp (-(β * ((x.1 i - t : ℤ) : ℝ) ^ 2)))]
    refine (prod_le_prod₀ (fun i _ => sum_nonneg fun _ _ => (Real.exp_pos _).le) fun i _ => hfac i).trans_eq ?_
    rw [prod_const, card_univ, Fintype.card_fin]
  rw [hrep]
  refine (sum_le_sum hterm).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left hprod (mul_nonneg (mul_nonneg hCD.le (Real.rpow_nonneg hk0.le _))
    (Real.exp_pos _).le)).trans ?_
  have hcube : (1 + q) ^ 3 ≤ 4 * (1 + q ^ 3) := by
    nlinarith [mul_nonneg (show 0 ≤ 1 + q by positivity) (sq_nonneg (q - 1))]
  have hk32 : (k : ℝ) ^ (-(3 / 2 : ℝ)) = (√k ^ 3)⁻¹ := by
    rw [Real.rpow_neg hk0.le, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hk0.le]
    norm_num
  have hn3 : (n : ℝ) ^ (-(3 : ℝ)) = ((n : ℝ) ^ 3)⁻¹ := by
    rw [Real.rpow_neg hn0.le]
    norm_num
  have h1k : (k : ℝ) ^ (-(3 / 2 : ℝ)) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) * (1 + (k : ℝ)) ^ (-(3 / 2 : ℝ)) := by
    have h1 : (1 + (k : ℝ)) ≤ 2 * k := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have h2 := Real.rpow_le_rpow_of_nonpos (by positivity) h1 (show -(3 / 2 : ℝ) ≤ 0 by norm_num)
    rw [Real.mul_rpow (by norm_num) hk0.le] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (3 / 2))
    rwa [← mul_assoc, ← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero, one_mul] at h3
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
  have hkq : (k : ℝ) ^ (-(3 / 2 : ℝ)) * q ^ 3 = (n : ℝ) ^ (-(3 : ℝ)) := by
    have : 0 < √(k : ℝ) := Real.sqrt_pos.2 hk0
    rw [hk32, hn3, hq]
    field_simp
  have main : (k : ℝ) ^ (-(3 / 2 : ℝ)) * (1 + q) ^ 3 ≤
      4 * (2 : ℝ) ^ (3 / 2 : ℝ) * ((1 + (k : ℝ)) ^ (-(3 / 2 : ℝ)) + (n : ℝ) ^ (-(3 : ℝ))) := by
    refine (mul_le_mul_of_nonneg_left hcube (Real.rpow_nonneg hk0.le _)).trans ?_
    have h3 : (n : ℝ) ^ (-(3 : ℝ)) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (-(3 : ℝ)) :=
      le_mul_of_one_le_left (Real.rpow_nonneg hn0.le _) h2
    nlinarith
  have := mul_le_mul_of_nonneg_left main
    (show 0 ≤ CD * P ^ 3 * Real.exp (-(cD / 2) * D ^ 2 / k) by positivity)
  refine le_of_eq_of_le ?_ (this.trans_eq ?_)
  · rw [mul_pow]
    ring
  · ring

end QD.M1Walk
