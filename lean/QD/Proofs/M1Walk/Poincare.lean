module

public import QD.Defs.M1.Walk
public import QD.Lib.Walk
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Step 1 of Lemma 5.5: the Poincaré inequality on coordinate boxes
-/

public section

namespace QD.M1Walk

open Finset

variable {I : Fin 3 → Finset ℤ}

/-- Exchange the coordinates in `s` of two points. -/
def swapC (s : Finset (Fin 3)) (p : (Fin 3 → ℤ) × (Fin 3 → ℤ)) : (Fin 3 → ℤ) × (Fin 3 → ℤ) :=
  (s.piecewise p.2 p.1, s.piecewise p.1 p.2)

lemma swapC_swapC (s : Finset (Fin 3)) (p : (Fin 3 → ℤ) × (Fin 3 → ℤ)) : swapC s (swapC s p) = p := by
  unfold swapC
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
  · by_cases h : i ∈ s <;> simp [piecewise, h]

lemma swapC_mem (s : Finset (Fin 3)) (p : (Fin 3 → ℤ) × (Fin 3 → ℤ))
    (hp : p ∈ Fintype.piFinset I ×ˢ Fintype.piFinset I) :
    swapC s p ∈ Fintype.piFinset I ×ˢ Fintype.piFinset I := by
  rw [mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset] at hp
  unfold swapC
  rw [mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset]
  constructor <;>
  · intro i
    by_cases h : i ∈ s <;> simp [piecewise, h, hp.1 i, hp.2 i]

lemma sum_swapC (s : Finset (Fin 3)) (F : (Fin 3 → ℤ) × (Fin 3 → ℤ) → ℝ) :
    ∑ p ∈ Fintype.piFinset I ×ˢ Fintype.piFinset I, F (swapC s p) =
      ∑ p ∈ Fintype.piFinset I ×ˢ Fintype.piFinset I, F p :=
  sum_nbij' (swapC s) (swapC s) (swapC_mem s) (swapC_mem s) (fun p _ => swapC_swapC s p)
    (fun p _ => swapC_swapC s p) (fun _ _ => rfl)

/-- Averaging over the line through `x` in the direction `i`. -/
lemma sum_update (i : Fin 3) (u : ℤ) (hu : u ∈ I i) (φ : (Fin 3 → ℤ) → ℝ) :
    ∑ x ∈ Fintype.piFinset I, φ (Function.update x i u) =
      #(I i) * ∑ w ∈ (Fintype.piFinset I).filter (fun w => w i = u), φ w := by
  have h : ∑ x ∈ Fintype.piFinset I, φ (Function.update x i u) =
      ∑ p ∈ (Fintype.piFinset I).filter (fun w => w i = u) ×ˢ I i, φ p.1 := by
    refine sum_nbij' (fun x => (Function.update x i u, x i)) (fun p => Function.update p.1 i p.2) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      rw [Fintype.mem_piFinset] at hx
      rw [mem_product, mem_filter, Fintype.mem_piFinset]
      refine ⟨⟨fun j => ?_, Function.update_self _ _ _⟩, hx i⟩
      change Function.update x i u j ∈ I j
      by_cases h : j = i
      · subst h
        rwa [Function.update_self]
      · rw [Function.update_of_ne h]
        exact hx j
    · intro p hp
      rw [mem_product, mem_filter, Fintype.mem_piFinset] at hp
      rw [Fintype.mem_piFinset]
      intro j
      by_cases h : j = i
      · subst h
        rw [Function.update_self]
        exact hp.2
      · rw [Function.update_of_ne h]
        exact hp.1.1 j
    · intro x _
      simp
    · intro p hp
      rw [mem_product, mem_filter] at hp
      refine Prod.ext ?_ (Function.update_self _ _ _)
      change Function.update (Function.update p.1 i p.2) i u = p.1
      rw [Function.update_idem, ← hp.1.2, Function.update_eq_self]
    · intro x _
      rfl
  rw [h, sum_product, mul_sum]
  refine sum_congr rfl fun w _ => ?_
  change ∑ _y ∈ I i, φ w = _
  rw [sum_const, nsmul_eq_mul]

/-- A sum of a function of one coordinate of `y`. -/
lemma sum_coord (i : Fin 3) (ψ : ℤ → ℝ) :
    (#(I i) : ℝ) * ∑ y ∈ Fintype.piFinset I, ψ (y i) = #(Fintype.piFinset I) * ∑ t ∈ I i, ψ t := by
  rw [← sum_fiberwise_of_maps_to (s := Fintype.piFinset I) (t := I i) (g := fun y => y i)
    (fun y hy => Fintype.mem_piFinset.1 hy i), mul_sum, mul_sum]
  refine sum_congr rfl fun t ht => ?_
  have h1 : ∑ y ∈ (Fintype.piFinset I).filter (fun y => y i = t), ψ (y i) =
      #((Fintype.piFinset I).filter (fun y => y i = t)) * ψ t := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun y hy => by rw [(mem_filter.1 hy).2]
  have h2 := sum_update (I := I) i t ht (fun _ => 1)
  simp only [sum_const, nsmul_eq_mul, mul_one] at h2
  rw [h1, h2, mul_assoc]

/-- The one-dimensional estimate: a difference on an interval against the sum of the squared increments. -/
lemma line_le (a b : ℤ) (g : ℤ → ℂ) (s t : ℤ) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ‖g s - g t‖ ^ 2 ≤ ((b - a + 1 : ℤ) : ℝ) * ∑ u ∈ Ico a b, ‖g (u + 1) - g u‖ ^ 2 := by
  wlog hst : s ≤ t generalizing s t
  · rw [norm_sub_rev]
    exact this t s ht hs (le_of_not_ge hst)
  rw [mem_Icc] at hs ht
  have tel : ∀ d : ℕ, ∑ u ∈ Ico s (s + d), (g (u + 1) - g u) = g (s + d) - g s := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Nat.cast_succ, ← add_assoc, ← Ico_union_Ico_eq_Ico (show s ≤ s + d by omega)
        (show s + (d : ℤ) ≤ s + d + 1 by omega), sum_union (Ico_disjoint_Ico_consecutive _ _ _), ih]
      have : Ico (s + (d : ℤ)) (s + d + 1) = {s + (d : ℤ)} := by
        ext u
        simp only [mem_Ico, mem_singleton]
        omega
      rw [this, sum_singleton]
      ring
  have htel := tel (t - s).toNat
  rw [show s + ((t - s).toNat : ℤ) = t by omega] at htel
  rw [norm_sub_rev, ← htel]
  have h1 : ‖∑ u ∈ Ico s t, (g (u + 1) - g u)‖ ^ 2 ≤ #(Ico s t) * ∑ u ∈ Ico s t, ‖g (u + 1) - g u‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans sq_sum_le_card_mul_sum_sq
  refine h1.trans (mul_le_mul ?_ ?_ (sum_nonneg fun _ _ => sq_nonneg _) ?_)
  · have : ((#(Ico s t) : ℕ) : ℤ) ≤ b - a + 1 := by
      rw [Int.card_Ico]
      omega
    exact_mod_cast this
  · exact sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico hs.1 ht.2) fun _ _ _ => sq_nonneg _
  · have : (0 : ℤ) ≤ b - a + 1 := by omega
    exact_mod_cast this

/-- The energy of the bonds in the direction `i` inside the box. -/
noncomputable def bondE (lo hi : Fin 3 → ℤ) (g : (Fin 3 → ℤ) → ℂ) (i : Fin 3) : ℝ :=
  ∑ w ∈ (Fintype.piFinset fun j => Icc (lo j) (hi j)).filter (fun w => w i < hi i),
    ‖g (Function.update w i (w i + 1)) - g w‖ ^ 2

lemma line_energy_le (lo hi : Fin 3 → ℤ) (hlo : lo ≤ hi) (g : (Fin 3 → ℤ) → ℂ) (i : Fin 3) :
    ∑ x ∈ Fintype.piFinset (fun j => Icc (lo j) (hi j)), ∑ t ∈ Icc (lo i) (hi i),
        ‖g x - g (Function.update x i t)‖ ^ 2 ≤ ((hi i - lo i + 1 : ℤ) : ℝ) ^ 3 * bondE lo hi g i := by
  set I : Fin 3 → Finset ℤ := fun j => Icc (lo j) (hi j) with hI
  set L : ℝ := ((hi i - lo i + 1 : ℤ) : ℝ) with hL
  have hi' : lo i ≤ hi i := hlo i
  have hcard : (#(I i) : ℝ) = L := by
    have : ((#(I i) : ℕ) : ℤ) = hi i - lo i + 1 := by
      simp only [hI, Int.card_Icc]
      omega
    rw [hL]
    exact_mod_cast this
  have hL0 : 0 ≤ L := hcard ▸ Nat.cast_nonneg _
  set e : (Fin 3 → ℤ) → ℝ := fun w => ‖g (Function.update w i (w i + 1)) - g w‖ ^ 2 with he
  have h1 : ∀ x ∈ Fintype.piFinset I, ∀ t ∈ I i, ‖g x - g (Function.update x i t)‖ ^ 2 ≤
      L * ∑ u ∈ Ico (lo i) (hi i), e (Function.update x i u) := by
    intro x hx t ht
    have h := line_le (lo i) (hi i) (fun u => g (Function.update x i u)) (x i) t
      (Fintype.mem_piFinset.1 hx i) ht
    simpa only [Function.update_eq_self, Function.update_idem, he, Function.update_self] using h
  have h2 : ∑ x ∈ Fintype.piFinset I, ∑ u ∈ Ico (lo i) (hi i), e (Function.update x i u) =
      L * bondE lo hi g i := by
    rw [sum_comm]
    have h3 : ∀ u ∈ Ico (lo i) (hi i), ∑ x ∈ Fintype.piFinset I, e (Function.update x i u) =
        L * ∑ w ∈ (Fintype.piFinset I).filter (fun w => w i = u), e w := by
      intro u hu
      rw [mem_Ico] at hu
      rw [sum_update i u (mem_Icc.2 ⟨hu.1, hu.2.le⟩), hcard]
    rw [sum_congr rfl h3, ← mul_sum]
    congr 1
    have h4 : bondE lo hi g i = ∑ w ∈ (Fintype.piFinset I).filter (fun w => w i < hi i), e w := rfl
    rw [h4, ← sum_fiberwise_of_maps_to (s := (Fintype.piFinset I).filter (fun w => w i < hi i))
      (t := Ico (lo i) (hi i)) (g := fun w => w i)]
    · refine sum_congr rfl fun u hu => sum_congr ?_ fun _ _ => rfl
      rw [filter_filter]
      refine filter_congr fun w _ => ?_
      rw [mem_Ico] at hu
      omega
    · intro w hw
      rw [mem_filter, Fintype.mem_piFinset] at hw
      exact mem_Ico.2 ⟨(mem_Icc.1 (hw.1 i)).1, hw.2⟩
  calc ∑ x ∈ Fintype.piFinset I, ∑ t ∈ I i, ‖g x - g (Function.update x i t)‖ ^ 2
      ≤ ∑ x ∈ Fintype.piFinset I, ∑ t ∈ I i, L * ∑ u ∈ Ico (lo i) (hi i), e (Function.update x i u) :=
        sum_le_sum fun x hx => sum_le_sum fun t ht => h1 x hx t ht
    _ = L ^ 2 * ∑ x ∈ Fintype.piFinset I, ∑ u ∈ Ico (lo i) (hi i), e (Function.update x i u) := by
        rw [mul_sum]
        refine sum_congr rfl fun x _ => ?_
        rw [sum_const, nsmul_eq_mul, hcard]
        ring
    _ = L ^ 3 * bondE lo hi g i := by
        rw [h2]
        ring

/-- The pair sum over a box, bounded by the bond energies. -/
lemma pair_le (lo hi : Fin 3 → ℤ) (hlo : lo ≤ hi) (g : (Fin 3 → ℤ) → ℂ) (R : ℝ)
    (hR : ∀ i, ((hi i - lo i + 1 : ℤ) : ℝ) ≤ R) :
    ∑ x ∈ Fintype.piFinset (fun j => Icc (lo j) (hi j)),
        ∑ y ∈ Fintype.piFinset (fun j => Icc (lo j) (hi j)), ‖g x - g y‖ ^ 2 ≤
      #(Fintype.piFinset fun j => Icc (lo j) (hi j)) * (3 * R ^ 2 * ∑ i, bondE lo hi g i) := by
  set I : Fin 3 → Finset ℤ := fun j => Icc (lo j) (hi j) with hI
  set Q := Fintype.piFinset I with hQ
  set D : Fin 3 → (Fin 3 → ℤ) × (Fin 3 → ℤ) → ℝ :=
    fun i p => ‖g p.1 - g (Function.update p.1 i (p.2 i))‖ ^ 2 with hD
  have key : ∀ p : (Fin 3 → ℤ) × (Fin 3 → ℤ), ‖g p.1 - g p.2‖ ^ 2 ≤
      3 * (D 0 p + D 1 (swapC {0} p) + D 2 (swapC {0, 1} p)) := by
    intro p
    set z1 := Function.update p.1 0 (p.2 0) with hz1
    set z2 := Function.update z1 1 (p.2 1) with hz2
    have e1 : ({0} : Finset (Fin 3)).piecewise p.2 p.1 = z1 := by
      funext i
      fin_cases i <;> simp [piecewise, hz1]
    have e2 : ({0, 1} : Finset (Fin 3)).piecewise p.2 p.1 = z2 := by
      funext i
      fin_cases i <;> simp [piecewise, hz1, hz2]
    have e3 : Function.update z1 1 ((({0} : Finset (Fin 3)).piecewise p.1 p.2) 1) = z2 := by
      simp [piecewise, hz2]
    have e4 : Function.update z2 2 ((({0, 1} : Finset (Fin 3)).piecewise p.1 p.2) 2) = p.2 := by
      funext i
      fin_cases i <;> simp [piecewise, hz1, hz2]
    have d1 : D 1 (swapC {0} p) = ‖g z1 - g z2‖ ^ 2 := by
      simp only [hD, swapC, e1, e3]
    have d2 : D 2 (swapC {0, 1} p) = ‖g z2 - g p.2‖ ^ 2 := by
      simp only [hD, swapC, e2, e4]
    have d0 : D 0 p = ‖g p.1 - g z1‖ ^ 2 := rfl
    rw [d0, d1, d2]
    have tri : ‖g p.1 - g p.2‖ ≤ ‖g p.1 - g z1‖ + ‖g z1 - g z2‖ + ‖g z2 - g p.2‖ := by
      have := norm_add₃_le (a := g p.1 - g z1) (b := g z1 - g z2) (c := g z2 - g p.2)
      rwa [sub_add_sub_cancel, sub_add_sub_cancel] at this
    refine (pow_le_pow_left₀ (norm_nonneg _) tri 2).trans ?_
    nlinarith [sq_nonneg (‖g p.1 - g z1‖ - ‖g z1 - g z2‖), sq_nonneg (‖g z1 - g z2‖ - ‖g z2 - g p.2‖),
      sq_nonneg (‖g p.1 - g z1‖ - ‖g z2 - g p.2‖)]
  have hDi : ∀ i, ∑ p ∈ Q ×ˢ Q, D i p ≤ #Q * (R ^ 2 * bondE lo hi g i) := by
    intro i
    set L : ℝ := ((hi i - lo i + 1 : ℤ) : ℝ) with hL
    have hi' : lo i ≤ hi i := hlo i
    have hcard : (#(I i) : ℝ) = L := by
      have : ((#(I i) : ℕ) : ℤ) = hi i - lo i + 1 := by
        simp only [hI, Int.card_Icc]
        omega
      rw [hL]
      exact_mod_cast this
    have hL0 : 0 < L := by
      have : 0 < hi i - lo i + 1 := by omega
      rw [hL]
      exact_mod_cast this
    have h1 : L * ∑ p ∈ Q ×ˢ Q, D i p = #Q * ∑ x ∈ Q, ∑ t ∈ I i, ‖g x - g (Function.update x i t)‖ ^ 2 := by
      rw [sum_product, mul_sum, mul_sum, ← hcard]
      exact sum_congr rfl fun x _ => sum_coord i (fun t => ‖g x - g (Function.update x i t)‖ ^ 2)
    have h2 := line_energy_le lo hi hlo g i
    have h3 : 0 ≤ bondE lo hi g i := sum_nonneg fun _ _ => sq_nonneg _
    have h4 : L ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hL0.le (hR i) 2
    refine le_of_mul_le_mul_left ?_ hL0
    rw [h1]
    refine (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)).trans ?_
    have h5 : L ^ 2 * bondE lo hi g i ≤ R ^ 2 * bondE lo hi g i := mul_le_mul_of_nonneg_right h4 h3
    have h6 := mul_le_mul_of_nonneg_left h5 (mul_nonneg (Nat.cast_nonneg (α := ℝ) #Q) hL0.le)
    linear_combination h6
  rw [← sum_product']
  refine (sum_le_sum fun p _ => key p).trans ?_
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, hQ, sum_swapC, sum_swapC, ← hQ, Fin.sum_univ_three]
  linarith [hDi 0, hDi 1, hDi 2]

/-- **(5.13)**. -/
theorem poincare (cstar : ℝ) (hc0 : 0 < cstar) (cf : Cond) (hell : ∀ x j, cstar ≤ cf x j)
    (Λ Q : Finset (Fin 3 → ℤ)) (lo hi : Fin 3 → ℤ) (hlo : lo ≤ hi)
    (hQ : Q = box lo hi) (hQΛ : Q ⊆ Λ) (R : ℝ) (hR : ∀ i, (boxSide lo hi i : ℝ) ≤ R) (f : Λ → ℂ) :
    ∑ x : Λ with x.1 ∈ Q, ‖f x - (∑ y : Λ with y.1 ∈ Q, f y) / (Q.card : ℂ)‖ ^ 2 ≤
      3 / cstar * R ^ 2 * ∑ x : Λ with x.1 ∈ Q, ∑ y : Λ with y.1 ∈ Q, walkMatrix cf Λ x y * ‖f x - f y‖ ^ 2 := by
  set g : (Fin 3 → ℤ) → ℂ := fun w => if h : w ∈ Λ then f ⟨w, h⟩ else 0 with hg
  have hfg : ∀ x : Λ, f x = g x.1 := fun x => by simp [hg]
  have hsub : ∀ {M : Type} [AddCommMonoid M] (φ : (Fin 3 → ℤ) → M), ∑ x : Λ with x.1 ∈ Q, φ x.1 = ∑ x ∈ Q, φ x := by
    intro M _ φ
    refine sum_bij (fun x _ => x.1) (fun x hx => (mem_filter.1 hx).2) (fun _ _ _ _ h => Subtype.ext h)
      (fun w hw => ⟨⟨w, hQΛ hw⟩, mem_filter.2 ⟨mem_univ _, hw⟩, rfl⟩) fun _ _ => rfl
  have hS : ∀ x y : Λ, walkMatrix cf Λ x y * ‖f x - f y‖ ^ 2 = cf.bond x.1 y.1 * ‖g x.1 - g y.1‖ ^ 2 := by
    intro x y
    rw [hfg, hfg]
    by_cases h : x = y
    · subst h
      simp
    · unfold walkMatrix
      rw [ite_eq_right h]
  have hrhs : ∑ x : Λ with x.1 ∈ Q, ∑ y : Λ with y.1 ∈ Q, walkMatrix cf Λ x y * ‖f x - f y‖ ^ 2 =
      ∑ x ∈ Q, ∑ y ∈ Q, cf.bond x y * ‖g x - g y‖ ^ 2 := by
    simp_rw [hS]
    rw [← hsub (fun x => ∑ y ∈ Q, cf.bond x y * ‖g x - g y‖ ^ 2)]
    exact sum_congr rfl fun x _ => hsub (fun y => cf.bond x.1 y * ‖g x.1 - g y‖ ^ 2)
  have hlhs : ∑ x : Λ with x.1 ∈ Q, ‖f x - (∑ y : Λ with y.1 ∈ Q, f y) / (Q.card : ℂ)‖ ^ 2 =
      ∑ x ∈ Q, ‖g x - (∑ y ∈ Q, g y) / (Q.card : ℂ)‖ ^ 2 := by
    simp_rw [hfg]
    rw [hsub g, hsub (fun x => ‖g x - (∑ y ∈ Q, g y) / (Q.card : ℂ)‖ ^ 2)]
  rw [hrhs, hlhs]
  have hQI : Q = Fintype.piFinset fun j => Icc (lo j) (hi j) := hQ
  have hne : Q.Nonempty := hQ ▸ ⟨lo, mem_Icc.2 ⟨le_rfl, hlo⟩⟩
  have hN : (0 : ℝ) < Q.card := by exact_mod_cast hne.card_pos
  have hmean : ∀ x, ‖g x - (∑ y ∈ Q, g y) / (Q.card : ℂ)‖ ^ 2 ≤ (∑ y ∈ Q, ‖g x - g y‖ ^ 2) / Q.card := by
    intro x
    have hN' : (Q.card : ℂ) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
    have e : g x - (∑ y ∈ Q, g y) / (Q.card : ℂ) = (∑ y ∈ Q, (g x - g y)) / (Q.card : ℂ) := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hN']
    rw [e, norm_div, Complex.norm_natCast, div_pow, div_le_div_iff₀ (pow_pos hN 2) hN]
    have h1 : ‖∑ y ∈ Q, (g x - g y)‖ ^ 2 ≤ Q.card * ∑ y ∈ Q, ‖g x - g y‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans sq_sum_le_card_mul_sum_sq
    have := mul_le_mul_of_nonneg_right h1 hN.le
    linear_combination this
  have h1 : ∑ x ∈ Q, ‖g x - (∑ y ∈ Q, g y) / (Q.card : ℂ)‖ ^ 2 ≤ 3 * R ^ 2 * ∑ i, bondE lo hi g i := by
    refine (sum_le_sum fun x _ => hmean x).trans ?_
    rw [← sum_div, div_le_iff₀ hN, mul_comm (3 * R ^ 2 * _)]
    have := pair_le lo hi hlo g R hR
    rwa [← hQI] at this
  have h0 : ∀ x j, 0 ≤ cf x j := fun x j => hc0.le.trans (hell x j)
  have h2 : cstar * ∑ i, bondE lo hi g i ≤ ∑ x ∈ Q, ∑ y ∈ Q, cf.bond x y * ‖g x - g y‖ ^ 2 := by
    have h3 : ∀ x ∈ Q, ∑ j : Fin 3, (if x + coordVec j ∈ Q then cf x j * ‖g x - g (x + coordVec j)‖ ^ 2 else 0) ≤
        ∑ y ∈ Q, cf.bond x y * ‖g x - g y‖ ^ 2 := by
      intro x _
      have hb : ∑ y ∈ Q, cf.bond x y * ‖g x - g y‖ ^ 2 =
          ∑ j : Fin 3, ((if x + coordVec j ∈ Q then cf x j * ‖g x - g (x + coordVec j)‖ ^ 2 else 0) +
            (if x - coordVec j ∈ Q then cf (x - coordVec j) j * ‖g x - g (x - coordVec j)‖ ^ 2 else 0)) := by
        unfold Cond.bond
        simp_rw [sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun j _ => ?_
        have h2 : ∀ w : Fin 3 → ℤ, (x = w + coordVec j) ↔ w = x - coordVec j := by
          intro w
          rw [eq_sub_iff_add_eq, eq_comm]
        simp only [h2, add_mul, ite_mul, zero_mul]
        rw [sum_add_distrib, sum_ite_eq', sum_ite_eq']
      rw [hb]
      refine sum_le_sum fun j _ => le_add_of_nonneg_right ?_
      split_ifs
      · exact mul_nonneg (h0 _ _) (sq_nonneg _)
      · exact le_rfl
    refine le_trans ?_ (sum_le_sum h3)
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun j _ => ?_
    unfold bondE
    rw [← hQI, mul_sum, ← sum_filter]
    have hup : ∀ w : Fin 3 → ℤ, w + coordVec j = Function.update w j (w j + 1) := by
      intro w
      funext i
      unfold coordVec
      by_cases h : i = j
      · subst h
        simp
      · simp [h]
    have hfil : Q.filter (fun x => x + coordVec j ∈ Q) = Q.filter (fun w => w j < hi j) := by
      refine filter_congr fun w hw => ?_
      rw [hQI, Fintype.mem_piFinset] at hw ⊢
      rw [hup]
      constructor
      · intro h
        have := (mem_Icc.1 (h j)).2
        rw [Function.update_self] at this
        omega
      · intro h i
        by_cases h' : i = j
        · subst h'
          rw [Function.update_self, mem_Icc]
          have := (mem_Icc.1 (hw i)).1
          omega
        · rw [Function.update_of_ne h']
          exact hw i
    rw [hfil]
    refine sum_le_sum fun w _ => ?_
    rw [← hup, norm_sub_rev]
    exact mul_le_mul_of_nonneg_right (hell _ _) (sq_nonneg _)
  refine h1.trans ?_
  have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 3 / cstar * R ^ 2 by positivity)
  refine le_of_eq_of_le ?_ this
  field_simp

end QD.M1Walk
