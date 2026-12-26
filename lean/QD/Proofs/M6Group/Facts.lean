module

public import QD.Statements.M6.M6Profiles
public import QD.Statements.M6.M6MonotoneClaim
public import QD.Proofs.M6Group.Drift
public import QD.Lib.Walk
public import QD.Lib.SupDist
public import QD.Lib.Shells
public import QD.Lib.ModDirection
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Lemma 10.5: the walk, the profile and the exponential kernel
-/

public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.M6Group

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- An exponentially decaying radial kernel absorbs a polynomial, uniformly in the finite set of sites. -/
lemma exists_exp_pow_sum_le (c r : ℝ) (hc : 0 < c) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (Λ : Finset (Fin 3 → ℤ)) (x : Λ),
      ∑ y : Λ, Real.exp (-c * (supDist x.1 y.1 : ℝ)) * (1 + (supDist x.1 y.1 : ℝ)) ^ r ≤ B := by
  set n : ℕ := ⌈r⌉₊ with hn
  set F : ℕ → ℝ := fun j => Real.exp (-c * (j : ℝ)) * (1 + (j : ℝ)) ^ n with hF
  set F' : ℕ → ℝ := fun j => 27 * (1 + (j : ℝ)) ^ 2 * F j with hF'
  have hF0 : ∀ j, 0 ≤ F j := fun j => by positivity
  have hsum : Summable F' := by
    have h1 := (summable_nat_add_iff 1).mpr (Real.summable_pow_mul_exp_neg_nat_mul (n + 2) hc)
    refine (h1.mul_left (27 * Real.exp c)).congr fun j => ?_
    have e : Real.exp c * Real.exp (-c * ((j + 1 : ℕ) : ℝ)) = Real.exp (-c * (j : ℝ)) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    simp only [hF', hF]
    rw [← e, pow_add]
    push_cast
    ring
  refine ⟨∑' j, F' j, tsum_nonneg fun j => mul_nonneg (by positivity) (hF0 j), fun Λ x => ?_⟩
  have h1 : ∀ y : Λ, Real.exp (-c * (supDist x.1 y.1 : ℝ)) * (1 + (supDist x.1 y.1 : ℝ)) ^ r ≤
      F (supDist y.1 x.1) := by
    intro y
    rw [Lib.SupDist.supDist_comm y.1]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (Nat.cast_nonneg _)) (Nat.le_ceil r)
  refine (Finset.sum_le_sum fun y _ => h1 y).trans ?_
  rw [Finset.sum_coe_sort Λ fun y => F (supDist y x.1)]
  obtain ⟨N, hN⟩ := Lib.Shells.sum_radial_le Λ x.1 F hF0
  exact hN.trans (hsum.sum_le_tsum _ fun j _ => mul_nonneg (by positivity) (hF0 j))

/-- The group matrix `S_b`: nonnegative, of total mass at most `2`, supported next to the chosen site. -/
lemma walk_facts (cd : Cond) (hcd : ∀ x j, 0 ≤ cd x j) (hdeg : ∀ x, cd.degree x ≤ 1 / 2) (b : Root Λ) :
    Walk (walkMatrix cd Λ) b := by
  have hnn : ∀ x y : Λ, 0 ≤ walkMatrix cd Λ x y := Lib.Walk.walkMatrix_nonneg hcd hdeg
  have hsymm : ∀ x y : Λ, walkMatrix cd Λ x y = walkMatrix cd Λ y x := Lib.Walk.walkMatrix_symm
  have h1 : ∀ x y : Λ, walkMatrix cd Λ x y ≤ 1 := fun x y =>
    (Finset.single_le_sum (fun y _ => hnn x y) (Finset.mem_univ y)).trans_eq (Lib.Walk.walkMatrix_row_sum x)
  have hnear : ∀ (β : BondIndex Λ), supDist β.upper.1 β.1.1.1 ≤ 1 := by
    intro β
    refine Finset.sup_le fun i _ => ?_
    simp only [BondIndex.upper, Pi.add_apply, coordVec, Pi.single_apply]
    split_ifs <;> omega
  have hsupp : ∀ w w', rootMatrix (walkMatrix cd Λ) b w w' ≠ 0 →
      supDist w.1 b.site.1 ≤ 1 ∧ supDist w'.1 b.site.1 ≤ 1 := by
    intro w w' h
    cases b with
    | inl z =>
      simp only [rootMatrix, ne_eq, ite_eq_right_iff, Classical.not_imp] at h
      obtain ⟨⟨rfl, rfl⟩, -⟩ := h
      simp [Root.site, Lib.Walk.supDist_self]
    | inr β =>
      simp only [rootMatrix, ne_eq, ite_eq_right_iff, Classical.not_imp] at h
      obtain ⟨(⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), -⟩ := h
      · exact ⟨by simp [Root.site, Lib.Walk.supDist_self], hnear β⟩
      · exact ⟨hnear β, by simp [Root.site, Lib.Walk.supDist_self]⟩
  refine ⟨hnn, hsymm, ?_, ?_, hsupp⟩
  · have hpt : ∀ (u v : Λ) (w w' : Λ), (if w = u ∧ w' = v then walkMatrix cd Λ w w' else 0) ≤
        if w = u then (if w' = v then 1 else 0) else 0 := by
      intro u v w w'
      rw [ite_and]
      split_ifs
      exacts [h1 _ _, le_rfl, le_rfl]
    have hone : ∀ u v : Λ, ∑ w : Λ, ∑ w' : Λ, (if w = u then (if w' = v then (1 : ℝ) else 0) else 0) = 1 := by
      intro u v
      simp
    cases b with
    | inl z =>
      refine (Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun w' _ => hpt z z w w').trans ?_
      rw [hone]
      norm_num
    | inr β =>
      have h2 : ∀ w w' : Λ, rootMatrix (walkMatrix cd Λ) (.inr β) w w' ≤
          (if w = β.1.1 then (if w' = β.upper then (1 : ℝ) else 0) else 0) +
          (if w = β.upper then (if w' = β.1.1 then (1 : ℝ) else 0) else 0) := by
        intro w w'
        have a := hpt β.1.1 β.upper w w'
        have c := hpt β.upper β.1.1 w w'
        have a0 : (0 : ℝ) ≤ if w = β.1.1 then (if w' = β.upper then 1 else 0) else 0 := by
          split_ifs <;> norm_num
        have c0 : (0 : ℝ) ≤ if w = β.upper then (if w' = β.1.1 then 1 else 0) else 0 := by
          split_ifs <;> norm_num
        simp only [rootMatrix]
        by_cases hA : w = β.1.1 ∧ w' = β.upper
        · rw [ite_eq_left (Or.inl hA)]
          rw [ite_eq_left hA] at a
          linarith
        by_cases hC : w = β.upper ∧ w' = β.1.1
        · rw [ite_eq_left (Or.inr hC)]
          rw [ite_eq_left hC] at c
          linarith
        rw [ite_eq_right (not_or.mpr ⟨hA, hC⟩)]
        linarith
      refine (Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun w' _ => h2 w w').trans ?_
      simp only [Finset.sum_add_distrib]
      rw [hone, hone]
      norm_num
  · intro w w'
    cases b <;> simp only [rootMatrix] <;> split_ifs <;> first | exact hnn _ _ | exact le_rfl

/-- The profile has the properties used by the estimates. -/
lemma env_facts {Cpr q h τ Cp Cq K : ℝ} (hCpr : 1 ≤ Cpr) (hq : 10003 ≤ q) (hh : 1 / √2 ≤ h) (hτ : 0 ≤ τ)
    (hτh : τ * h ^ 2 ≤ 1) (hK1 : 1 ≤ K) (hKN : 2 * Real.exp (√2 / Cpr) ≤ K) (hKp : Cp ≤ K) (hKq : Cq ≤ K)
    (hKf : (2 : ℝ) ^ (q + 1) ≤ K) (hCq : 0 ≤ Cq) (hMono : M6MonotoneClaim.Stmt)
    (hsum : ∀ (Λ : Finset (Fin 3 → ℤ)) (x : Fin 3 → ℤ), ∑ y ∈ Λ, profile Cpr q h x y ≤ Cp * h ^ (5 / 2 : ℝ))
    (hconv : ∀ (Λ : Finset (Fin 3 → ℤ)) (x y : Fin 3 → ℤ),
      ∑ u ∈ Λ, M6.sqProfile Cpr q h x u * M6.sqProfile Cpr q h u y ≤
        Cq * min h (h ^ 2 * M6.sqProfile Cpr q h x y) ∧
      ∑ u ∈ Λ, M6.sqProfile Cpr q h x u ^ 2 * M6.sqProfile Cpr q h u y ≤ Cq * h * M6.sqProfile Cpr q h x y ∧
      ∑ u ∈ Λ, M6.sqProfile Cpr q h x u ^ (3 / 2 : ℝ) * profile Cpr q h u y ≤
        Cq * h ^ (3 / 2 : ℝ) * profile Cpr q h x y)
    (x0 : Λ) :
    Env (fun u v : Λ => profile Cpr q h u.1 v.1) x0 K (√h) τ := by
  have hh0 : 0 < h := lt_of_lt_of_le (by positivity) hh
  set t := √h with ht
  have ht0 : 0 < t := Real.sqrt_pos.mpr hh0
  have ht2 : h = t ^ 2 := (Real.sq_sqrt hh0.le).symm
  have hCpr0 : 0 < Cpr := zero_lt_one.trans_le hCpr
  have hq0 : 0 < q := lt_of_lt_of_le (by norm_num) hq
  have hL : 0 < Cpr * q * h := by positivity
  have hbase : ∀ x y : Fin 3 → ℤ, 0 < 1 + (supDist x y : ℝ) / (Cpr * q * h) := fun x y => by positivity
  have hpos : ∀ x y, 0 < profile Cpr q h x y := fun x y =>
    mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos (hbase x y) _)
  have hsymm : ∀ x y, profile Cpr q h x y = profile Cpr q h y x := fun x y => by
    unfold profile
    rw [Lib.SupDist.supDist_comm]
  have hsq : ∀ x y, M6.sqProfile Cpr q h x y = profile Cpr q h x y ^ 2 := fun x y => by
    unfold M6.sqProfile profile
    rw [mul_pow, ← Real.rpow_mul_natCast (by positivity), ← Real.rpow_mul_natCast (hbase x y).le]
    congr 1
    · rw [← Real.rpow_neg_one]
      norm_num
    · congr 1
      push_cast
      ring
  have h32 : ∀ x y, M6.sqProfile Cpr q h x y ^ (3 / 2 : ℝ) = profile Cpr q h x y ^ 3 := fun x y => by
    rw [hsq, ← Real.rpow_natCast_mul (hpos x y).le, ← Real.rpow_natCast]
    norm_num
  have p32 : h ^ (3 / 2 : ℝ) = t ^ 3 := by
    rw [ht2, ← Real.rpow_natCast_mul ht0.le, ← Real.rpow_natCast]
    norm_num
  have p52 : h ^ (5 / 2 : ℝ) = t ^ 5 := by
    rw [ht2, ← Real.rpow_natCast_mul ht0.le, ← Real.rpow_natCast]
    norm_num
  have hcs : ∀ F : (Fin 3 → ℤ) → ℝ, ∑ u : Λ, F u.1 = ∑ u ∈ Λ, F u := fun F => Finset.sum_coe_sort Λ F
  refine ⟨hK1, ht0, hτ, ?_, fun u v => hpos _ _, fun u v => hsymm _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : t ^ 4 = h ^ 2 := by rw [ht2]; ring
    rwa [this]
  · intro w hw v
    have h1 := (((hMono Cpr hCpr).2.1 q h (le_trans (by norm_num) hq) hh) w.1 x0.1 v.1 hw).2.2.1
    exact h1.trans (mul_le_mul_of_nonneg_right hKN (hpos _ _).le)
  · intro x y
    have h1 := ((hconv Λ x.1 y.1).1).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hCq)
    simp only [hsq] at h1
    rw [hcs fun u => profile Cpr q h x.1 u ^ 2 * profile Cpr q h u y.1 ^ 2]
    refine h1.trans ?_
    have e : h ^ 2 = t ^ 4 := by rw [ht2]; ring
    rw [e, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKq (by positivity)) (sq_nonneg _)
  · intro x y
    have h1 := ((hconv Λ x.1 y.1).1).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hCq)
    simp only [hsq] at h1
    rw [hcs fun u => profile Cpr q h x.1 u ^ 2 * profile Cpr q h u y.1 ^ 2]
    refine h1.trans ?_
    rw [ht2]
    exact mul_le_mul_of_nonneg_right hKq (by positivity)
  · intro x y
    have h1 := (hconv Λ x.1 y.1).2.1
    simp only [hsq] at h1
    rw [hcs fun u => (profile Cpr q h x.1 u ^ 2) ^ 2 * profile Cpr q h u y.1 ^ 2]
    refine h1.trans ?_
    rw [ht2]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKq (by positivity)) (sq_nonneg _)
  · intro x y
    have h1 := (hconv Λ x.1 y.1).2.2
    simp only [h32, p32] at h1
    rw [hcs fun u => profile Cpr q h x.1 u ^ 3 * profile Cpr q h u y.1]
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKq (by positivity)) (hpos _ _).le)
  · intro x
    have h1 := hsum Λ x.1
    rw [p52] at h1
    rw [hcs fun u => profile Cpr q h x.1 u]
    exact h1.trans (mul_le_mul_of_nonneg_right hKp (by positivity))
  · intro x y
    have key : ∀ a c : Fin 3 → ℤ, supDist x.1 y.1 ≤ 2 * supDist a c →
        profile Cpr q h a c ≤ K * profile Cpr q h x.1 y.1 := by
      intro a c hac
      have hac' : (supDist x.1 y.1 : ℝ) ≤ 2 * (supDist a c : ℝ) := by exact_mod_cast hac
      have half : ∀ (u v r : ℝ), 0 < u → 0 < v → v ≤ 2 * u → r ≤ 0 → u ^ r ≤ (2 : ℝ) ^ (-r) * v ^ r := by
        intro u v r hu hv huv hr
        have h1 : (2 * u) ^ r ≤ v ^ r := Real.rpow_le_rpow_of_nonpos hv huv hr
        rw [Real.mul_rpow (by norm_num) hu.le] at h1
        refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (by norm_num) _))
        rw [← mul_assoc, ← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero, one_mul]
      have h1 := half (1 + (supDist a c : ℝ)) (1 + (supDist x.1 y.1 : ℝ)) (-(1 / 2 : ℝ))
        (by positivity) (by positivity) (by linarith) (by norm_num)
      have h2 := half (1 + (supDist a c : ℝ) / (Cpr * q * h)) (1 + (supDist x.1 y.1 : ℝ) / (Cpr * q * h))
        (-(q / 2)) (hbase _ _) (hbase _ _) (by
          have := div_le_div_of_nonneg_right hac' hL.le
          rw [mul_div_assoc] at this
          linarith) (by linarith)
      unfold profile
      refine (mul_le_mul h1 h2 (Real.rpow_nonneg (hbase _ _).le _)
        (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by positivity) _))).trans ?_
      rw [mul_mul_mul_comm, ← Real.rpow_add (by norm_num)]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ hKf) (hpos _ _).le
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have htri := Lib.Walk.supDist_triangle x.1 x0.1 y.1
    rw [Lib.SupDist.supDist_comm x0.1 y.1] at htri
    rcases le_total (supDist y.1 x0.1) (supDist x.1 x0.1) with hle | hle
    · exact Or.inl (key _ _ (by omega))
    · exact Or.inr (key _ _ (by omega))

/-- Moving the first site of a squared profile costs a polynomial in the distance. -/
lemma sqProfile_ratio {Cpr q h : ℝ} (hCpr : 1 ≤ Cpr) (hq : 10003 ≤ q) (hh : 1 / √2 ≤ h) (u v z : Fin 3 → ℤ) :
    M6.sqProfile Cpr q h v z ≤ (1 + (supDist u v : ℝ)) ^ (q + 1) * M6.sqProfile Cpr q h u z := by
  have hh0 : 0 < h := lt_of_lt_of_le (by positivity) hh
  have hq0 : 0 < q := lt_of_lt_of_le (by norm_num) hq
  have hL : 1 ≤ Cpr * q * h := by
    have h1 : (1 : ℝ) / 2 ≤ h := by
      refine le_trans (one_div_le_one_div_of_le (by positivity) ?_) hh
      exact (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    have h2 : 10003 ≤ Cpr * q := le_trans hq (le_mul_of_one_le_left hq0.le hCpr)
    nlinarith
  set L := Cpr * q * h with hLdef
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  set a : ℝ := (supDist u z : ℝ) with ha
  set c : ℝ := (supDist v z : ℝ) with hc
  set e : ℝ := (supDist u v : ℝ) with he
  have ha0 : 0 ≤ a := by positivity
  have hc0 : 0 ≤ c := by positivity
  have he0 : 0 ≤ e := by positivity
  have htri : a ≤ e + c := by
    rw [ha, he, hc]
    exact_mod_cast Lib.Walk.supDist_triangle u v z
  have h1 : 1 + a ≤ (1 + e) * (1 + c) := by nlinarith
  have h2 : 1 + a / L ≤ (1 + e) * (1 + c / L) := by
    have h3 : a / L ≤ e / L + c / L := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right htri hL0.le
    have h4 : e / L ≤ e := div_le_self he0 hL
    have h5 : 0 ≤ c / L := by positivity
    nlinarith
  have k1 : (1 + c)⁻¹ ≤ (1 + e) * (1 + a)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity), mul_comm (1 + c)]
    exact h1
  have k2 : (1 + c / L) ^ (-q) ≤ (1 + e) ^ q * (1 + a / L) ^ (-q) := by
    have h3 : (1 + a / L) ^ q ≤ (1 + e) ^ q * (1 + c / L) ^ q := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) h2 hq0.le
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity), ← div_eq_mul_inv,
      le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) _),
      inv_mul_le_iff₀ (Real.rpow_pos_of_pos (by positivity) _), mul_comm ((1 + c / L) ^ q)]
    exact h3
  unfold M6.sqProfile
  rw [← hc, ← ha, ← hLdef]
  refine (mul_le_mul k1 k2 (Real.rpow_nonneg (by positivity) _) (by positivity)).trans_eq ?_
  rw [Real.rpow_add (by positivity), Real.rpow_one]
  ring

end QD.M6Group
