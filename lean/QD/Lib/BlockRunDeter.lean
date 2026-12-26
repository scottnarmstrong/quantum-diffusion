module

public import QD.Lib.BlockRunTimes
public import QD.Lib.M6Path
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Library: the end `T = min(1, 1 + η - L⁻²)` of the live times (`endTime`) and the end `T_f` of the far interval (`farTime`)
-/

@[expose] public section

namespace QD.Lib.BlockRun

open QD.Lib.M6Path

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The end of the live times. -/
noncomputable def endTime (L η : ℝ) : ℝ := min 1 (1 + η - (L ^ 2)⁻¹)

section Times

variable {L η : ℝ} (hL : 0 < L)
include hL

lemma endTime_nonneg (hη0 : 0 ≤ η) (hh : heightLength 1 η ≤ L) : 0 ≤ endTime L η := by
  have h1 := (heightLength_le_iff (by linarith) hL).1 hh
  exact le_min zero_le_one (by linarith)

lemma endTime_base : 0 < 1 - endTime L η + η := by
  have h1 : 0 < (L ^ 2)⁻¹ := by positivity
  have := min_le_right 1 (1 + η - (L ^ 2)⁻¹)
  unfold endTime
  linarith

lemma heightLength_le_of_le_endTime {t : ℝ} (ht : t ≤ endTime L η) : heightLength (1 - t) η ≤ L := by
  have hb : 0 < 1 - t + η := by linarith [endTime_base (η := η) hL]
  refine (heightLength_le_iff hb hL).2 ?_
  have := min_le_right 1 (1 + η - (L ^ 2)⁻¹)
  unfold endTime at ht
  linarith

lemma le_endTime (hη0 : 0 ≤ η) {s : ℝ} (hs1 : s ≤ 1) (hs : η = 0 → s < 1) (hsL : heightLength (1 - s) η ≤ L) :
    s ≤ endTime L η := by
  have hb : 0 < 1 - s + η := by
    rcases hη0.lt_or_eq with h | h
    · linarith
    · linarith [hs h.symm]
  have := (heightLength_le_iff hb hL).1 hsL
  exact le_min hs1 (by linarith)

end Times

lemma endTime_lt (L η : ℝ) (hL : 0 < L) (hη : η = 0) : endTime L η < 1 := by
  have h1 : 0 < (L ^ 2)⁻¹ := by positivity
  have := min_le_right 1 (1 + η - (L ^ 2)⁻¹)
  unfold endTime
  rw [hη] at this ⊢
  linarith

/-- The end of the far interval. -/
noncomputable def farTime (T Cpr q η : ℝ) (x y : Fin 3 → ℤ) : ℝ := min T (max 0 (farEnd Cpr q η x y))

section Far

variable {T Cpr q η : ℝ} (x y : Fin 3 → ℤ) (hCq : 0 < Cpr * q ^ 2) (hT0 : 0 ≤ T) (hT : 0 < 1 - T + η)
include hCq hT

lemma isFarTime_of_lt {s : ℝ} (hs0 : 0 ≤ s) (hs : s < farTime T Cpr q η x y) : M6.IsFarTime Cpr q η x y s := by
  have h1 := lt_of_lt_of_le hs (min_le_right _ _)
  have h2 := lt_of_lt_of_le hs (min_le_left _ _)
  refine (isFarTime_iff x y hCq hs0 (by linarith)).2 ?_
  rcases le_total 0 (farEnd Cpr q η x y) with h | h
  · rw [max_eq_right h] at h1
    exact h1.le
  · rw [max_eq_left h] at h1
    linarith

lemma not_isFarTime_of_gt {s : ℝ} (hs : farTime T Cpr q η x y < s) (hsT : s ≤ T) (hT0 : 0 ≤ T) :
    ¬ M6.IsFarTime Cpr q η x y s := by
  have hs0 : 0 ≤ s := le_trans (le_min hT0 (le_max_left _ _)) hs.le
  rw [isFarTime_iff x y hCq hs0 (by linarith)]
  push Not
  unfold farTime at hs
  rcases le_total T (max 0 (farEnd Cpr q η x y)) with h | h
  · rw [min_eq_left h] at hs
    linarith
  · rw [min_eq_right h] at hs
    exact lt_of_le_of_lt (le_max_right _ _) hs

lemma Ioc_farTime_subset (hT0 : 0 ≤ T) :
    Set.Ioc (farTime T Cpr q η x y) T ⊆ {s | 0 ≤ s ∧ s ≤ T ∧ ¬ M6.IsFarTime Cpr q η x y s} :=
  fun _ hs => ⟨le_trans (le_min hT0 (le_max_left _ _)) hs.1.le, hs.2,
    not_isFarTime_of_gt x y hCq hT hs.1 hs.2 hT0⟩

end Far

lemma farTime_nonneg {T Cpr q η : ℝ} (x y : Fin 3 → ℤ) (hT0 : 0 ≤ T) : 0 ≤ farTime T Cpr q η x y :=
  le_min hT0 (le_max_left _ _)

lemma farTime_le {T Cpr q η : ℝ} (x y : Fin 3 → ℤ) : farTime T Cpr q η x y ≤ T := min_le_left _ _

lemma measurableSet_near (Cpr q η : ℝ) (x y : Fin 3 → ℤ) (T : ℝ) :
    MeasurableSet {s : ℝ | 0 ≤ s ∧ s ≤ T ∧ ¬ M6.IsFarTime Cpr q η x y s} := by
  have hc : Measurable fun s : ℝ => Cpr * q ^ 2 * heightLength (1 - s) η := by
    unfold heightLength
    fun_prop
  refine (measurableSet_le measurable_const measurable_id).inter
    ((measurableSet_le measurable_id measurable_const).inter ?_)
  exact (measurableSet_le hc measurable_const).compl

lemma supDist_self' (x : Fin 3 → ℤ) : supDist x x = 0 :=
  le_antisymm (Finset.sup_le fun i _ => by simp) (Nat.zero_le _)

lemma len_sq (D : Setup Λ M) {t : ℝ} (ht : t ≤ D.T) (hb : 0 < 1 - t + D.z.im) : D.len t ^ 2 = (1 - t + D.z.im)⁻¹ := by
  rw [D.len_eq ht, heightLength, ← Real.rpow_mul_natCast (by linarith),
    show -(1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]

end QD.Lib.BlockRun
