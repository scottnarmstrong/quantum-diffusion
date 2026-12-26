module

public import QD.Lib.ReconBoxes
public import QD.Proofs.M11Reconstruction.Local
import Mathlib.Algebra.Order.Chebyshev

/-!
# Lemma 16.6: the path between two boxes (§16.3)

`b_{m,m+k}` is bounded by `|k|₁` adjacent differences, at offsets from `m` which depend on `k` only.
-/

public section

namespace QD.M11Reconstruction

/-- `c` lies coordinatewise between `0` and `k`. -/
@[expose] def Between (k c : Site) : Prop :=
  ∀ i, min 0 (k i) ≤ c i ∧ c i ≤ max 0 (k i)

/-- The point after `s` unit steps in the coordinate `i` on the path from `0` to `d`. -/
private def stepPoint (d : Site) (i : Fin 3) (s : ℕ) : Site :=
  fun j => if j < i then d j else if j = i then (d i).sign * s else 0

private lemma stepValues_add (b e : ℤ) :
    stepValues b (b + e) = (List.range e.natAbs).map fun s : ℕ => b + e.sign * ((s + 1 : ℕ) : ℤ) := by
  have h : stepValues b (b + e) = if b ≤ b + e then (List.range (b + e - b).toNat).map fun s => b + s + 1
      else (List.range (b - (b + e)).toNat).map fun s => b - s - 1 :=
    rfl
  rw [h]
  simp only [List.pure_def, List.bind_eq_flatMap, ← List.map_eq_flatMap]
  split_ifs with he
  · have h1 : (b + e - b).toNat = e.natAbs := by omega
    rw [h1, List.map_map]
    refine List.map_congr_left fun s hs => ?_
    have hs' := List.mem_range.1 hs
    have h2 : e.sign = 1 := Int.sign_eq_one_of_pos (by omega)
    simp only [Function.comp_apply, h2]
    push_cast
    ring
  · have h1 : (b - (b + e)).toNat = e.natAbs := by omega
    rw [h1, List.map_map]
    refine List.map_congr_left fun s _ => ?_
    have h2 : e.sign = -1 := Int.sign_eq_neg_one_of_neg (by omega)
    simp only [Function.comp_apply, h2]
    push_cast
    ring

private lemma pathB_boxPath_eq (boxes : Site → Finset Site) (p : EdgeScalarField Site) (a d : Site) :
    pathB boxes p (boxPath a (a + d)) = ∑ i : Fin 3, ∑ s ∈ Finset.range (d i).natAbs,
      adjacentB (boxes (a + stepPoint d i s)) (boxes (a + stepPoint d i (s + 1))) p := by
  have h0 : (stepValues (a 0) ((a + d) 0)).map (fun v => ![v, a 1, a 2]) =
      (List.range (d 0).natAbs).map (fun s => a + stepPoint d 0 (s + 1)) := by
    rw [Pi.add_apply, stepValues_add, List.map_map]
    refine List.map_congr_left fun s _ => funext fun j => ?_
    fin_cases j <;> simp [stepPoint]
  have h1 : (stepValues (a 1) ((a + d) 1)).map (fun v => ![(a + d) 0, v, a 2]) =
      (List.range (d 1).natAbs).map (fun s => a + stepPoint d 1 (s + 1)) := by
    rw [Pi.add_apply a d 1, stepValues_add, List.map_map]
    refine List.map_congr_left fun s _ => funext fun j => ?_
    fin_cases j <;> simp [stepPoint]
  have h2 : (stepValues (a 2) ((a + d) 2)).map (fun v => ![(a + d) 0, (a + d) 1, v]) =
      (List.range (d 2).natAbs).map (fun s => a + stepPoint d 2 (s + 1)) := by
    rw [Pi.add_apply a d 2, stepValues_add, List.map_map]
    refine List.map_congr_left fun s _ => funext fun j => ?_
    fin_cases j <;> simp [stepPoint]
  have e0 : a + stepPoint d 0 0 = a := funext fun j => by
    fin_cases j <;> simp [stepPoint]
  have e1 : a + stepPoint d 0 (d 0).natAbs = a + stepPoint d 1 0 := funext fun j => by
    fin_cases j <;> simp [stepPoint, Int.sign_mul_abs]
  have e2 : a + stepPoint d 1 (d 1).natAbs = a + stepPoint d 2 0 := funext fun j => by
    fin_cases j <;> simp [stepPoint, Int.sign_mul_abs]
  have hpath : boxPath a (a + d) = (a + stepPoint d 0 0) ::
      ((List.range (d 0).natAbs).map (fun s => a + stepPoint d 0 (s + 1)) ++
        ((List.range (d 1).natAbs).map (fun s => a + stepPoint d 1 (s + 1)) ++
          ((List.range (d 2).natAbs).map (fun s => a + stepPoint d 2 (s + 1)) ++ []))) := by
    rw [List.append_nil, ← List.append_assoc, e0, ← h0, ← h1, ← h2]
    rfl
  rw [hpath, Lib.ReconBoxes.pathB_range_sum boxes (fun s => a + stepPoint d 0 s), e1,
    Lib.ReconBoxes.pathB_range_sum boxes (fun s => a + stepPoint d 1 s), e2,
    Lib.ReconBoxes.pathB_range_sum boxes (fun s => a + stepPoint d 2 s), Lib.ReconBoxes.pathB_single,
    Fin.sum_univ_three]
  ring

private lemma abs_pathB_boxPath (d : Site) :
    ∃ off : (Σ i : Fin 3, Fin (d i).natAbs) → Site,
      (∀ j, Between d (off j) ∧ Between d (off j + coordVec j.1)) ∧
      ∀ (boxes : Site → Finset Site) (p : EdgeScalarField Site) (a : Site),
        |pathB boxes p (boxPath a (a + d))| ≤
          ∑ j, |adjacentB (boxes (a + off j)) (boxes (a + off j + coordVec j.1)) p| := by
  set off : (Σ i : Fin 3, Fin (d i).natAbs) → Site := fun j =>
    if 0 < d j.1 then stepPoint d j.1 j.2 else stepPoint d j.1 (j.2 + 1) with hoff
  have hcase : ∀ (i : Fin 3) (s : ℕ), s < (d i).natAbs →
      (0 < d i → stepPoint d i s + coordVec i = stepPoint d i (s + 1)) ∧
      (¬0 < d i → stepPoint d i (s + 1) + coordVec i = stepPoint d i s) := by
    intro i s hs
    constructor
    · intro h
      funext j
      have h1 : (d i).sign = 1 := Int.sign_eq_one_of_pos h
      rcases eq_or_ne j i with rfl | hj
      · simp [stepPoint, coordVec, h1]
      · simp [stepPoint, coordVec, hj]
    · intro h
      funext j
      have h1 : (d i).sign = -1 := Int.sign_eq_neg_one_of_neg (by omega)
      rcases eq_or_ne j i with rfl | hj
      · simp [stepPoint, coordVec, h1]
      · simp [stepPoint, coordVec, hj]
  have hbet : ∀ (i : Fin 3) (s : ℕ), s ≤ (d i).natAbs → Between d (stepPoint d i s) := by
    intro i s hs j
    unfold stepPoint
    split_ifs with h1 h2
    · omega
    · subst h2
      rcases lt_trichotomy (d j) 0 with h | h | h
      · rw [Int.sign_eq_neg_one_of_neg h]
        omega
      · rw [h, Int.sign_zero, zero_mul]
        omega
      · rw [Int.sign_eq_one_of_pos h]
        omega
    · omega
  refine ⟨off, fun j => ?_, fun boxes p a => ?_⟩
  · obtain ⟨i, s, hs⟩ := j
    have h1 := hbet i s hs.le
    have h2 := hbet i (s + 1) hs
    simp only [hoff]
    split_ifs with h
    · rw [(hcase i s hs).1 h]
      exact ⟨h1, h2⟩
    · rw [(hcase i s hs).2 h]
      exact ⟨h2, h1⟩
  · rw [pathB_boxPath_eq, Fintype.sum_sigma]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [hoff]
    split_ifs with h
    · rw [add_assoc, (hcase i s s.2).1 h]
    · rw [add_assoc, (hcase i s s.2).2 h, Lib.ReconBoxes.adjacentB_swap, abs_neg]

private lemma card_steps_le (d : Site) :
    (Fintype.card (Σ i : Fin 3, Fin (d i).natAbs) : ℝ) ≤ 2 * Site.norm d := by
  have h0 : (0 : ℝ) ≤ Site.norm d := norm_nonneg _
  have h1 : Site.norm d ^ 2 = ∑ i, (d i : ℝ) ^ 2 := EuclideanSpace.real_norm_sq_eq _
  have h2 : (Fintype.card (Σ i : Fin 3, Fin (d i).natAbs) : ℝ) = ∑ i, |(d i : ℝ)| := by
    rw [Fintype.card_sigma, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.card_fin, Nat.cast_natAbs, Int.cast_abs]
  have h3 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |(d i : ℝ)|)
  simp only [sq_abs, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] at h3
  rw [h2]
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [mul_pow, h1]
  have h4 : 0 ≤ ∑ i, (d i : ℝ) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

/-- `b_{m,m+k}` is a sum of at most `2|k|` adjacent differences, at offsets depending on `k` only (§16.3, proof of
Lemma 16.6). -/
lemma abs_reconB_le (k : Site) :
    ∃ (κ : Type) (_ : Fintype κ) (off : κ → Site) (dir : κ → Fin 3),
      (Fintype.card κ : ℝ) ≤ 2 * Site.norm k ∧
      (∀ j, Between k (off j) ∧ Between k (off j + coordVec (dir j))) ∧
      ∀ (boxes : Site → Finset Site) (p : EdgeScalarField Site) (m : Site),
        |reconB boxes p m (m + k)| ≤
          ∑ j, |adjacentB (boxes (m + off j)) (boxes (m + off j + coordVec (dir j))) p| := by
  have hrec : ∀ (boxes : Site → Finset Site) (p : EdgeScalarField Site) (m m' : Site),
      reconB boxes p m m' = if m = m' then 0
        else if LexLT m m' then pathB boxes p (boxPath m m')
        else pathB boxes p (boxPath m' m).reverse :=
    fun _ _ _ _ => rfl
  have hlex : ∀ m : Site, LexLT m (m + k) ↔ LexLT 0 k := fun m => by
    simp only [LexLT, Pi.add_apply, Pi.zero_apply]
    omega
  by_cases hk : LexLT 0 k
  · obtain ⟨off, hbet, h⟩ := abs_pathB_boxPath k
    refine ⟨_, inferInstance, off, fun j => j.1, card_steps_le k, hbet, fun boxes p m => ?_⟩
    rw [hrec]
    split_ifs with h1 h2
    · rw [abs_zero]
      exact Finset.sum_nonneg fun _ _ => abs_nonneg _
    · exact h boxes p m
    · exact absurd ((hlex m).2 hk) h2
  · obtain ⟨off, hbet, h⟩ := abs_pathB_boxPath (-k)
    have hcard : (Fintype.card (Σ i : Fin 3, Fin ((-k) i).natAbs) : ℝ) ≤ 2 * Site.norm k := by
      have e : Site.norm (-k) = Site.norm k := by
        have e' : Site.toE (-k) = -Site.toE k := by
          unfold Site.toE
          rw [← WithLp.toLp_neg]
          exact congrArg _ (funext fun i => by simp)
        rw [Site.norm, Site.norm, e', norm_neg]
      exact (card_steps_le (-k)).trans_eq (by rw [e])
    have hb : ∀ c, Between (-k) c → Between k (k + c) := fun c hc i => by
      have := hc i
      simp only [Pi.neg_apply, Pi.add_apply] at this ⊢
      omega
    refine ⟨_, inferInstance, fun j => k + off j, fun j => j.1, hcard,
      fun j => ⟨hb _ (hbet j).1, by rw [add_assoc]; exact hb _ (hbet j).2⟩, fun boxes p m => ?_⟩
    rw [hrec]
    split_ifs with h1 h2
    · rw [abs_zero]
      exact Finset.sum_nonneg fun _ _ => abs_nonneg _
    · exact absurd ((hlex m).1 h2) hk
    · rw [Lib.ReconBoxes.pathB_reverse, abs_neg]
      have e : m = m + k + -k := by rw [add_neg_cancel_right]
      have h' := h boxes p (m + k)
      rw [← e] at h'
      simpa only [add_assoc] using h'

end QD.M11Reconstruction
