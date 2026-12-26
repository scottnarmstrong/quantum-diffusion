module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation

/-!
# Library: the union of cubes along lattice paths stays connected after deleting a few sites

 In coordinates along the inward directions of a corner, the region is the union of the corner cube of side `w`
and the cubes of side `w` at the vertices of the lattice paths from the corner to the targets, translated back into the cube of
side `L`. After deleting at most `k ≤ w - 2` points, the points with an unmarked coordinate are connected.
-/

@[expose] public section

namespace QD.Lib.PathRegion

/-- The cube of side `w` with lower corner `p`. -/
def cube (p : Fin 3 → ℕ) (w : ℕ) : Finset (Fin 3 → ℕ) :=
  Fintype.piFinset fun i => Finset.Ico (p i) (p i + w)

/-- The vertex translated back just enough for its cube to stay in the cube of side `L`. -/
def clampTo (L w : ℕ) (v : Fin 3 → ℕ) : Fin 3 → ℕ :=
  fun i => min (v i) (L - w)

/-- The lattice path from `0` to `τ` changing one coordinate at a time. -/
def latPath (τ : Fin 3 → ℕ) : Finset (Fin 3 → ℕ) :=
  (Finset.range (τ 0 + 1)).image (fun s => ![s, 0, 0]) ∪ (Finset.range (τ 1 + 1)).image (fun s => ![τ 0, s, 0]) ∪
    (Finset.range (τ 2 + 1)).image (fun s => ![τ 0, τ 1, s])

/-- The union of the corner cube and the cubes along the paths to the targets `T`. -/
def region (L w : ℕ) (T : Finset (Fin 3 → ℕ)) : Finset (Fin 3 → ℕ) :=
  cube 0 w ∪ T.biUnion fun τ => (latPath τ).biUnion fun v => cube (clampTo L w v) w

/-- Nearest neighbours. -/
def Adj1 (t u : Fin 3 → ℕ) : Prop :=
  ∑ i, ((t i : ℤ) - u i).natAbs = 1

lemma mem_cube {p t : Fin 3 → ℕ} {w : ℕ} : t ∈ cube p w ↔ ∀ i, p i ≤ t i ∧ t i < p i + w := by
  simp [cube]

lemma card_cube (p : Fin 3 → ℕ) (w : ℕ) : (cube p w).card = w ^ 3 := by
  simp [cube]

lemma card_latPath_le {τ : Fin 3 → ℕ} {L : ℕ} (hτ : ∀ i, τ i < L) : (latPath τ).card ≤ 3 * L := by
  have h : ∀ (f : ℕ → Fin 3 → ℕ) (i : Fin 3), ((Finset.range (τ i + 1)).image f).card ≤ L := fun f i =>
    Finset.card_image_le.trans (by rw [Finset.card_range]; exact hτ i)
  refine (Finset.card_union_le _ _).trans ?_
  refine (Nat.add_le_add_right (Finset.card_union_le _ _) _).trans ?_
  have h0 := h (fun s => ![s, 0, 0]) 0
  have h1 := h (fun s => ![τ 0, s, 0]) 1
  have h2 := h (fun s => ![τ 0, τ 1, s]) 2
  omega

lemma card_region_le {L w : ℕ} {T : Finset (Fin 3 → ℕ)} (hT : ∀ τ ∈ T, ∀ i, τ i < L) :
    (region L w T).card ≤ w ^ 3 * (1 + T.card * (3 * L)) := by
  have h1 : ∀ τ ∈ T, ((latPath τ).biUnion fun v => cube (clampTo L w v) w).card ≤ 3 * L * w ^ 3 := fun τ hτ =>
    Finset.card_biUnion_le.trans <| by
      simp only [card_cube, Finset.sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (card_latPath_le (hT τ hτ))
  refine (Finset.card_union_le _ _).trans ?_
  have h2 : (T.biUnion fun τ => (latPath τ).biUnion fun v => cube (clampTo L w v) w).card ≤
      T.card * (3 * L * w ^ 3) := by
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum h1).trans_eq ?_)
    rw [Finset.sum_const, smul_eq_mul]
  rw [card_cube]
  refine (Nat.add_le_add_left h2 _).trans_eq ?_
  ring

lemma cube_subset_range {L w : ℕ} {p : Fin 3 → ℕ} (hp : ∀ i, p i + w ≤ L) :
    cube p w ⊆ Fintype.piFinset fun _ => Finset.range L := fun t ht => by
  rw [Fintype.mem_piFinset]
  exact fun i => Finset.mem_range.2 (((mem_cube.1 ht) i).2.trans_le (hp i))

lemma region_subset_range {L w : ℕ} (hw : w ≤ L) (T : Finset (Fin 3 → ℕ)) :
    region L w T ⊆ Fintype.piFinset fun _ => Finset.range L := by
  refine Finset.union_subset (cube_subset_range fun i => by simpa using hw) ?_
  refine Finset.biUnion_subset.2 fun τ _ => Finset.biUnion_subset.2 fun v _ => cube_subset_range fun i => ?_
  unfold clampTo
  omega

/-- The vertex of the path ending at `τ`. -/
lemma mem_latPath_self (τ : Fin 3 → ℕ) : τ ∈ latPath τ := by
  refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨τ 2, Finset.self_mem_range_succ _, ?_⟩)
  funext i
  fin_cases i <;> rfl

lemma target_mem_region {L w : ℕ} (hw : 0 < w) (hwL : w ≤ L) {T : Finset (Fin 3 → ℕ)} {τ : Fin 3 → ℕ} (hτ : τ ∈ T)
    (hτL : ∀ i, τ i < L) : τ ∈ region L w T := by
  refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨τ, hτ, Finset.mem_biUnion.2 ⟨τ, mem_latPath_self τ, ?_⟩⟩)
  refine mem_cube.2 fun i => ?_
  have := hτL i
  unfold clampTo
  omega

/-! ### Connectivity -/

/-- The graph of nearest neighbours among the points of `S`. -/
def stepGraph (S : Set (Fin 3 → ℕ)) : SimpleGraph (Fin 3 → ℕ) :=
  SimpleGraph.fromRel fun t u => t ∈ S ∧ u ∈ S ∧ Adj1 t u

lemma reach_succ {S : Set (Fin 3 → ℕ)} {t : Fin 3 → ℕ} {i : Fin 3} {s : ℕ} (h1 : Function.update t i s ∈ S)
    (h2 : Function.update t i (s + 1) ∈ S) :
    (stepGraph S).Reachable (Function.update t i s) (Function.update t i (s + 1)) := by
  refine SimpleGraph.Adj.reachable ?_
  rw [stepGraph, SimpleGraph.fromRel_adj]
  refine ⟨fun h => ?_, Or.inl ⟨h1, h2, ?_⟩⟩
  · have := congrFun h i
    simp at this
  · unfold Adj1
    have : ∀ j, ((Function.update t i s j : ℤ) - Function.update t i (s + 1) j).natAbs = if j = i then 1 else 0 := by
      intro j
      by_cases hj : j = i
      · subst hj
        simp
      · simp [hj]
    simp only [this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

lemma reach_line {S : Set (Fin 3 → ℕ)} {t : Fin 3 → ℕ} {i : Fin 3} {a : ℕ}
    (h : ∀ s ∈ Finset.uIcc (t i) a, Function.update t i s ∈ S) :
    (stepGraph S).Reachable t (Function.update t i a) := by
  have key : ∀ m n, m ≤ n → (∀ s, m ≤ s → s ≤ n → Function.update t i s ∈ S) →
      (stepGraph S).Reachable (Function.update t i m) (Function.update t i n) := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => exact fun _ => .refl _
    | succ n hmn ih =>
      intro hS
      exact (ih fun s h1 h2 => hS s h1 (h2.trans n.le_succ)).trans
        (reach_succ (hS n hmn n.le_succ) (hS (n + 1) (hmn.trans n.le_succ) le_rfl))
  have h0 := Function.update_eq_self i t
  rcases le_total (t i) a with hle | hle
  · have := key (t i) a hle fun s h1 h2 => h s (by rw [Finset.uIcc_of_le hle]; exact Finset.mem_Icc.2 ⟨h1, h2⟩)
    rwa [h0] at this
  · have := key a (t i) hle fun s h1 h2 => h s (by rw [Finset.uIcc_of_ge hle]; exact Finset.mem_Icc.2 ⟨h1, h2⟩)
    rw [h0] at this
    exact this.symm

/-- A point none of whose coordinates is marked. -/
def Clean (B : Finset (Fin 3 → ℕ)) (h : Fin 3 → ℕ) : Prop :=
  ∀ i, h i ∉ B.image fun t => t i

/-- A point with an unmarked coordinate. -/
def Free (B : Finset (Fin 3 → ℕ)) (t : Fin 3 → ℕ) : Prop :=
  ∃ i, t i ∉ B.image fun u => u i

/-- Within one cube of the region, every point with an unmarked coordinate is joined to a clean point of the cube. -/
lemma reach_cube {R B : Finset (Fin 3 → ℕ)} {p h t : Fin 3 → ℕ} {w : ℕ} (hR : cube p w ⊆ R) (hh : h ∈ cube p w)
    (hc : Clean B h) (ht : t ∈ cube p w) (hf : Free B t) :
    (stepGraph {u | u ∈ R ∧ Free B u}).Reachable t h := by
  obtain ⟨j, hj⟩ := hf
  have hline : ∀ (u : Fin 3 → ℕ), u ∈ cube p w → ∀ i : Fin 3,
      (∀ s, Free B (Function.update u i s) ∨ s ∉ Finset.uIcc (u i) (h i)) →
      (stepGraph {u | u ∈ R ∧ Free B u}).Reachable u (Function.update u i (h i)) ∧
        Function.update u i (h i) ∈ cube p w := by
    intro u hu i hfree
    have hmem : ∀ s ∈ Finset.uIcc (u i) (h i), Function.update u i s ∈ cube p w := by
      intro s hs
      refine mem_cube.2 fun l => ?_
      by_cases hl : l = i
      · subst hl
        rw [Function.update_self]
        have h1 := (mem_cube.1 hu) l
        have h2 := (mem_cube.1 hh) l
        rw [Finset.mem_uIcc] at hs
        omega
      · rw [Function.update_of_ne hl]
        exact (mem_cube.1 hu) l
    exact ⟨reach_line fun s hs => ⟨hR (hmem s hs), (hfree s).resolve_right (fun c => c hs)⟩,
      hmem _ Finset.right_mem_uIcc⟩
  have hfin : ∀ j : Fin 3, j + 1 ≠ j ∧ j + 2 ≠ j ∧ j + 2 ≠ j + 1 ∧ ∀ l : Fin 3, l = j ∨ l = j + 1 ∨ l = j + 2 := by
    decide
  obtain ⟨h1j, h2j, h12, hall⟩ := hfin j
  set t1 := Function.update t (j + 1) (h (j + 1)) with ht1
  set t2 := Function.update t1 (j + 2) (h (j + 2)) with ht2
  have s1 := hline t ht (j + 1) fun s => Or.inl ⟨j, by rwa [Function.update_of_ne h1j.symm]⟩
  have s2 := hline t1 s1.2 (j + 2) fun s => Or.inl ⟨j, by
    rwa [Function.update_of_ne h2j.symm, ht1, Function.update_of_ne h1j.symm]⟩
  have s3 := hline t2 s2.2 j fun s => Or.inl ⟨j + 1, by
    rw [Function.update_of_ne h1j, ht2, Function.update_of_ne h12.symm, ht1, Function.update_self]
    exact hc _⟩
  have e : Function.update t2 j (h j) = h := by
    funext l
    rcases hall l with rfl | rfl | rfl
    · rw [Function.update_self]
    · rw [Function.update_of_ne h1j, ht2, Function.update_of_ne h12.symm, ht1, Function.update_self]
    · rw [Function.update_of_ne h2j, ht2, Function.update_self]
  rw [e] at s3
  exact (s1.1.trans s2.1).trans s3.1

/-- A cube of side at least `|B| + 2` has a clean point away from its lower faces. -/
lemma exists_clean {B : Finset (Fin 3 → ℕ)} {w : ℕ} (hB : B.card + 2 ≤ w) (p : Fin 3 → ℕ) :
    ∃ h, Clean B h ∧ ∀ i, p i + 1 ≤ h i ∧ h i < p i + w := by
  have : ∀ i : Fin 3, ∃ x ∈ Finset.Ico (p i + 1) (p i + w), x ∉ B.image fun t => t i := by
    intro i
    refine Finset.exists_mem_notMem_of_card_lt_card ?_
    refine lt_of_le_of_lt Finset.card_image_le ?_
    rw [Nat.card_Ico]
    omega
  choose h hh hn using this
  exact ⟨h, hn, fun i => Finset.mem_Ico.1 (hh i)⟩

/-- After deleting at most `w - 2` points, all points of the region with an unmarked coordinate are connected to one point. -/
theorem reach_region {L w : ℕ} {T B : Finset (Fin 3 → ℕ)} (hB : B.card + 2 ≤ w) :
    ∃ h0, ∀ t ∈ region L w T, Free B t → (stepGraph {u | u ∈ region L w T ∧ Free B u}).Reachable h0 t := by
  obtain ⟨h0, hc0, hm0⟩ := exists_clean hB 0
  set R := region L w T with hR
  set G := stepGraph {u | u ∈ R ∧ Free B u} with hG
  have hh0 : h0 ∈ cube 0 w := mem_cube.2 fun i => ⟨Nat.zero_le _, (hm0 i).2⟩
  have hcorner : cube 0 w ⊆ R := Finset.subset_union_left
  let P : (Fin 3 → ℕ) → Prop := fun v => ∀ t ∈ cube (clampTo L w v) w, Free B t → G.Reachable h0 t
  have hP0 : P 0 := by
    intro t ht hf
    have e : clampTo L w 0 = 0 := by
      funext i
      simp [clampTo]
    rw [e] at ht
    exact (reach_cube hcorner hh0 hc0 ht hf).symm
  have hstep : ∀ v v' : Fin 3 → ℕ, (∀ i, v' i = v i ∨ v' i = v i + 1) → cube (clampTo L w v) w ⊆ R →
      cube (clampTo L w v') w ⊆ R → P v → P v' := by
    intro v v' hvv h1 h2 hP t ht hf
    obtain ⟨h, hc, hm⟩ := exists_clean hB (clampTo L w v)
    have hin : h ∈ cube (clampTo L w v) w := mem_cube.2 fun i => ⟨(Nat.le_succ _).trans (hm i).1, (hm i).2⟩
    have hin' : h ∈ cube (clampTo L w v') w := by
      refine mem_cube.2 fun i => ?_
      have a := hm i
      have b := hvv i
      unfold clampTo at a ⊢
      omega
    exact (hP h hin ⟨0, hc 0⟩).trans (reach_cube h2 hin' hc ht hf).symm
  refine ⟨h0, fun t ht hf => ?_⟩
  rcases Finset.mem_union.1 ht with ht | ht
  · exact (reach_cube hcorner hh0 hc0 ht hf).symm
  obtain ⟨τ, hτ, ht⟩ := Finset.mem_biUnion.1 ht
  obtain ⟨v, hv, ht⟩ := Finset.mem_biUnion.1 ht
  have hsub : ∀ u ∈ latPath τ, cube (clampTo L w u) w ⊆ R := fun u hu x hx =>
    Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨τ, hτ, Finset.mem_biUnion.2 ⟨u, hu, hx⟩⟩)
  have hseg : ∀ (f : ℕ → Fin 3 → ℕ) (n : ℕ), (∀ s ≤ n, f s ∈ latPath τ) →
      (∀ s i, f (s + 1) i = f s i ∨ f (s + 1) i = f s i + 1) → P (f 0) → ∀ s ≤ n, P (f s) := by
    intro f n hf' hinc h00 s
    induction s with
    | zero => exact fun _ => h00
    | succ s ih =>
      intro hs
      exact hstep _ _ (hinc s) (hsub _ (hf' s (by omega))) (hsub _ (hf' _ hs)) (ih (by omega))
  have m1 : ∀ s ≤ τ 0, ![s, 0, 0] ∈ latPath τ := fun s hs => Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_image.2 ⟨s, Finset.mem_range_succ_iff.2 hs, rfl⟩))
  have m2 : ∀ s ≤ τ 1, ![τ 0, s, 0] ∈ latPath τ := fun s hs => Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_image.2 ⟨s, Finset.mem_range_succ_iff.2 hs, rfl⟩))
  have m3 : ∀ s ≤ τ 2, ![τ 0, τ 1, s] ∈ latPath τ := fun s hs => Finset.mem_union_right _
    (Finset.mem_image.2 ⟨s, Finset.mem_range_succ_iff.2 hs, rfl⟩)
  have q1 := hseg (fun s => ![s, 0, 0]) (τ 0) m1 (fun s i => by fin_cases i <;> simp) (by
    have e : (![0, 0, 0] : Fin 3 → ℕ) = 0 := by
      funext i
      fin_cases i <;> rfl
    change P ![0, 0, 0]
    rw [e]
    exact hP0)
  have q2 := hseg (fun s => ![τ 0, s, 0]) (τ 1) m2 (fun s i => by fin_cases i <;> simp) (q1 _ le_rfl)
  have q3 := hseg (fun s => ![τ 0, τ 1, s]) (τ 2) m3 (fun s i => by fin_cases i <;> simp) (q2 _ le_rfl)
  have hPv : P v := by
    rcases Finset.mem_union.1 hv with hv | hv
    · rcases Finset.mem_union.1 hv with hv | hv
      · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hv
        exact q1 s (Finset.mem_range_succ_iff.1 hs)
      · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hv
        exact q2 s (Finset.mem_range_succ_iff.1 hs)
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hv
      exact q3 s (Finset.mem_range_succ_iff.1 hs)
  exact hPv t ht hf

end QD.Lib.PathRegion
