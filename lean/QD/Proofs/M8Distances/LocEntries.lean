module

public import QD.Defs.M1.Lattice
public import QD.Lib.Walk

/-!
# Lemma 13.8: localization gives small entries outside the enlargements (proof of Lemma 13.8)

"Choose their precision so the errors per entry are below `ℓ_in^{-10⁶C_vol}` outside the enlargement of the group by
`h̃_in ℓ_in^{4·10⁻⁸}`, including after summing the directions in the group." "By Step 1 those outside contribute at most
`ℓ_in^{-10⁵C_vol}`, even after summing over groups".

Lemma 7.10 and `M3LocderivClaim` give an approximant `Z'` supported within `ℓ^∞` distance `D` of a site `o`, with
`‖Z - Z'‖ ≤ δ` in operator norm (their `locS D r Z`, with `o = r.site`). Outside the support every entry of `Z` is an entry of
`Z - Z'`, hence at most `δ` (`norm_entry_le_of_approx`). So for a set `U` containing the ball of radius `D` around `o`, the sum
`β₂` of Corollary 6.11 over the pairs not both in `U` is at most `|Λ|²δ` (`farSum_le_of_loc`), and at most `|ι||Λ|²δ` after
summing over a family of groups (`sum_farSum_le`). The enlargement of a box by `d ≥ D` contains the ball around any of its sites
(`mem_box_enlarge`) and is a box with sides at most `n + 2d` (`isBoxWithSidesAtMost_enlarge`).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M8Distances

variable {Λ : Finset (Fin 3 → ℤ)}

/-- **Outside the support of an approximant**, an entry is at most the approximation error. -/
lemma norm_entry_le_of_approx {Z Z' : Matrix Λ Λ ℂ} {P : Λ → Prop} {δ : ℝ}
    (hs : ∀ x y, Z' x y ≠ 0 → P x ∧ P y) (hZ : matOpNorm (Z - Z') ≤ δ) {x y : Λ} (hxy : ¬(P x ∧ P y)) :
    ‖Z x y‖ ≤ δ := by
  have h0 : Z' x y = 0 := by
    by_contra h
    exact hxy (hs x y h)
  have h := QD.Lib.Walk.norm_entry_le_norm (Z - Z') x y
  rw [Matrix.sub_apply, h0, sub_zero] at h
  exact h.trans hZ

/-- **The far entry sum** (`β₂` of Corollary 6.11 for one matrix) from an approximant supported in `U`. -/
lemma farSum_le_of_approx {Z Z' : Matrix Λ Λ ℂ} {P : Λ → Prop} {δ : ℝ} {U : Finset (Fin 3 → ℤ)}
    (hs : ∀ x y, Z' x y ≠ 0 → P x ∧ P y) (hZ : matOpNorm (Z - Z') ≤ δ) (hU : ∀ x, P x → x.1 ∈ U) :
    ∑ p : Λ × Λ with ¬(p.1.1 ∈ U ∧ p.2.1 ∈ U), ‖Z p.1 p.2‖ ≤ (Fintype.card Λ : ℝ) ^ 2 * δ := by
  have hδ : 0 ≤ δ := (norm_nonneg (Z - Z')).trans hZ
  calc ∑ p : Λ × Λ with ¬(p.1.1 ∈ U ∧ p.2.1 ∈ U), ‖Z p.1 p.2‖
      ≤ ∑ p : Λ × Λ with ¬(p.1.1 ∈ U ∧ p.2.1 ∈ U), (fun _ => δ) p :=
        Finset.sum_le_sum fun p hp => norm_entry_le_of_approx hs hZ fun h =>
          (Finset.mem_filter.1 hp).2 ⟨hU _ h.1, hU _ h.2⟩
    _ ≤ ∑ _p : Λ × Λ, δ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => hδ
    _ = (Fintype.card Λ : ℝ) ^ 2 * δ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul]
        push_cast
        ring

/-- **The far entry sum from a localization near a site** (the form `locS D r Z` of Lemma 7.10 and `M3LocderivClaim`, with
`o = r.site`): if `U` contains every site within distance `D` of `o`, the entries off `U × U` sum to at most `|Λ|²δ`. -/
lemma farSum_le_of_loc {Z : Matrix Λ Λ ℂ} {o : Fin 3 → ℤ} {D δ : ℝ} {U : Finset (Fin 3 → ℤ)}
    (h : ∃ Z' : Matrix Λ Λ ℂ, (∀ x y, Z' x y ≠ 0 → (supDist x.1 o : ℝ) ≤ D ∧ (supDist y.1 o : ℝ) ≤ D) ∧
      matOpNorm (Z - Z') ≤ δ)
    (hU : ∀ x : Λ, (supDist x.1 o : ℝ) ≤ D → x.1 ∈ U) :
    ∑ p : Λ × Λ with ¬(p.1.1 ∈ U ∧ p.2.1 ∈ U), ‖Z p.1 p.2‖ ≤ (Fintype.card Λ : ℝ) ^ 2 * δ := by
  obtain ⟨Z', hs, hZ⟩ := h
  exact farSum_le_of_approx (P := fun x => (supDist x.1 o : ℝ) ≤ D) hs hZ hU

/-- **Summing over the groups**: `β₂ ≤ |ι|ε` when each group contributes at most `ε`. -/
lemma sum_farSum_le {ι : Type*} [Fintype ι] (Y : ι → Matrix Λ Λ ℂ) (U : ι → Finset (Fin 3 → ℤ)) {ε : ℝ}
    (h : ∀ i, ∑ p : Λ × Λ with ¬(p.1.1 ∈ U i ∧ p.2.1 ∈ U i), ‖Y i p.1 p.2‖ ≤ ε) :
    ∑ i, ∑ p : Λ × Λ with ¬(p.1.1 ∈ U i ∧ p.2.1 ∈ U i), ‖Y i p.1 p.2‖ ≤ Fintype.card ι * ε := by
  calc ∑ i, ∑ p : Λ × Λ with ¬(p.1.1 ∈ U i ∧ p.2.1 ∈ U i), ‖Y i p.1 p.2‖ ≤ ∑ _i : ι, ε :=
        Finset.sum_le_sum fun i _ => h i
    _ = Fintype.card ι * ε := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- A coordinate difference is at most the `ℓ^∞` distance. -/
lemma abs_sub_le_supDist (x o : Fin 3 → ℤ) (i : Fin 3) : |x i - o i| ≤ (supDist x o : ℤ) := by
  have h : (x i - o i).natAbs ≤ supDist x o :=
    Finset.le_sup (f := fun i => (x i - o i).natAbs) (Finset.mem_univ i)
  rw [← Int.natCast_natAbs]
  exact_mod_cast h

/-- **The enlargement of a box by `d` contains the ball of radius `d` around each of its sites.** -/
lemma mem_box_enlarge {lo hi o x : Fin 3 → ℤ} (ho : o ∈ box lo hi) {d : ℕ} (hx : supDist x o ≤ d) :
    x ∈ box (lo - fun _ => (d : ℤ)) (hi + fun _ => (d : ℤ)) := by
  rw [box, Finset.mem_Icc] at ho ⊢
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have h1 := abs_sub_le_supDist x o i
    have h2 := ho.1 i
    have h3 : (supDist x o : ℤ) ≤ d := by exact_mod_cast hx
    simp only [Pi.sub_apply]
    linarith [neg_abs_le (x i - o i)]
  · have h1 := abs_sub_le_supDist x o i
    have h2 := ho.2 i
    have h3 : (supDist x o : ℤ) ≤ d := by exact_mod_cast hx
    simp only [Pi.add_apply]
    linarith [le_abs_self (x i - o i)]

/-- **The enlargement of a box by `d` has sides at most `n + 2d`.** -/
lemma isBoxWithSidesAtMost_enlarge {n : ℝ} {lo hi : Fin 3 → ℤ} (hlo : lo ≤ hi) (hn : ∀ i, (boxSide lo hi i : ℝ) ≤ n)
    (d : ℕ) : IsBoxWithSidesAtMost (n + 2 * d) (box (lo - fun _ => (d : ℤ)) (hi + fun _ => (d : ℤ))) := by
  refine ⟨_, _, fun i => ?_, rfl, fun i => ?_⟩
  · have h : lo i ≤ hi i := hlo i
    simp only [Pi.sub_apply, Pi.add_apply]
    linarith [(Int.natCast_nonneg d : (0 : ℤ) ≤ d)]
  · have h := hn i
    simp only [boxSide, Pi.sub_apply, Pi.add_apply] at h ⊢
    push_cast at h ⊢
    linarith

end QD.M8Distances
