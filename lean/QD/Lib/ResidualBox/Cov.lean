module

public import QD.Lib.ResidualBox.Basic
public import QD.Lib.Direction

/-!
# Library: The covariance of the directions at a root, and the counting of roots at a site

`∑_{ι ∈ 𝗋} |αᵗ V_ι β|² = M⁻¹ ∑_{p,t} (S_𝗋)_{p t} |α_p|² |β_t|²`, the sites of a root, and the bound `7` on the number of roots at
a site.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.Lib.ResidualBox

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The covariance identity of the directions at a root. -/
lemma cov_identity (S : Matrix Λ Λ ℝ) (hS : ∀ x y, 0 ≤ S x y) (hsymm : ∀ x y, S x y = S y x) (r : Root Λ)
    (α β : Λ × Fin M → ℂ) :
    ∑ ι : CubeDirection Λ M with ι.root = r, ‖∑ p, ∑ t, α p * direction S ι p t * β t‖ ^ 2 =
      (M : ℝ)⁻¹ * ∑ p, ∑ t, rootMatrix S r p.1 t.1 * (‖α p‖ ^ 2 * ‖β t‖ ^ 2) := by
  apply Complex.ofReal_injective
  push_cast
  have hconj : ∀ ι : CubeDirection Λ M, conj (∑ p, ∑ t, α p * direction S ι p t * β t) =
      ∑ p', ∑ t', conj (α p') * direction S ι t' p' * conj (β t') := by
    intro ι
    simp only [map_sum, map_mul]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun t _ => ?_
    have h := (Lib.Direction.isHermitian_direction S ι).apply t p
    rw [Complex.star_def] at h
    rw [h]
  have e1 : ∀ ι : CubeDirection Λ M, ((‖∑ p, ∑ t, α p * direction S ι p t * β t‖ : ℂ)) ^ 2 =
      ∑ c, ∑ d, ∑ a, ∑ b, α a * β b * conj (α c) * conj (β d) * (direction S ι a b * direction S ι d c) := by
    intro ι
    rw [← Complex.mul_conj', hconj]
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => ?_
    ring
  simp only [e1]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  have e3 : ∀ a b, ∑ ι : CubeDirection Λ M with ι.root = r,
      α a * β b * conj (α c) * conj (β d) * (direction S ι a b * direction S ι d c) =
      α a * β b * conj (α c) * conj (β d) * (if d = b ∧ c = a then (rootMatrix S r a.1 b.1 : ℂ) / M else 0) := by
    intro a b
    simp only [← Finset.mul_sum]
    rw [Lib.Direction.sum_direction_mul S hS hsymm r a b d c]
  calc ∑ ι : CubeDirection Λ M with ι.root = r, ∑ a, ∑ b,
        α a * β b * conj (α c) * conj (β d) * (direction S ι a b * direction S ι d c)
      = ∑ a, ∑ b, ∑ ι : CubeDirection Λ M with ι.root = r,
        α a * β b * conj (α c) * conj (β d) * (direction S ι a b * direction S ι d c) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := by
        simp only [e3, mul_ite, mul_zero, ite_and]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        rw [← Complex.mul_conj' (α c), ← Complex.mul_conj' (β d)]
        ring

/-- The directions of a root. -/
abbrev rootDirs (r : Root Λ) : Finset (CubeDirection Λ M) :=
  Finset.univ.filter (fun ι : CubeDirection Λ M => ι.root = r)

/-- The sites of a root. -/
def rootSites : Root Λ → Finset Λ
  | .inl x => {x}
  | .inr b => {b.1.1, b.upper}

lemma card_rootSites_le (r : Root Λ) : (rootSites r).card ≤ 2 := by
  cases r with
  | inl x => simp [rootSites]
  | inr b => exact Finset.card_le_two

lemma mem_rootSites_iff (x : Λ) (r : Root Λ) :
    x ∈ rootSites r ↔ r = .inl x ∨ ∃ b : BondIndex Λ, r = .inr b ∧ (b.1.1 = x ∨ b.upper = x) := by
  cases r with
  | inl z =>
    simp only [rootSites, Finset.mem_singleton, Sum.inl.injEq, reduceCtorEq, false_and, exists_false, or_false]
    exact eq_comm
  | inr b =>
    simp only [rootSites, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, Sum.inr.injEq, false_or]
    constructor
    · rintro (h | h)
      · exact ⟨b, rfl, Or.inl h.symm⟩
      · exact ⟨b, rfl, Or.inr h.symm⟩
    · rintro ⟨b', rfl, h | h⟩
      · exact Or.inl h.symm
      · exact Or.inr h.symm

/-- At most seven roots contain a site. -/
lemma card_roots_at_le (x : Λ) : (Finset.univ.filter (fun r : Root Λ => x ∈ rootSites r)).card ≤ 7 := by
  have hA3 : (Finset.univ.filter (fun b : BondIndex Λ => b.1.1 = x)).card ≤ 3 := by
    have := Finset.card_le_card_of_injOn (fun b : BondIndex Λ => b.1.2)
      (s := Finset.univ.filter (fun b : BondIndex Λ => b.1.1 = x)) (t := (Finset.univ : Finset (Fin 3)))
      (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) (by
        intro b hb b' hb' h
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hb hb'
        exact Subtype.ext (Prod.ext (hb.trans hb'.symm) h))
    simpa using this
  have hB3 : (Finset.univ.filter (fun b : BondIndex Λ => b.upper = x)).card ≤ 3 := by
    have := Finset.card_le_card_of_injOn (fun b : BondIndex Λ => b.1.2)
      (s := Finset.univ.filter (fun b : BondIndex Λ => b.upper = x)) (t := (Finset.univ : Finset (Fin 3)))
      (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) (by
        intro b hb b' hb' h
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hb hb'
        have h1 : b.1.1.1 + coordVec b.1.2 = b'.1.1.1 + coordVec b'.1.2 := by
          have := congrArg Subtype.val (hb.trans hb'.symm)
          simpa [BondIndex.upper] using this
        have h2 : b.1.1.1 = b'.1.1.1 := by
          have h' : (fun b : BondIndex Λ => b.1.2) b = (fun b : BondIndex Λ => b.1.2) b' := h
          simp only at h'
          rw [h'] at h1
          exact add_right_cancel h1
        exact Subtype.ext (Prod.ext (Subtype.ext h2) h))
    simpa using this
  set A : Finset (BondIndex Λ) := Finset.univ.filter (fun b => b.1.1 = x) with hA
  set B : Finset (BondIndex Λ) := Finset.univ.filter (fun b => b.upper = x) with hB
  have hsub : Finset.univ.filter (fun r : Root Λ => x ∈ rootSites r) ⊆
      insert (Sum.inl x) ((A ∪ B).map ⟨Sum.inr, Sum.inr_injective⟩) := by
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_rootSites_iff] at hr
    rcases hr with rfl | ⟨b, rfl, h | h⟩
    · exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem (Finset.mem_map.2 ⟨b, Finset.mem_union_left _ ?_, rfl⟩)
      simp [hA, h]
    · refine Finset.mem_insert_of_mem (Finset.mem_map.2 ⟨b, Finset.mem_union_right _ ?_, rfl⟩)
      simp [hB, h]
  calc _ ≤ (insert (Sum.inl x) ((A ∪ B).map ⟨Sum.inr, Sum.inr_injective⟩)).card := Finset.card_le_card hsub
    _ ≤ ((A ∪ B).map ⟨Sum.inr, Sum.inr_injective⟩).card + 1 := Finset.card_insert_le _ _
    _ = (A ∪ B).card + 1 := by rw [Finset.card_map]
    _ ≤ A.card + B.card + 1 := by
        have := Finset.card_union_le A B
        omega
    _ ≤ 7 := by omega

/-- Summing a nonnegative site function over the sites of the roots of `𝒮`. -/
lemma sum_roots_sites_le (𝒮 : Finset (Root Λ)) (F : Λ → ℝ) (hF : ∀ x, 0 ≤ F x) :
    ∑ r ∈ 𝒮, ∑ x ∈ rootSites r, F x ≤ 7 * ∑ x, F x := by
  calc ∑ r ∈ 𝒮, ∑ x ∈ rootSites r, F x ≤ ∑ r : Root Λ, ∑ x ∈ rootSites r, F x :=
        Finset.sum_le_univ_sum_of_nonneg fun r => Finset.sum_nonneg fun x _ => hF x
    _ = ∑ r : Root Λ, ∑ x, if x ∈ rootSites r then F x else 0 := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    _ = ∑ x, ((Finset.univ.filter (fun r : Root Λ => x ∈ rootSites r)).card : ℝ) * F x := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ x, 7 * F x := by
        gcongr with x
        · exact hF x
        · exact_mod_cast card_roots_at_le x
    _ = 7 * ∑ x, F x := by rw [Finset.mul_sum]

lemma rootMatrix_eq_zero_of (S : Matrix Λ Λ ℝ) (r : Root Λ) (x y : Λ)
    (h : ¬ (x ∈ rootSites r ∧ y ∈ rootSites r)) : rootMatrix S r x y = 0 := by
  cases r with
  | inl z =>
    simp only [rootMatrix]
    refine ite_eq_right_iff.2 fun h1 => absurd ⟨?_, ?_⟩ h
    · simp [rootSites, h1.1]
    · simp [rootSites, h1.2]
  | inr b =>
    simp only [rootMatrix]
    refine ite_eq_right_iff.2 fun h1 => absurd ⟨?_, ?_⟩ h
    · rcases h1 with h1 | h1 <;> simp [rootSites, h1.1]
    · rcases h1 with h1 | h1 <;> simp [rootSites, h1.2]

lemma rootMatrix_nonneg (S : Matrix Λ Λ ℝ) (hS : ∀ x y, 0 ≤ S x y) (r : Root Λ) (x y : Λ) :
    0 ≤ rootMatrix S r x y := by
  cases r with
  | inl z =>
    simp only [rootMatrix]
    split_ifs
    · exact hS x y
    · exact le_rfl
  | inr b =>
    simp only [rootMatrix]
    split_ifs
    · exact hS x y
    · exact le_rfl

lemma rootMatrix_le (S : Matrix Λ Λ ℝ) (hS : ∀ x y, 0 ≤ S x y) (r : Root Λ) (x y : Λ) :
    rootMatrix S r x y ≤ S x y := by
  cases r with
  | inl z =>
    simp only [rootMatrix]
    split_ifs
    · exact le_rfl
    · exact hS x y
  | inr b =>
    simp only [rootMatrix]
    split_ifs
    · exact le_rfl
    · exact hS x y

/-- A row of an orbital matrix against `‖P_y Z‖`. -/
lemma row_sq_le_site (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (t : Λ × Fin M) :
    ∑ q, ‖Z t q‖ ^ 2 ≤ ‖siteProj M t.1 * Z‖ ^ 2 := by
  have e : ∀ q, (siteProj M t.1 * Z) t q = Z t q := by
    intro q
    simp [siteProj, Matrix.diagonal_mul]
  simpa only [e] using QD.Lib.Approx.sum_norm_sq_row_le (siteProj M t.1 * Z) t

/-- A column of an orbital matrix against `‖Z P_y‖`. -/
lemma col_sq_le_site (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (t : Λ × Fin M) :
    ∑ q, ‖Z q t‖ ^ 2 ≤ ‖Z * siteProj M t.1‖ ^ 2 := by
  have e : ∀ q, (Z * siteProj M t.1) q t = Z q t := by
    intro q
    simp [siteProj, Matrix.mul_diagonal]
  simpa only [e] using Lib.NormSq.sum_norm_sq_col_le (Z * siteProj M t.1) t

/-- The sum over the orbital copies of a row of `S`. -/
lemma sum_orbital_row (S : Matrix Λ Λ ℝ) (x : Λ) : ∑ t : Λ × Fin M, S x t.1 = M * ∑ y, S x y := by
  rw [Fintype.sum_prod_type]
  simp [Finset.mul_sum]

/-- The covariance bound for an entry of `A V_ι B`, summed over the directions of `𝒮`. -/
lemma cov_entry_le (S : Matrix Λ Λ ℝ) (hS : ∀ x y, 0 ≤ S x y) (hsymm : ∀ x y, S x y = S y x)
    (𝒮 : Finset (Root Λ)) (hsum : ∀ x y, ∑ r ∈ 𝒮, rootMatrix S r x y ≤ S x y)
    (A B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (i j : Λ × Fin M) :
    ∑ k ∈ 𝒮.sigma rootDirs, ‖(A * direction (M := M) S k.2 * B) i j‖ ^ 2 ≤
      (M : ℝ)⁻¹ * ∑ p, ∑ t, S p.1 t.1 * (‖A i p‖ ^ 2 * ‖B t j‖ ^ 2) := by
  have e : ∀ ι : CubeDirection Λ M, (A * direction S ι * B) i j = ∑ p, ∑ t, A i p * direction S ι p t * B t j := by
    intro ι
    simp only [Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_comm
  rw [Finset.sum_sigma]
  simp only [e]
  simp only [rootDirs]
  simp only [cov_identity S hS hsymm]
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Nat.cast_nonneg M))
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hsum p.1 t.1) (mul_nonneg (sq_nonneg _) (sq_nonneg _))

end QD.Lib.ResidualBox
