module

public import QD.Proofs.M8Tail.Step2Shell

/-!
# Step 2 of Lemma 13.9: the inner part of `ξ_m` against a cover of the far set

"Cover each dyadic shell at radius `r'' ≥ r'` by six boxes at distance at least `r''/2` from the inner ball. By (8.13)
the mass sent from the inner part of `ξ_m` to this shell [...] is bounded by [...]".

`near_far_le`: for `X ≥ 0`, a nonnegative row `ξ`, a set `N` of rows (the inner ball) and a set `T` of columns (the far set),
covered by boxes `B'' k` (`k ∈ s`) with `N ⊆ B' k`, the mass `∑_{z ∈ N} ξ_z ∑_{x ∈ T} X_{zx}` is at most
`∑_k ‖𝟙_{B'k} X 𝟙_{B''k}‖ ‖ξ|_N‖₂ √|B''k ∩ Λ|` (`shell_pairing_le` for each box; the overlaps of the cover only add mass, since
every entry is nonnegative). The boxes themselves are in `Step2Rings`.
-/

@[expose] public section

open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

namespace QD.M8Tail

variable {Λ : Finset (Fin 3 → ℤ)}

lemma diag_mul_diag_apply (a b : Λ → ℂ) (X : Matrix Λ Λ ℂ) (z x : Λ) :
    (Matrix.diagonal a * X * Matrix.diagonal b) z x = a z * X z x * b x := by
  simp [Matrix.diagonal_mul, Matrix.mul_diagonal]

lemma indicator_re_mul (B : Finset (Fin 3 → ℤ)) (w : ℂ) (x : Λ) :
    (w * indicator B x).re = if x.1 ∈ B then w.re else 0 := by
  unfold indicator
  split_ifs <;> simp

/-- The pairing of `ξ|_N` with the box sandwich `𝟙_{B'}X𝟙_{B''}𝟙`, for `N ⊆ B'`. -/
lemma re_pairing_eq (X : Matrix Λ Λ ℂ) (ξ : Λ → ℝ) (N : Finset Λ) (B' B'' : Finset (Fin 3 → ℤ))
    (hN : ∀ z ∈ N, z.1 ∈ B') :
    (∑ z, (if z ∈ N then (ξ z : ℂ) else 0) *
        ((Matrix.diagonal (indicator B') * X * Matrix.diagonal (indicator B'')) *ᵥ fun _ => 1) z).re =
      ∑ z ∈ N, ξ z * ∑ x, if x.1 ∈ B'' then (X z x).re else 0 := by
  rw [Complex.re_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ N)]
  have h0 : ∑ z ∈ Finset.univ.filter (fun z => z ∉ N), ((if z ∈ N then (ξ z : ℂ) else 0) *
      ((Matrix.diagonal (indicator B') * X * Matrix.diagonal (indicator B'')) *ᵥ fun _ => 1) z).re = 0 :=
    Finset.sum_eq_zero fun z hz => by
      rw [ite_eq_right (Finset.mem_filter.1 hz).2, zero_mul, Complex.zero_re]
  rw [h0, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
  refine Finset.sum_congr rfl fun z hz => ?_
  have ha : indicator (Λ := Λ) B' z = 1 := by unfold indicator; rw [ite_eq_left (hN z hz)]
  rw [ite_eq_left hz, Complex.re_ofReal_mul, Matrix.mulVec, dotProduct, Complex.re_sum]
  refine congrArg (ξ z * ·) (Finset.sum_congr rfl fun x _ => ?_)
  rw [diag_mul_diag_apply, ha, one_mul, mul_one, indicator_re_mul]

/-- A column in the cover: `Re X_{zx} ≤ ∑_{k ∈ s} 𝟙_{B''k}(x) Re X_{zx}`. -/
lemma re_le_cover {X : Matrix Λ Λ ℂ} (hX : IsNonneg X) {κ : Type*} (s : Finset κ) (B'' : κ → Finset (Fin 3 → ℤ))
    (z x : Λ) (hx : ∃ k ∈ s, x.1 ∈ B'' k) :
    (X z x).re ≤ ∑ k ∈ s, if x.1 ∈ B'' k then (X z x).re else 0 := by
  obtain ⟨k, hk, hxk⟩ := hx
  have h := Finset.single_le_sum (f := fun k => if x.1 ∈ B'' k then (X z x).re else 0)
    (fun k _ => by split_ifs <;> simp [re_nonneg_of hX z x]) hk
  simpa only [ite_eq_left hxk] using h

/-- **The inner part against a cover** (proof of Lemma 13.9). -/
theorem near_far_le {X : Matrix Λ Λ ℂ} (hX : IsNonneg X) {ξ : Λ → ℝ} (hξ : ∀ z, 0 ≤ ξ z) (N T : Finset Λ)
    {κ : Type*} (s : Finset κ) (B' B'' : κ → Finset (Fin 3 → ℤ)) (hN : ∀ k ∈ s, ∀ z ∈ N, z.1 ∈ B' k)
    (hT : ∀ x ∈ T, ∃ k ∈ s, x.1 ∈ B'' k) :
    ∑ z ∈ N, ξ z * ∑ x ∈ T, (X z x).re ≤
      ∑ k ∈ s, ‖Matrix.diagonal (indicator (B' k)) * X * Matrix.diagonal (indicator (B'' k))‖ *
        Real.sqrt (∑ z ∈ N, ξ z ^ 2) * Real.sqrt (∑ z : Λ, ‖(indicator (B'' k) z : ℂ)‖ ^ 2) := by
  have hnn : ∀ k (z x : Λ), 0 ≤ if x.1 ∈ B'' k then (X z x).re else 0 := fun k z x => by
    split_ifs <;> simp [re_nonneg_of hX z x]
  have h1 : ∀ z, ∑ x ∈ T, (X z x).re ≤ ∑ k ∈ s, ∑ x, if x.1 ∈ B'' k then (X z x).re else 0 := fun z => by
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun x hx => re_le_cover hX s B'' z x (hT x hx)).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) fun x _ _ =>
      Finset.sum_nonneg fun k _ => hnn k z x
  calc ∑ z ∈ N, ξ z * ∑ x ∈ T, (X z x).re
      ≤ ∑ z ∈ N, ξ z * ∑ k ∈ s, ∑ x, if x.1 ∈ B'' k then (X z x).re else 0 :=
        Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (h1 z) (hξ z)
    _ = ∑ k ∈ s, ∑ z ∈ N, ξ z * ∑ x, if x.1 ∈ B'' k then (X z x).re else 0 := by
        simp only [Finset.mul_sum]
        exact Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun k hk => by
        rw [← re_pairing_eq X ξ N (B' k) (B'' k) (hN k hk)]
        refine (Complex.re_le_norm _).trans ((shell_pairing_le X (B' k) (B'' k) _).trans (le_of_eq ?_))
        congr 3
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ N), Finset.filter_mem_eq_inter,
          Finset.univ_inter]
        have h0 : ∑ z ∈ Finset.univ.filter (fun z => z ∉ N), ‖(if z ∈ N then (ξ z : ℂ) else 0)‖ ^ 2 = 0 :=
          Finset.sum_eq_zero fun z hz => by rw [ite_eq_right (Finset.mem_filter.1 hz).2]; simp
        rw [h0, add_zero]
        exact Finset.sum_congr rfl fun z hz => by
          rw [ite_eq_left hz, Complex.norm_real, Real.norm_eq_abs, sq_abs]

end QD.M8Tail
