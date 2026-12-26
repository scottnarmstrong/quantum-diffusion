module

public import QD.Lib.M9FullCore.Geometry
public import QD.Lib.M9FullCore.Shift
public import QD.Lib.BlockRunTimes
public import QD.Lib.M9TransportShared
public import QD.Statements.M9.M9WalkClaim

/-!
# Lemma 14.20: geometric and kernel facts for Step 2

`cell_site`: every cell of the grid of the full cube lies in the inward subcube of one of
its own sites, within `L` of it. `height_facts`: the length `h = (J^{-2} + J^{-10})^{-1/2}` lies in `[J/2, 2J]` and is at least
`1`. `walk_at`: the walk-kernel bound of (14.32) (`QD.M9WalkClaim.Stmt`) at `z₀ = E + iJ^{-10}` in the form of `full_asm`.
-/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace QD.Lib.M9FullCore

/-- Points of one cell are within the grid diameter. -/
lemma supDist_le_gridDiameter {Λ : Finset (Fin 3 → ℤ)} {𝒢 : Finpartition Λ} {Q : Finset (Fin 3 → ℤ)} (hQ : Q ∈ 𝒢.parts)
    {x y : Fin 3 → ℤ} (hx : x ∈ Q) (hy : y ∈ Q) : supDist x y ≤ M3.gridDiameter 𝒢 := by
  unfold M3.gridDiameter
  refine le_trans ?_ (Finset.le_sup (f := fun Q => Q.sup fun x => Q.sup fun y => supDist x y) hQ)
  refine le_trans ?_ (Finset.le_sup (f := fun x => Q.sup fun y => supDist x y) hx)
  exact Finset.le_sup (f := fun y => supDist x y) hy

/-- **The subcube of a cell.** -/
lemma cell_site {a₀ : Fin 3 → ℤ} {n m : ℕ} {J L : ℝ} (hJ : 1 ≤ J) {𝒢 : Finpartition (cube a₀ n)}
    (h𝒢 : IsGridOfLevel (ellOf J) (cube a₀ n) 𝒢) (hm : 6 * J + 1 ≤ (((m + 1) / 2 : ℕ) : ℝ)) (hL : 6 * J ≤ L)
    {Q : Finset (Fin 3 → ℤ)} (hQ : Q ∈ 𝒢.parts) :
    ∃ x : cube a₀ n, Q ⊆ inwardSubcube a₀ n x.1 m ∧ ∀ y ∈ Q, (supDist y x.1 : ℝ) ≤ L := by
  obtain ⟨y, hy⟩ := Finset.nonempty_of_ne_empty (𝒢.ne_bot hQ)
  have hD : (M3.gridDiameter 𝒢 : ℝ) ≤ 6 * J := QD.Lib.M9TransportShared.gridDiameter_le_six_mul hJ h𝒢
  have hd : ∀ w ∈ Q, (supDist w y : ℝ) ≤ 6 * J := fun w hw =>
    (Nat.cast_le.2 (supDist_le_gridDiameter hQ hw hy)).trans hD
  refine ⟨⟨y, 𝒢.le hQ hy⟩, fun w hw => mem_inwardSubcube_of_near (𝒢.le hQ hw) ?_, fun w hw => (hd w hw).trans hL⟩
  have : ((supDist w y + 1 : ℕ) : ℝ) ≤ (((m + 1) / 2 : ℕ) : ℝ) := by push_cast; linarith [hd w hw]
  exact_mod_cast this

/-- **The length `h` at `z₀`.** -/
lemma height_facts {J : ℝ} (hJ : 2 ≤ J) :
    1 ≤ heightLength (tauOf J) (J ^ (-10 : ℝ)) ∧ J / 2 ≤ heightLength (tauOf J) (J ^ (-10 : ℝ)) ∧
      heightLength (tauOf J) (J ^ (-10 : ℝ)) ≤ 2 * J := by
  have hJ0 : 0 < J := by linarith
  have hτ : tauOf J = (J ^ 2)⁻¹ := by
    simp only [tauOf]; rw [Real.rpow_neg hJ0.le]; norm_cast
  have h10 : J ^ (-10 : ℝ) ≤ (J ^ 2)⁻¹ := by
    rw [Real.rpow_neg hJ0.le, show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
  have h0 : 0 < J ^ (-10 : ℝ) := Real.rpow_pos_of_pos hJ0 _
  have hJ2 : (4 : ℝ) ≤ J ^ 2 := by nlinarith
  set t := tauOf J + J ^ (-10 : ℝ) with ht
  have ht0 : 0 < t := by rw [ht, hτ]; positivity
  have htl : (J ^ 2)⁻¹ ≤ t := by rw [ht, hτ]; linarith
  have htu : t ≤ 2 * (J ^ 2)⁻¹ := by rw [ht, hτ]; linarith
  have hJi : (J ^ 2)⁻¹ ≤ 1 / 4 := by rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
  rw [QD.Lib.BlockRun.heightLength_eq _ _ ht0]
  have hs0 : 0 < √t := Real.sqrt_pos.2 ht0
  refine ⟨?_, ?_, ?_⟩
  · rw [le_inv_comm₀ one_pos hs0, inv_one, Real.sqrt_le_one]; linarith
  · rw [le_inv_comm₀ (by positivity) hs0, Real.sqrt_le_left (by positivity)]
    have : (J / 2)⁻¹ ^ 2 = 4 * (J ^ 2)⁻¹ := by field_simp; ring
    rw [this]; linarith
  · rw [inv_le_comm₀ hs0 (by positivity), Real.le_sqrt (by positivity) ht0.le]
    have : (2 * J)⁻¹ ^ 2 = (J ^ 2)⁻¹ / 4 := by field_simp; ring
    rw [this]; linarith

/-- **The walk kernels at `z₀`** in the form of `full_asm`. -/
lemma walk_at (hW : QD.M9WalkClaim.Stmt) {cstar A : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) (hA0 : 0 ≤ A)
    (hA : A < 2) : ∃ Ck c' : ℝ, 0 ≤ Ck ∧ 0 < c' ∧ ∀ (J E : ℝ) (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), 2 ≤ J → J ≤ n →
      IsCubeOfSide Λ n → |E| ≤ A → ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
      ∀ σ : Bool, ∀ y w : Λ,
      ‖(if σ then walkKernel (walkMatrix c Λ) (timeOf J) (scStieltjes ⟨E, J ^ (-10 : ℝ)⟩) (scStieltjes ⟨E, J ^ (-10 : ℝ)⟩)
        else walkKernel (walkMatrix c Λ) (timeOf J) (scStieltjes ⟨E, J ^ (-10 : ℝ)⟩)
          (conj (scStieltjes ⟨E, J ^ (-10 : ℝ)⟩))) y w‖ ≤
        Ck * (1 + (supDist y.1 w.1 : ℝ))⁻¹ * Real.exp (-c' * supDist y.1 w.1 / J) := by
  obtain ⟨C, c', hc', hW⟩ := hW cstar hc0 hc1 A 2 hA0 hA (by norm_num)
  refine ⟨max C 0, c', le_max_right _ _, hc', fun J E n Λ hJ hJn hΛ hE c hc hdeg σ y w => ?_⟩
  have hJ0 : 0 < J := by linarith
  obtain ⟨hh1, hh2, hh3⟩ := height_facts hJ
  have hη : 0 < J ^ (-10 : ℝ) := Real.rpow_pos_of_pos hJ0 _
  have hs0 : 0 ≤ timeOf J := by
    have : J ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    simp only [timeOf]; linarith
  have hs1 : timeOf J ≤ 1 := by simp only [timeOf]; linarith [Real.rpow_nonneg hJ0.le (-2 : ℝ)]
  have h1s : 1 - timeOf J = tauOf J := by simp [timeOf, tauOf]
  have key := (hW J n (by linarith) hJn Λ hΛ c hc hdeg).1 (timeOf J) ⟨E, J ^ (-10 : ℝ)⟩ ⟨E, J ^ (-10 : ℝ)⟩ σ hs0 hs1
    hE hE hη.le rfl (by rw [h1s]; linarith) (by rw [h1s]; linarith) y w
  simp only [hη.ne', ite_false] at key
  have key' : ‖(if σ then walkKernel (walkMatrix c Λ) (timeOf J) (scStieltjes ⟨E, J ^ (-10 : ℝ)⟩)
      (scStieltjes ⟨E, J ^ (-10 : ℝ)⟩) else walkKernel (walkMatrix c Λ) (timeOf J) (scStieltjes ⟨E, J ^ (-10 : ℝ)⟩)
        (conj (scStieltjes ⟨E, J ^ (-10 : ℝ)⟩))) y w‖ ≤
      C * (1 + (supDist y.1 w.1 : ℝ))⁻¹ * Real.exp (-c' * supDist y.1 w.1 / J) := by
    cases σ <;> simpa using key
  refine key'.trans ?_
  gcongr
  exact le_max_left _ _

end QD.Lib.M9FullCore
