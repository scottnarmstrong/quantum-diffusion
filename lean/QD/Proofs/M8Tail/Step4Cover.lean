module

public import QD.Proofs.M8Tail.Step4Bad
public import QD.Proofs.M8Tail.WardWeight

/-!
# Step 4 of Lemma 13.9 along one path: the tail at every reached time

`point_cover`: along one path, if Steps 2–3 hold (`DetOne`, `DetZero`) and no mesh test is bad (`RowBadRight` at the right side
of a mesh point with `s₁ < t_k`, `OscBadAt` after a mesh point), then (13.22) holds at every reached side of every
`t ∈ [s₀, s_fin]` in the range, for every upper solution there, in both orientations. The preceding mesh point `t_k` is
* `t` itself for the right side of a correction time (no oscillation);
* `s₀` for the left side of `s₀` (the initial data, `DetZero`, no row error);
* otherwise the mesh point of `mesh_prev` (`t_k < t ≤ t_k + δ`, no correction in `(t_k, t)`, right side of `t_k`).
At `t_k` (`mesh_row_det`) the row error vanishes when `s₁ = t_k` (`𝒴₀(X) = X`) and is the complement of `RowBadRight` otherwise.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace QD.M8Tail

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {S : Matrix Λ Λ ℝ} {𝒬 : Matrix Λ Λ ℂ} {Cpr qin μ₀ μ E ℓ ℓin : ℝ}
  {Λobs : Finset (Fin 3 → ℤ)} {qpol qStar : ℕ} {Hhat Ytilde : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₀ : ℕ → Λ → ℂ}

lemma orient_zero (tr : Bool) : orient tr (0 : Matrix Λ Λ ℂ) = 0 := by
  cases tr <;> simp [orient]

lemma norm_orient_sub_self (tr : Bool) (X : Matrix Λ Λ ℂ) (f : Λ → ℂ) (y : Λ) {c : ℝ} (hc : 0 ≤ c) :
    ‖(orient tr (X - X) *ᵥ f) y‖ ≤ c := by
  rw [sub_self, orient_zero, Matrix.zero_mulVec]
  simpa using hc

/-- The Steps 2–3 bound and the row error at the right side of a mesh point `t_k`. -/
lemma mesh_row_det (hL : 1 ≤ ℓin)
    (hdet : DetOne S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar Hhat Ytilde g₀) {tk : ℝ} {j : ℕ} (tr : Bool) (y : Λ)
    (htk0 : M8.startTime ℓin ≤ tk) (htk1 : tk ≤ M8.finTime ℓ) (htk2 : tk < 1) (hη : 0 ≤ M8.eta ℓ j)
    (hj : j ≤ M8.jFin ℓ ℓin)
    (hrange : heightLength (1 - tk) 0 ≤ heightLength (1 - tk) (M8.eta ℓ j) * ℓin ^ ((10 : ℝ) ^ (-8 : ℤ)))
    (hRR : M8.IsReachedRight S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar Hhat Ytilde g₀ tk) {gk : Λ → ℂ}
    (hgk : IsUpperSolution (M8.comparisonPath ℓ ℓin Hhat Ytilde tk) S tk (M8.param E ℓ j) gk)
    (hok : stepStart ℓin (M8.eta ℓ j) tk < tk → ¬ RowBadRight S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar Hhat Ytilde g₀
      (stepStart ℓin (M8.eta ℓ j) tk) tk tr j (farInd y.1 (rad ℓin tk))) :
    ∃ Xb : Matrix Λ Λ ℂ, (heightLength (1 - tk) (M8.eta ℓ j) ^ 2)⁻¹ *
        wMass (orient tr Xb) (fun _ => 1) y (farSet y.1 (rad ℓin tk)) ≤ ℓin ^ (-(3 * (10 : ℝ) ^ (-8 : ℤ))) ∧
      ‖(orient tr (xAt (M8.comparisonPath ℓ ℓin Hhat Ytilde tk) S tk (M8.param E ℓ j) gk - Xb) *ᵥ
        farInd y.1 (rad ℓin tk)) y‖ ≤ ℓin ^ (-0.015 : ℝ) * heightLength (1 - tk) (M8.eta ℓ j) ^ 2 := by
  have hs₁0 := stepStart_ge ℓin (M8.eta ℓ j) tk
  have hs₁1 := stepStart_le (η := M8.eta ℓ j) hL htk0 (by linarith)
  have hpos : 0 ≤ ℓin ^ (-0.015 : ℝ) * heightLength (1 - tk) (M8.eta ℓ j) ^ 2 :=
    mul_nonneg (Real.rpow_nonneg (by linarith) _) (sq_nonneg _)
  rcases hs₁1.lt_or_eq with hlt | heq
  · have hUR := unstoppedRight_of_lt hs₁0 hlt hRR.1
    obtain ⟨g₁, hg₁, -⟩ := hUR j hj
    refine ⟨_, hdet tk j tr y htk0 htk1 hj hrange (reachedRight_of_lt hs₁0 hlt hRR.1) (fun _ => hUR) g₁ hg₁, ?_⟩
    by_contra hc
    push Not at hc
    exact hok hlt ⟨hRR, g₁, gk, hg₁, hgk, y, hc⟩
  · have h := hdet tk j tr y htk0 htk1 hj hrange
    rw [heq] at h
    have h2 := h hRR (fun h => absurd h (lt_irrefl _)) gk hgk
    rw [sub_self, continuation_zero] at h2
    exact ⟨_, h2, norm_orient_sub_self tr _ _ y hpos⟩

/-- **(13.22) at one reached point** along one path, from Steps 2–3 and the good mesh tests. -/
theorem point_cover (hL : 1 ≤ ℓin) (hLℓ : ℓin ≤ ℓ) (h3 : 3 ≤ ℓin ^ ((10 : ℝ) ^ (-8 : ℤ)))
    (hsF : M8.finTime ℓ < 1) {δ : ℝ} (hδ : 0 < δ)
    (hdet1 : DetOne S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar Hhat Ytilde g₀)
    (hdet0 : DetZero S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar Hhat Ytilde g₀)
    (hrowOK : ∀ tk ∈ meshSet ℓ ℓin δ, ∀ j ≤ M8.jFin ℓ ℓin, ∀ (tr : Bool) (y : Λ), stepStart ℓin (M8.eta ℓ j) tk < tk →
      heightLength (1 - tk) 0 ≤ heightLength (1 - tk) (M8.eta ℓ j) * ℓin ^ ((10 : ℝ) ^ (-8 : ℤ)) →
      ¬ RowBadRight S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar Hhat Ytilde g₀ (stepStart ℓin (M8.eta ℓ j) tk) tk tr j
        (farInd y.1 (rad ℓin tk)))
    (hoscOK : ∀ tk ∈ meshSet ℓ ℓin δ, ∀ j ≤ M8.jFin ℓ ℓin, ∀ (tr : Bool) (y : Λ),
      ¬ OscBadAt S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar Hhat Ytilde g₀ tk δ tr j (farInd y.1 (rad ℓin tk)))
    {t : ℝ} (ht0 : M8.startTime ℓin ≤ t) (ht1 : t ≤ M8.finTime ℓ) (side : Bool)
    (hreach : if side = true then M8.IsReachedRight S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar Hhat Ytilde g₀ t
      else M8.IsReachedLeft S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar Hhat Ytilde g₀ t)
    {j : ℕ} (hj : j ≤ M8.jFin ℓ ℓin)
    (hrange : heightLength (1 - t) 0 ≤ heightLength (1 - t) (M8.eta ℓ j) * ℓin ^ ((10 : ℝ) ^ (-8 : ℤ)))
    {g : Λ → ℂ} (hg : IsUpperSolution (if side = true then M8.comparisonPath ℓ ℓin Hhat Ytilde t
      else M8.comparisonPathLeft ℓ ℓin Hhat Ytilde t) S t (M8.param E ℓ j) g) (tr : Bool) (y : Λ) :
    (heightLength (1 - t) (M8.eta ℓ j) ^ 2)⁻¹ * ∑ x ∈ Finset.univ.filter
        (fun x : Λ => heightLength (1 - t) 0 * ℓin ^ ((10 : ℝ) ^ (-8 : ℤ)) < (supDist x.1 y.1 : ℝ)),
        (if tr = true then
          (xAt (if side = true then M8.comparisonPath ℓ ℓin Hhat Ytilde t
            else M8.comparisonPathLeft ℓ ℓin Hhat Ytilde t) S t (M8.param E ℓ j) g x y).re
        else (xAt (if side = true then M8.comparisonPath ℓ ℓin Hhat Ytilde t
            else M8.comparisonPathLeft ℓ ℓin Hhat Ytilde t) S t (M8.param E ℓ j) g y x).re) ≤
      ℓin ^ (-(2 * (10 : ℝ) ^ (-8 : ℤ))) := by
  have hη : 0 ≤ M8.eta ℓ j := mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _)
  have hLp : 0 ≤ ℓin ^ ((10 : ℝ) ^ (-8 : ℤ)) := Real.rpow_nonneg (by linarith) _
  have ht2 : t < 1 := ht1.trans_lt hsF
  have hpos : ∀ tk : ℝ, 0 ≤ ℓin ^ (-0.015 : ℝ) * heightLength (1 - tk) (M8.eta ℓ j) ^ 2 := fun _ =>
    mul_nonneg (Real.rpow_nonneg (by linarith) _) (sq_nonneg _)
  have hRL : M8.IsReachedLeft S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar Hhat Ytilde g₀ t := by
    cases side
    · simpa using hreach
    · simp only [↓reduceIte] at hreach
      exact hreach.1
  refine le_trans ?_ (thr_sum_le hL h3)
  by_cases hA : side = true ∧ M8.IsCorrectionTime ℓ ℓin t
  · obtain ⟨rfl, hc⟩ := hA
    simp only [↓reduceIte] at hreach hg ⊢
    have hmem : t ∈ meshSet ℓ ℓin δ :=
      Finset.mem_filter.2 ⟨Finset.mem_union_right _ (mem_corrSuper hL hc), ht0, ht1⟩
    obtain ⟨Xb, hd, hr⟩ := mesh_row_det hL hdet1 tr y ht0 ht1 ht2 hη hj hrange hreach hg
      (fun h => hrowOK t hmem j hj tr y h hrange)
    exact point_bound_orient (isNonneg_twoRes _) tr y le_rfl ht2 hη hLp hd hr
      (norm_orient_sub_self tr _ _ y (hpos t))
  by_cases hC : t = M8.startTime ℓin
  · subst hC
    have hside : side = false := by
      cases side
      · rfl
      · exact absurd ⟨rfl, Or.inl rfl⟩ hA
    subst hside
    simp only [Bool.false_eq_true, ↓reduceIte] at hreach hg ⊢
    exact point_bound_orient (Y := xAt _ S _ _ g) (isNonneg_twoRes _) tr y le_rfl ht2 hη hLp
      (hdet0 j tr y hj hrange hreach g hg) (norm_orient_sub_self tr _ _ y (hpos _))
      (norm_orient_sub_self tr _ _ y (hpos _))
  obtain ⟨tk, hmem, hlt, hle, hnc⟩ := mesh_prev hL hLℓ hδ (lt_of_le_of_ne ht0 (Ne.symm hC)) ht1
  obtain ⟨htk0, htk1⟩ := mem_meshSet_bounds hmem
  have hRRk := reachedRight_of_lt htk0 hlt hRL
  obtain ⟨gk, hgk, -⟩ := unstoppedRight_of_lt htk0 hlt hRL j hj
  have hrk := range_of_le (by linarith) (by linarith : 1 - t ≤ 1 - tk) hη hLp hrange
  obtain ⟨Xb, hd, hr⟩ := mesh_row_det hL hdet1 tr y htk0 htk1 (by linarith) hη hj hrk hRRk hgk
    (fun h => hrowOK tk hmem j hj tr y h hrk)
  have hpath : (if side = true then M8.comparisonPath ℓ ℓin Hhat Ytilde t
      else M8.comparisonPathLeft ℓ ℓin Hhat Ytilde t) = M8.comparisonPathLeft ℓ ℓin Hhat Ytilde t := by
    cases side
    · rfl
    · simp only [↓reduceIte]
      exact QD.Lib.M8Path.comparisonPath_of_not hL fun hc => hA ⟨rfl, hc⟩
  rw [hpath] at hg ⊢
  refine point_bound_orient (isNonneg_twoRes _) tr y hlt.le ht2 hη hLp hd hr ?_
  by_contra hc
  push Not at hc
  exact hoscOK tk hmem j hj tr y ⟨t, hlt, hle, ht1, hnc, hRL, gk, g, hgk, hg, y, hc⟩

end QD.M8Tail
