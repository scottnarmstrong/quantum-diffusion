module

public import QD.Proofs.M8Tail.Step1Det
public import QD.Proofs.M8Tail.Step1Error

/-!
# Step 1 on one sample: the stretches glued (proof of Lemma 13.9)

"Along the continuous stretches, `d((X_s - X̄_s)u_s) = X_sS(X_s - X̄_s)u_s ds + (dN_s + Y_s ds)u_s` … Apply Gronwall's inequality
… including the jumps in the inhomogeneous term."

`row_glue` is deterministic (one sample). Its inputs are what `stretch_ito` gives on each stretch `[cᵢ, cᵢ₊₁]` of a reached
sample, in the orientation `tr`: the progressive `G₁ⁱ, G₂ⁱ` with `op 𝒳(G₁ⁱ, G₂ⁱ)` continuous, the pair drift integrable, and the
dual pairing `op X_t u_t = op X_c u_c + Nⁱ_t + ∫(op D u - op X g)`. Add the martingale bound `|Nⁱ_t| ≤ a` (off the event of
`row_union`), the residual bound `|op Z u| ≤ b` (`live_resid_rate`), the jumps `≤ jw` (`jump_op`) and the Ward rate
(`ward_weight_row`). Then `|(Y_k - X̄_{s'})f| ≤ k((a + b(s' - s₁))/d + j)((1 - s₁)/(1 - s'))²w`, by `stretch_delta_nn`,
`stretch_error` and `row_det`.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix NNReal

namespace QD.M8Tail

variable {Λ : Finset (Fin 3 → ℤ)}

/-- `stretch_error` without the integrability of `F` (the integral is `0` otherwise). -/
lemma stretch_error_any {σ : Type*} [Fintype σ] {N : σ → ℂ} {F : ℝ → σ → ℂ} {c t a b d : ℝ} (hct : c ≤ t) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hN : ∀ y, ‖N y‖ ≤ a) (hFb : ∀ r ∈ Set.Ioc c t, ∀ y, ‖F r y‖ ≤ b) {w : σ → ℝ} (hd : 0 < d)
    (hw : ∀ y, d ≤ w y) (y : σ) :
    ‖(N + ∫ r in c..t, F r) y‖ ≤ (a + b * (t - c)) / d * w y := by
  by_cases hF : IntervalIntegrable F volume c t
  · exact stretch_error hct ha hb hF hN hFb hd hw y
  · rw [intervalIntegral.integral_undef hF, add_zero]
    exact (hN y).trans ((le_add_of_nonneg_right (mul_nonneg hb (sub_nonneg.2 hct))).trans
      (le_weight (add_nonneg ha (mul_nonneg hb (sub_nonneg.2 hct))) hd (hw y)))

/-- The cut times of a chain stay between the ends. -/
lemma chain_bounds {α : Type*} [Preorder α] {c : ℕ → α} {k : ℕ} (hc : ∀ i < k, c i ≤ c (i + 1)) :
    ∀ i ≤ k, c 0 ≤ c i ∧ c i ≤ c k := by
  have lo : ∀ i ≤ k, c 0 ≤ c i := by
    intro i hi
    induction i with
    | zero => exact le_rfl
    | succ i ih => exact (ih (by omega)).trans (hc i (by omega))
  have hi : ∀ m i, i + m = k → c i ≤ c k := by
    intro m
    induction m with
    | zero => intro i h; rw [← h]; exact le_rfl
    | succ m ih => intro i h; exact (hc i (by omega)).trans (ih (i + 1) (by omega))
  exact fun i h => ⟨lo i h, hi (k - i) i (by omega)⟩

/-- **Step 1 on one sample.** -/
theorem row_glue {M : ℕ} (cd : Cond) (tr : Bool) (X₁ : Matrix Λ Λ ℂ) {s₁ s' : ℝ} (f : Λ → ℂ) {w : Λ → ℝ}
    (hw : ∀ y, 0 < w y) {d : ℝ} (hd : 0 < d) (hwd : ∀ y, d ≤ w y)
    {c : ℕ → ℝ≥0} {k : ℕ} (hc0 : (c 0 : ℝ) = s₁) (hck : (c k : ℝ) = s') (hc : ∀ i < k, c i ≤ c (i + 1)) (hs' : s' < 1)
    {G₁ G₂ : ℕ → ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {N : ℕ → ℝ≥0 → Λ → ℂ} {Y : ℕ → Matrix Λ Λ ℂ}
    {a b j : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hj : 0 ≤ j)
    (hY0 : Y 0 *ᵥ dualVec (walkMatrix cd Λ) X₁ s₁ s' f s₁ = continuation (walkMatrix cd Λ) (s' - s₁) X₁ *ᵥ f)
    (hY : ∀ i < k, opM tr (twoRes (G₁ i (c i)) (G₂ i (c i))) = Y i)
    (hX : ∀ i < k, ContinuousOn (fun r => Matrix.of.symm (opM tr (twoRes (G₁ i r) (G₂ i r))))
      (Set.Icc (c i) (c (i + 1))))
    (hD : ∀ i < k, IntervalIntegrable (fun r : ℝ => Matrix.of.symm (M3.pairDriftOn (walkMatrix cd Λ) r.toNNReal
      (G₁ i r.toNNReal) (G₂ i r.toNNReal) Finset.univ)) volume (c i) (c (i + 1)))
    (hunit : ∀ r ∈ Set.Icc s₁ s', IsUnit (1 - ((r - s₁ : ℝ) : ℂ) • (X₁ * cplx (walkMatrix cd Λ))))
    (heq : ∀ i < k, ∀ t, c i ≤ t → t ≤ c (i + 1) →
      opM tr (twoRes (G₁ i t) (G₂ i t)) *ᵥ (f + (s' - t) • dirOf (walkMatrix cd Λ) X₁ s₁ s' f) =
        opM tr (twoRes (G₁ i (c i)) (G₂ i (c i))) *ᵥ (f + (s' - c i) • dirOf (walkMatrix cd Λ) X₁ s₁ s' f) + N i t +
          timeIntegral (fun s => opM tr (M3.pairDriftOn (walkMatrix cd Λ) s (G₁ i s) (G₂ i s) Finset.univ) *ᵥ
            (f + (s' - s) • dirOf (walkMatrix cd Λ) X₁ s₁ s' f) -
            opM tr (twoRes (G₁ i s) (G₂ i s)) *ᵥ dirOf (walkMatrix cd Λ) X₁ s₁ s' f) (c i) t)
    (hN : ∀ i < k, ∀ t, c i ≤ t → t ≤ c (i + 1) → ∀ y, ‖N i t y‖ ≤ a)
    (hZ : ∀ i < k, ∀ r : ℝ, (c i : ℝ) < r → r ≤ c (i + 1) → ∀ y,
      ‖(opM tr (M3.residualDrift (walkMatrix cd Λ) r.toNNReal (G₁ i r.toNNReal) (G₂ i r.toNNReal) Finset.univ) *ᵥ
        dualVec (walkMatrix cd Λ) X₁ s₁ s' f r) y‖ ≤ b)
    (hJ : ∀ i < k, ∀ y, ‖((Y (i + 1) - opM tr (twoRes (G₁ i (c (i + 1))) (G₂ i (c (i + 1))))) *ᵥ
      dualVec (walkMatrix cd Λ) X₁ s₁ s' f (c (i + 1))) y‖ ≤ j * w y)
    (hA : ∀ i < k, ∀ r : ℝ≥0, c i ≤ r → r ≤ c (i + 1) → ∀ y,
      ∑ x, ‖(opM tr (twoRes (G₁ i r) (G₂ i r)) * cplx (walkMatrix cd Λ)) y x‖ * w x ≤ 2 / (1 - r) * w y)
    (y : Λ) :
    ‖((Y k - continuation (walkMatrix cd Λ) (s' - s₁) X₁) *ᵥ f) y‖ ≤
      k * ((a + b * (s' - s₁)) / d + j) * ((1 - s₁) / (1 - s')) ^ 2 * w y := by
  set S := walkMatrix cd Λ
  have hcb := chain_bounds hc
  have hcr : ∀ i ≤ k, s₁ ≤ c i ∧ (c i : ℝ) ≤ s' := fun i hi => by
    rw [← hc0, ← hck]
    exact ⟨NNReal.coe_le_coe.2 (hcb i hi).1, NNReal.coe_le_coe.2 (hcb i hi).2⟩
  set X : ℕ → ℝ → Matrix Λ Λ ℂ := fun i r => opM tr (twoRes (G₁ i r.toNNReal) (G₂ i r.toNNReal)) with hXd
  have hs1 : 0 ≤ s₁ := hc0 ▸ (c 0).2
  have h' : IsUnit (1 - ((s' - s₁ : ℝ) : ℂ) • (X₁ * cplx S)) :=
    hunit s' ⟨(hc0 ▸ hck ▸ NNReal.coe_le_coe.2 ((hcb k le_rfl).1)), le_rfl⟩
  refine row_det S X₁ f hw (c := fun i => (c i : ℝ)) hc0 hck (fun i hi => NNReal.coe_le_coe.2 (hc i hi)) hs'
    (X := X) (e := (a + b * (s' - s₁)) / d) (j := j)
    (div_nonneg (add_nonneg ha (mul_nonneg hb (by linarith [(hcr k le_rfl).1]))) hd.le) hj hY0
    (fun i hi => by simp only [hXd, Real.toNNReal_coe]; exact hY i hi) ?_ ?_ ?_ ?_ y
  · intro i hi
    exact (hX i hi).comp continuous_real_toNNReal.continuousOn fun r hr => toNNReal_mem_Icc le_rfl hr
  · intro i hi t ht y
    obtain ⟨hct, htc⟩ := ht
    have ht0 : 0 ≤ t := (c i).2.trans hct
    have hct' : c i ≤ t.toNNReal := Real.le_toNNReal_iff_coe_le ht0 |>.2 hct
    have htc' : t.toNNReal ≤ c (i + 1) := Real.toNNReal_le_iff_le_coe.2 htc
    have hT : ((t.toNNReal : ℝ)) = t := Real.coe_toNNReal t ht0
    have key := stretch_delta_nn cd tr X₁ f hct' htc' (hX i hi)
      ((hD i hi).mono_set (by
        rw [Set.uIcc_of_le (NNReal.coe_le_coe.2 (hc i hi)), hT, Set.uIcc_of_le hct]
        exact Set.Icc_subset_Icc le_rfl htc))
      (fun r hr => hunit r ⟨(hcr i hi.le).1.trans hr.1, (hT ▸ hr.2).trans (htc.trans (hcr (i + 1) hi).2)⟩) h'
      (heq i hi t.toNNReal hct' htc')
    simp only [hT] at key
    simp only [hXd]
    rw [show (fun r => opM tr (twoRes (G₁ i r.toNNReal) (G₂ i r.toNNReal))) =
      (fun r : ℝ => opM tr (twoRes (G₁ i r.toNNReal) (G₂ i r.toNNReal))) from rfl, key]
    refine (stretch_error_any hct ha hb (hN i hi _ hct' htc') (fun r hr y' => hZ i hi r hr.1 (hr.2.trans htc) y')
      hd hwd y).trans ?_
    have h1 := (hcr i hi.le).1
    have h2 := (hcr (i + 1) hi).2
    gcongr
    all_goals first | exact (hw y).le | linarith
  · intro i hi y
    have e : (c (i + 1) : ℝ).toNNReal = c (i + 1) := Real.toNNReal_coe
    simp only [hXd, e]
    exact hJ i hi y
  · intro i hi s hs y
    have hs0 : 0 ≤ s := (c i).2.trans hs.1
    have h1 : c i ≤ s.toNNReal := Real.le_toNNReal_iff_coe_le hs0 |>.2 hs.1
    have h2 : s.toNNReal ≤ c (i + 1) := Real.toNNReal_le_iff_le_coe.2 hs.2
    have h := hA i hi s.toNNReal h1 h2 y
    rwa [Real.coe_toNNReal s hs0] at h

end QD.M8Tail
