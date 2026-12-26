module

public import QD.Proofs.M8Tail.RowGood
public import QD.Proofs.M8Tail.RowSample
public import QD.Proofs.M8Tail.RowDual
public import QD.Proofs.M8Tail.Stretch

/-!
# Step 1 at one good sample (proof of Lemma 13.9), plan item (P3')

"At every reached `s'` under consideration this gives … `‖(X_{s'} - X̄_{s'})f‖_∞ ≤ ℓ_in^{-0.015}h(s')²`."

`row_good`: take the outputs of `all_stretches` (first call `(τf, G₁f, G₂f)`, stretches `(τᵢ, G₁ⁱ, G₂ⁱ, Nⁱ)`) at a sample `ω`
where the almost-sure clauses hold (`StretchAt`), whose stretch states are live on every `[cᵢ, cᵢ₊₁]` (`hlive`, from
`reached_stretch_live`), and which lies off the martingale event of `row_event` (`hoff`). Then every stretch runs to its end
(`good_stretch`), `op 𝒳` at `c₀ = s₁` is `X₁ = op 𝒳(G₁, G₁*)` for the statement's upper solution at `s₁`, the direction is
`dirOf S X₁ s₁ s' f`, `dual_facts` gives `hunit` and `‖u_r‖ ≤ K_u = 1 + R⁴Q`, the rates (`hrateZ`, `hrateA`, from `live_rates`)
give the residual and Ward hypotheses of `row_sample`, and the jumps come from `hjump` (`xjump_row`) at the inner cuts and, for
the right side, at `s'` (zero otherwise: the left value at `cᵢ₊₁` is the end of stretch `i`). `row_sample_num` closes.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal

namespace QD.M8Tail

variable {Λ : Finset (Fin 3 → ℤ)} [Nonempty Λ] {M : ℕ}

/-- **Step 1 at one good sample.** -/
theorem row_good (hM : 0 < M) {cd : Cond} (hcf : ∀ x j, 0 ≤ cd x j) (hdeg : ∀ x, cd.degree x ≤ 1 / 2)
    {ℓ ℓin : ℝ} (hL : 1 ≤ ℓin) {z : ℂ} (hz : 0 < z.im)
    {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} {ω : Ω} {Hh Yt : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hHh : ∀ t : ℝ≥0, Hh t = hermitianBM (walkMatrix cd Λ) W t ω)
    {k : ℕ} (hk : 0 < k) {c : ℕ → ℝ≥0} {s₁ s' : ℝ} (hc0 : (c 0 : ℝ) = s₁) (hck : (c k : ℝ) = s')
    (hc : ∀ i < k, c i < c (i + 1)) (hs₁ : 0 ≤ s₁) (hs' : s' < 1)
    (hgap : ∀ i < k, ∀ x, M8.IsCorrectionTime ℓ ℓin x → ¬ ((c i : ℝ) < x ∧ x < c (i + 1)))
    (hcorr : ∀ i, 0 < i → i < k → M8.IsCorrectionTime ℓ ℓin (c i))
    {Hc : ℕ → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {Hr : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hHc : ∀ i < k, Hc i ω = M8.comparisonPath ℓ ℓin Hh Yt (c i)) (hHerm : ∀ i < k, (Hc i ω).IsHermitian)
    {F : ℕ → Set (LiveState Λ M)}
    (hFup : ∀ i < k, ∀ p ∈ F i, ∃ g, IsUpperSolution p.2.1 (walkMatrix cd Λ) p.1 z g)
    (hlive : ∀ i < k, ∀ r, c i ≤ r → r ≤ c (i + 1) → stretchState (walkMatrix cd Λ) W (c i) (Hc i) Hr r ω ∈ F i)
    {f : Λ → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) {tr : Bool} {gd : Ω → Λ → ℂ}
    {τf : Ω → ℝ≥0} {G₁f G₂f : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {Ndf : ℝ≥0 → Ω → Λ → ℂ}
    (hSf : StretchConcl P ℱ W (walkMatrix cd Λ) z (c 0) (c 1) (Hc 0) Hr (F 0) f 0 s' tr τf G₁f G₂f Ndf)
    (hωf : StretchAt W (walkMatrix cd Λ) z (c 0) (Hc 0) Hr (F 0) f 0 s' tr τf G₁f G₂f Ndf ω)
    (hgd : stretchState (walkMatrix cd Λ) W (c 0) (Hc 0) Hr (c 0) ω ∈ F 0 →
      gd ω = dirOf (walkMatrix cd Λ) (opM tr (twoRes (G₁f (c 0) ω) (G₂f (c 0) ω))) (c 0) s' f)
    {τ : ℕ → Ω → ℝ≥0} {G₁ G₂ : ℕ → ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {Nd : ℕ → ℝ≥0 → Ω → Λ → ℂ}
    (hS : ∀ i < k, StretchConcl P ℱ W (walkMatrix cd Λ) z (c i) (c (i + 1)) (Hc i) Hr (F i) f gd s' tr (τ i) (G₁ i)
      (G₂ i) (Nd i))
    (hω : ∀ i < k, StretchAt W (walkMatrix cd Λ) z (c i) (Hc i) Hr (F i) f gd s' tr (τ i) (G₁ i) (G₂ i) (Nd i) ω)
    {h C Q : ℝ} (hQd : (1 - s₁) / (1 - s') = Q)
    (hoff : ¬ ∃ i < k, ∃ t : ℝ≥0, c i ≤ t ∧ t ≤ c (i + 1) ∧ (t : WithTop ℝ≥0) ≤ (τ i ω : WithTop ℝ≥0) ∧
        ∃ x, 2 * (ℓin ^ (-0.019 : ℝ) * h ^ 2) ≤ ‖Nd i t ω x - Nd i (c i) ω x‖)
    (hg₁b : ∀ g₁, IsUpperSolution (M8.comparisonPath ℓ ℓin Hh Yt s₁) (walkMatrix cd Λ) s₁ z g₁ →
      ∀ x, (M8.radius ℓin ^ 2)⁻¹ ≤ (g₁ x).im ∧ (g₁ x).im ≤ M8.radius ℓin ^ 2)
    (hrateZ : ∀ i < k, ∀ p ∈ F i, p.2.1.IsHermitian → p.2.2 = Hr ω → ∀ G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
      (∀ g, IsUpperSolution p.2.1 (walkMatrix cd Λ) p.1 z g →
        G₁ = shiftedResolvent p.2.1 (walkMatrix cd Λ) p.1 z g ∧
        G₂ = (shiftedResolvent p.2.1 (walkMatrix cd Λ) p.1 z g)ᴴ) →
      ∀ v : Λ → ℂ, (∀ x, ‖v x‖ ≤ 1 + M8.radius ℓin ^ 4 * Q) → ∀ x,
        ‖(opM tr (M3.residualDrift (walkMatrix cd Λ) p.1 G₁ G₂ Finset.univ) *ᵥ v) x‖ ≤
          C * M8.radius ℓin ^ 1000 * ℓin ^ (-(4 / 100 : ℝ)) * h ^ 4 * (1 + M8.radius ℓin ^ 4 * Q))
    {w : Λ → ℝ} (hw : ∀ y, (M8.radius ℓin ^ 2)⁻¹ / 2 ≤ w y ∧ w y ≤ M8.radius ℓin ^ 2 + 1)
    (hrateA : ∀ i < k, ∀ p ∈ F i, p.2.1.IsHermitian → p.2.2 = Hr ω → ∀ G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
      (∀ g, IsUpperSolution p.2.1 (walkMatrix cd Λ) p.1 z g →
        G₁ = shiftedResolvent p.2.1 (walkMatrix cd Λ) p.1 z g ∧
        G₂ = (shiftedResolvent p.2.1 (walkMatrix cd Λ) p.1 z g)ᴴ) →
      ∀ y, ∑ x, ‖(opM tr (twoRes G₁ G₂) * cplx (walkMatrix cd Λ)) y x‖ * w x ≤ 2 / (1 - p.1) * w y)
    {side : Bool} {Hs : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hHs : side = true → Hs = M8.comparisonPath ℓ ℓin Hh Yt s')
    (hHs' : side = false → Hs = M8.comparisonPathLeft ℓ ℓin Hh Yt s')
    (hjump : ∀ t, M8.IsCorrectionTime ℓ ℓin t → s₁ < t → t ≤ s' → (t < s' ∨ side = true) → ∀ gl gr : Λ → ℂ,
      IsUpperSolution (M8.comparisonPathLeft ℓ ℓin Hh Yt t) (walkMatrix cd Λ) t z gl →
      IsUpperSolution (M8.comparisonPath ℓ ℓin Hh Yt t) (walkMatrix cd Λ) t z gr →
      normInfInf (twoRes (shiftedResolvent (M8.comparisonPath ℓ ℓin Hh Yt t) (walkMatrix cd Λ) t z gr)
          (shiftedResolvent (M8.comparisonPath ℓ ℓin Hh Yt t) (walkMatrix cd Λ) t z gr)ᴴ -
        twoRes (shiftedResolvent (M8.comparisonPathLeft ℓ ℓin Hh Yt t) (walkMatrix cd Λ) t z gl)
          (shiftedResolvent (M8.comparisonPathLeft ℓ ℓin Hh Yt t) (walkMatrix cd Λ) t z gl)ᴴ) ≤
          ℓin ^ (-900 : ℝ) * h ^ 2 ∧
      normOneOne (twoRes (shiftedResolvent (M8.comparisonPath ℓ ℓin Hh Yt t) (walkMatrix cd Λ) t z gr)
          (shiftedResolvent (M8.comparisonPath ℓ ℓin Hh Yt t) (walkMatrix cd Λ) t z gr)ᴴ -
        twoRes (shiftedResolvent (M8.comparisonPathLeft ℓ ℓin Hh Yt t) (walkMatrix cd Λ) t z gl)
          (shiftedResolvent (M8.comparisonPathLeft ℓ ℓin Hh Yt t) (walkMatrix cd Λ) t z gl)ᴴ) ≤
          ℓin ^ (-900 : ℝ) * h ^ 2)
    (hC : 0 ≤ C) (hh : 0 < h) (hQ1 : 1 ≤ Q) (hQ : Q ≤ ℓin ^ (1 / 10 ^ 7 : ℝ)) (hδh : (s' - s₁) * h ^ 2 ≤ Q)
    (hkL : 4 * (k : ℝ) * (2 * C + 4) ≤ ℓin ^ (0.003 : ℝ))
    {g₁ g : Λ → ℂ} (hg₁ : IsUpperSolution (M8.comparisonPath ℓ ℓin Hh Yt s₁) (walkMatrix cd Λ) s₁ z g₁)
    (hg : IsUpperSolution Hs (walkMatrix cd Λ) s' z g) (x : Λ) :
    ‖(opM tr (twoRes (shiftedResolvent Hs (walkMatrix cd Λ) s' z g) (shiftedResolvent Hs (walkMatrix cd Λ) s' z g)ᴴ -
        continuation (walkMatrix cd Λ) (s' - s₁)
          (twoRes (shiftedResolvent (M8.comparisonPath ℓ ℓin Hh Yt s₁) (walkMatrix cd Λ) s₁ z g₁)
            (shiftedResolvent (M8.comparisonPath ℓ ℓin Hh Yt s₁) (walkMatrix cd Λ) s₁ z g₁)ᴴ)) *ᵥ f) x‖ ≤
      ℓin ^ (-0.015 : ℝ) * h ^ 2 := by
  set S := walkMatrix cd Λ with hSd
  set R := M8.radius ℓin with hRd
  have hR : 0 < R := Real.rpow_pos_of_pos (by linarith) _
  have hcle : ∀ i < k, c i ≤ c (i + 1) := fun i hi => (hc i hi).le
  have hmono := chain_bounds hcle
  have hss : s₁ ≤ s' := by
    rw [← hc0, ← hck]
    exact NNReal.coe_le_coe.2 (hmono k le_rfl).1
  have hle_s : ∀ i ≤ k, s₁ ≤ c i ∧ (c i : ℝ) ≤ s' := fun i hi => by
    rw [← hc0, ← hck]
    exact ⟨NNReal.coe_le_coe.2 (hmono i hi).1, NNReal.coe_le_coe.2 (hmono i hi).2⟩
  -- the start
  have hH₁ : (M8.comparisonPath ℓ ℓin Hh Yt s₁).IsHermitian := by
    have := hHerm 0 hk
    rwa [hHc 0 hk, hc0] at this
  obtain ⟨hunit, hcont, hdual⟩ := dual_facts hM hcf hdeg hH₁ hs₁ hss hs' hz hg₁ hR (fun x => (hg₁b g₁ hg₁ x).1)
    (fun x => (hg₁b g₁ hg₁ x).2) tr
  rw [hQd] at hdual
  set X₁ := opM tr (twoRes (shiftedResolvent (M8.comparisonPath ℓ ℓin Hh Yt s₁) S s₁ z g₁)
    (shiftedResolvent (M8.comparisonPath ℓ ℓin Hh Yt s₁) S s₁ z g₁)ᴴ) with hX₁
  -- every stretch runs to its end
  have hst : ∀ i < k, ContinuousOn (fun t => Matrix.of.symm (opM tr (twoRes (G₁ i t ω) (G₂ i t ω))))
      (Set.Icc (c i) (c (i + 1))) ∧ ∀ t, c i ≤ t → t ≤ c (i + 1) →
      stretchState S W (c i) (Hc i) Hr t ω ∈ F i ∧
      (∀ g, IsUpperSolution (stretchState S W (c i) (Hc i) Hr t ω).2.1 S t z g →
        G₁ i t ω = shiftedResolvent (stretchState S W (c i) (Hc i) Hr t ω).2.1 S t z g ∧
        G₂ i t ω = (shiftedResolvent (stretchState S W (c i) (Hc i) Hr t ω).2.1 S t z g)ᴴ) ∧
      IntervalIntegrable (fun r : ℝ => Matrix.of.symm
        (M3.pairDriftOn S r.toNNReal (G₁ i r.toNNReal ω) (G₂ i r.toNNReal ω) Finset.univ)) volume (c i) t ∧
      opM tr (twoRes (G₁ i t ω) (G₂ i t ω)) *ᵥ (f + (s' - t) • gd ω) =
        opM tr (twoRes (G₁ i (c i) ω) (G₂ i (c i) ω)) *ᵥ (f + (s' - c i) • gd ω) + Nd i t ω +
          timeIntegral (fun s => opM tr (M3.pairDriftOn S s (G₁ i s ω) (G₂ i s ω) Finset.univ) *ᵥ
            (f + (s' - s) • gd ω) - opM tr (twoRes (G₁ i s ω) (G₂ i s ω)) *ᵥ gd ω) (c i) t := by
    intro i hi
    obtain ⟨hA, hτ, hat⟩ := good_stretch (hS i hi) (hω i hi) (hcle i hi) (hlive i hi)
    obtain ⟨h1, h2⟩ := hat hA
    rw [hτ] at h1 h2
    exact ⟨h1, h2⟩
  have hτ : ∀ i < k, τ i ω = c (i + 1) := fun i hi =>
    (good_stretch (hS i hi) (hω i hi) (hcle i hi) (hlive i hi)).2.1
  -- `op 𝒳` at `c₀` and the direction
  have hstart0 : ∀ {G₁' G₂' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ},
      (∀ g, IsUpperSolution (stretchState S W (c 0) (Hc 0) Hr (c 0) ω).2.1 S (c 0) z g →
        G₁' = shiftedResolvent (stretchState S W (c 0) (Hc 0) Hr (c 0) ω).2.1 S (c 0) z g ∧
        G₂' = (shiftedResolvent (stretchState S W (c 0) (Hc 0) Hr (c 0) ω).2.1 S (c 0) z g)ᴴ) →
      opM tr (twoRes G₁' G₂') = X₁ := by
    intro G₁' G₂' hcl
    rw [stretchState_start, hHc 0 hk, hc0] at hcl
    rw [clause_twoRes hcl hg₁]
  obtain ⟨hAf, -, hatf⟩ := good_stretch hSf hωf (hcle 0 hk) (hlive 0 hk)
  have hXf := hstart0 ((hatf hAf).2 (c 0) le_rfl (hSf.2.1 ω).1).2.1
  have hgdω : gd ω = dirOf S X₁ s₁ s' f := by rw [hgd hAf, hXf, hc0]
  -- the bounds of `row_sample`
  set Ku := 1 + R ^ 4 * Q with hKu
  have hKu0 : 0 ≤ Ku := by have := hQ1; positivity
  have hd : 0 < (R ^ 2)⁻¹ / 2 := by positivity
  have hJ0 : 0 ≤ ℓin ^ (-900 : ℝ) * h ^ 2 := by have := Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < ℓin) (-900); positivity
  have hJ : ∀ i < k, ∀ y, ‖(((if i + 1 < k then opM tr (twoRes (G₁ (i + 1) (c (i + 1)) ω) (G₂ (i + 1) (c (i + 1)) ω))
      else opM tr (twoRes (shiftedResolvent Hs S s' z g) (shiftedResolvent Hs S s' z g)ᴴ)) -
        opM tr (twoRes (G₁ i (c (i + 1)) ω) (G₂ i (c (i + 1)) ω))) *ᵥ dualVec S X₁ s₁ s' f (c (i + 1))) y‖ ≤
      ℓin ^ (-900 : ℝ) * h ^ 2 * Ku / ((R ^ 2)⁻¹ / 2) * w y := by
    intro i hi y
    have hv := hdual f hf (c (i + 1)) (hle_s (i + 1) hi).1 (hle_s (i + 1) hi).2
    obtain ⟨hFl, hcll, -, -⟩ := (hst i hi).2 (c (i + 1)) (hcle i hi) le_rfl
    have hin : (stretchState S W (c i) (Hc i) Hr (c (i + 1)) ω).2.1 =
        M8.comparisonPathLeft ℓ ℓin Hh Yt (c (i + 1)) := by
      change Hc i ω + (hermitianBM S W (c (i + 1)) ω - hermitianBM S W (c i) ω) = _
      rw [hHc i hi, ← hHh, ← hHh, comparisonPathLeft_stretch hL (NNReal.coe_lt_coe.2 (hc i hi))
        fun s hs h1 => not_lt.1 fun h2 => hgap i hi s hs ⟨h1, h2⟩]
    obtain ⟨gl, hgl⟩ := hFup i hi _ hFl
    have hgl' : IsUpperSolution (M8.comparisonPathLeft ℓ ℓin Hh Yt (c (i + 1))) S (c (i + 1)) z gl := by
      rw [← hin]
      exact hgl
    rw [hin] at hcll
    by_cases hik : i + 1 < k
    · rw [ite_eq_left hik]
      obtain ⟨hFr, hclr, -, -⟩ := (hst (i + 1) hik).2 (c (i + 1)) le_rfl (hcle _ hik)
      obtain ⟨gr, hgr⟩ := hFup (i + 1) hik _ hFr
      have e : (stretchState S W (c (i + 1)) (Hc (i + 1)) Hr (c (i + 1)) ω).2.1 =
          M8.comparisonPath ℓ ℓin Hh Yt (c (i + 1)) := by rw [stretchState_start, hHc _ hik]
      have hgr' : IsUpperSolution (M8.comparisonPath ℓ ℓin Hh Yt (c (i + 1))) S (c (i + 1)) z gr := by
        rw [← e]
        exact hgr
      rw [e] at hclr
      rw [clause_twoRes hclr hgr', clause_twoRes hcll hgl']
      have hlt : ((c (i + 1) : ℝ≥0) : ℝ) < s' := by
        rw [← hck]
        exact NNReal.coe_lt_coe.2 (lt_of_lt_of_le (hc (i + 1) hik) (hmono (i + 2) (by omega)).2)
      have hs1 : s₁ < c (i + 1) := by
        rw [← hc0]
        exact NNReal.coe_lt_coe.2 (lt_of_le_of_lt (hmono i hi.le).1 (hc i hi))
      exact jump_bound _ _ tr hJ0 hKu0 (Or.inr (hjump _ (hcorr (i + 1) (by omega) hik) hs1 (hle_s (i + 1) hi).2
        (Or.inl hlt) gl gr hgl' hgr')) hv hd (fun y => (hw y).1) y
    · rw [ite_eq_right hik]
      obtain rfl : i + 1 = k := by omega
      have hck' : ((c (i + 1) : ℝ≥0) : ℝ) = s' := hck
      rw [hck'] at hcll hgl' hv ⊢
      have hs1 : s₁ < s' := by
        rw [← hc0, ← hck']
        exact NNReal.coe_lt_coe.2 (lt_of_le_of_lt (hmono i hi.le).1 (hc i hi))
      cases side
      · rw [hHs' rfl] at hg ⊢
        rw [clause_twoRes hcll hg]
        exact jump_bound _ _ tr hJ0 hKu0 (Or.inl rfl) hv hd (fun y => (hw y).1) y
      · rw [hHs rfl] at hg ⊢
        by_cases hct : M8.IsCorrectionTime ℓ ℓin s'
        · rw [clause_twoRes hcll hgl']
          exact jump_bound _ _ tr hJ0 hKu0 (Or.inr (hjump s' hct hs1 le_rfl (Or.inr rfl) gl g hgl' hg)) hv hd
            (fun y => (hw y).1) y
        · rw [QD.Lib.M8Path.comparisonPath_of_not hL hct] at hg ⊢
          rw [clause_twoRes hcll hg]
          exact jump_bound _ _ tr hJ0 hKu0 (Or.inl rfl) hv hd (fun y => (hw y).1) y
  have hrow := row_sample cd tr X₁ f (w := w) (fun y => hd.trans_le (hw y).1) hd (fun y => (hw y).1) hc0 hck hcle hs'
    (G₁ := fun i r => G₁ i r ω) (G₂ := fun i r => G₂ i r ω) (Nd := fun i t => Nd i t ω)
    (opM tr (twoRes (shiftedResolvent Hs S s' z g) (shiftedResolvent Hs S s' z g)ᴴ))
    (u := ℓin ^ (-0.019 : ℝ) * h ^ 2)
    (b := C * R ^ 1000 * ℓin ^ (-(4 / 100 : ℝ)) * h ^ 4 * (1 + R ^ 4 * Q))
    (j := ℓin ^ (-900 : ℝ) * h ^ 2 * Ku / ((R ^ 2)⁻¹ / 2))
    (by positivity) (by positivity) (by positivity)
    (fun _ => hstart0 ((hst 0 hk).2 (c 0) le_rfl (hcle 0 hk)).2.1)
    (fun i hi => (hst i hi).1) (fun i hi => ((hst i hi).2 (c (i + 1)) (hcle i hi) le_rfl).2.2.1) hunit
    (fun i hi t h1 h2 => by rw [← hgdω]; exact ((hst i hi).2 t h1 h2).2.2.2)
    (fun i hi t h1 h2 y => by
      by_contra hcon
      exact hoff ⟨i, hi, t, h1, h2, by rw [hτ i hi]; exact_mod_cast h2, y, not_lt.1 hcon⟩)
    (fun i hi r h1 h2 y => by
      have hr0 : 0 ≤ r := (NNReal.coe_nonneg _).trans h1.le
      have ht1 : c i ≤ r.toNNReal := (Real.le_toNNReal_iff_coe_le hr0).2 h1.le
      have ht2 : r.toNNReal ≤ c (i + 1) := Real.toNNReal_le_iff_le_coe.2 h2
      obtain ⟨hF, hcl, -, -⟩ := (hst i hi).2 _ ht1 ht2
      exact hrateZ i hi _ hF (isHermitian_stretchState (hHerm i hi)) rfl _ _ hcl _
        (hdual f hf r ((hle_s i hi.le).1.trans h1.le) (h2.trans (hle_s (i + 1) hi).2)) y)
    hJ
    (fun i hi r h1 h2 y => by
      obtain ⟨hF, hcl, -, -⟩ := (hst i hi).2 r h1 h2
      exact hrateA i hi _ hF (isHermitian_stretchState (hHerm i hi)) rfl _ _ hcl y)
    hk x
  rw [hQd] at hrow
  rw [opM_sub, hcont]
  exact row_sample_num hL hC (Nat.cast_nonneg k) hh hQ1 hQ (by linarith) hδh hkL (hw x).2 hrow

end QD.M8Tail
