module

public import QD.Proofs.Persist.PieceLive
public import QD.Proofs.Persist.PartialChain

/-!
# Persistence: the tail bound of one smooth test on one piece, for the input path itself

Proposition 8.11 ((8.32)) and (Step 4). `QD.Persist.piece_live` (input with a good
start, the live condition) and `QD.Persist.piece_test'` (the chain from Lemma 6.1 to the tail bound, used with the stopping time
`min σ b`, so that the drift and the bracket are needed only strictly inside the piece and strictly before the exit) give, for a
test `φ(ori G, p)` with `φ` smooth: outside an event of conditional probability `2 exp(-x²/(16V))`, at every `t ∈ (a, b]` with
`t ≤ σ`, the test at `t` (at a correction `b`, the value before the jump: `Gpc`) satisfies the damped comparison from `a`. The
drift and the bracket are those of the resolvent `G` of `H'` and `g`, at `a < s < b` (resp. `a ≤ s < b`) with `s < σ`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Matrix NNReal ENNReal

namespace QD.Persist

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **One smooth test on one piece, for the input path.** -/
theorem piece_bound (hM2 : QD.M2Ito.Stmt) (hIto : QD.ItoFormula.Stmt) (hMax : QD.M2Maximal.Stmt)
    (hEx : QD.ItoIntegralExists.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) {a₀ b₀ : ℝ}
    (ha₀ : -2 < a₀) (hab₀ : a₀ ≤ b₀) (hb₀ : b₀ < 2) {n : ℕ} (hcube : IsCubeOfSide Λ n) {c : Cond}
    (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 1 ≤ M) {z : ℂ} (hzre : z.re ∈ Set.Icc a₀ b₀)
    (hzim : 0 ≤ z.im) (hzim1 : z.im ≤ 1)
    {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W)
    {H' Hpre : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g gpre : ℝ≥0 → Ω → Λ → ℂ}
    {sIn sFin : ℝ≥0} {T : Finset ℝ≥0} {ok : Ω → ℝ → Prop} {sEx : Ω → ℝ} {σ : Ω → WithTop ℝ≥0}
    (hσs : IsStoppingTime ℱ σ)
    (hrel : ∀ s t, sIn ≤ s → s ≤ t → t ≤ sFin → (∀ u ∈ T, ¬ (s < u ∧ u ≤ t)) → ∀ ω,
      H' t ω - hermitianBM (walkMatrix c Λ) W t ω = H' s ω - hermitianBM (walkMatrix c Λ) W s ω)
    (hpre : ∀ᵐ ω ∂P, ∀ t ∈ T, Tendsto (fun u => H' u ω) (𝓝[<] t) (𝓝 (Hpre t ω)))
    (hσ : ∀ᵐ ω ∂P, σ ω = ((sEx ω).toNNReal : WithTop ℝ≥0)) (hsEx : ∀ ω, (sIn : ℝ) ≤ sEx ω)
    (hokEx : ∀ ω (u : ℝ), (sIn : ℝ) ≤ u → u < sEx ω → ok ω u)
    (hokLive : ∀ ω (t : ℝ≥0), sIn ≤ t → t ≤ sFin → ok ω t → LiveOK (walkMatrix c Λ) z (H' t ω) t (g t ω))
    (hleft : ∀ ω (t : ℝ≥0) (Hl : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (gl : Λ → ℂ), sIn < t → t ≤ sFin →
      Tendsto (fun u => H' u ω) (𝓝[<] t) (𝓝 Hl) →
      ((∃ g', M4.IsStabilityBranch Hl (walkMatrix c Λ) t z g') → M4.IsStabilityBranch Hl (walkMatrix c Λ) t z gl) →
      (∀ᶠ u : ℝ≥0 in 𝓝[<] t, ok ω u) → LiveOK (walkMatrix c Λ) z Hl t gl)
    (hg : ∀ t ω, (∃ g', M4.IsStabilityBranch (H' t ω) (walkMatrix c Λ) t z g') →
      M4.IsStabilityBranch (H' t ω) (walkMatrix c Λ) t z (g t ω))
    (hgpre : ∀ t ∈ T, ∀ ω, (∃ g', M4.IsStabilityBranch (Hpre t ω) (walkMatrix c Λ) t z g') →
      M4.IsStabilityBranch (Hpre t ω) (walkMatrix c Λ) t z (gpre t ω))
    {a b : ℝ≥0} (ha0 : 0 < a) (ha : sIn ≤ a) (hab : a < b) (hb : b ≤ sFin) (hb1 : (b : ℝ) ≤ 1)
    (hT : ∀ u ∈ T, ¬ (a < u ∧ u < b)) (hnot : ∀ ω, ¬ ok ω a → sEx ω ≤ a)
    (hokm : MeasurableSet[ℱ a] {ω | ok ω a}) (hH'm : Measurable[ℱ a] (H' a)) (hH'h : ∀ ω, (H' a ω).IsHermitian)
    (adj : Bool) {Pm : Type} [NormedAddCommGroup Pm] [NormedSpace ℝ Pm] [FiniteDimensional ℝ Pm]
    {φ : ((Λ × Fin M) → (Λ × Fin M) → ℂ) × Pm → ℝ} (hφ : ContDiff ℝ 2 φ) {p : Ω → Pm}
    (hp : @StronglyMeasurable _ _ _ (ℱ a) p)
    {ξ r e v : ℝ → ℝ} {cf V x : ℝ} {cn : Ω → ℝ} (hcn : Measurable[ℱ a] cn) (hcn0 : ∀ ω, 0 < cn ω)
    (hξ0 : ∀ t ∈ Icc (a : ℝ) b, 0 < ξ t) (hr0 : ∀ t ∈ Icc (a : ℝ) b, 0 ≤ r t) (hr : ContinuousOn r (Icc (a : ℝ) b))
    (hrate : ∀ t₁ t₂, (a : ℝ) ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ b → ∫ t in t₁..t₂, r t ≤ Real.log (ξ t₂) - Real.log (ξ t₁))
    (hcf : 0 ≤ cf) (he : IntervalIntegrable e volume a b)
    (hv : IntervalIntegrable v volume a b) (hv0 : ∀ s ∈ Icc (a : ℝ) b, 0 ≤ v s) (hV : ∫ s in (a : ℝ)..b, v s ≤ V)
    (hV0 : 0 < V) (hx0 : 0 < x) (hx : 16 * V ≤ x ^ 2) {A : Set Ω} (hA : MeasurableSet[ℱ a] A) :
    let S := walkMatrix c Λ
    let G : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => shiftedResolvent (H' t ω) S t z (g t ω)
    let Gpc : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => by
      classical exact if t = b ∧ b ∈ T then shiftedResolvent (Hpre b ω) S b z (gpre b ω) else G t ω
    (∀ᵐ ω ∂P, ∀ s : ℝ≥0, a < s → s < b → (s : WithTop ℝ≥0) < σ ω →
      fderiv ℝ (fun Z => φ (Z, p ω)) (oriL adj (G s ω)) (oriL adj (resolventDrift S s (G s ω))) +
          (1 / 2 : ℝ) * ∑ ι, fderiv ℝ (fderiv ℝ fun Z => φ (Z, p ω)) (oriL adj (G s ω))
            (oriL adj (resolventNoise S s (G s ω) ι)) (oriL adj (resolventNoise S s (G s ω) ι)) ≤
        cn ω * ξ s * (cf * r s + e s)) →
    (∀ᵐ ω ∂P, ∀ s : ℝ≥0, a ≤ s → s < b → (s : WithTop ℝ≥0) < σ ω →
      ∑ ι, fderiv ℝ (fun Z => φ (Z, p ω)) (oriL adj (G s ω)) (oriL adj (resolventNoise S s (G s ω) ι)) ^ 2 ≤
        (cn ω * ξ s) ^ 2 * v s) →
    P (A ∩ {ω | ∃ t : ℝ≥0, a < t ∧ t ≤ b ∧ (t : WithTop ℝ≥0) ≤ σ ω ∧
        φ (oriL adj (G a ω), p ω) + cf * (cn ω * ξ t - cn ω * ξ a) + cn ω * ξ t * (∫ s in (a : ℝ)..t, max (e s) 0) +
          2 * x * (cn ω * ξ t) < φ (oriL adj (Gpc t ω), p ω)}) ≤
      ENNReal.ofReal (2 * Real.exp (-(x ^ 2 / (16 * V)))) * P A := by
  classical
  intro S G Gpc hDle hvar
  have hWc : ∀ᵐ ω ∂P, ∀ ι : CubeDirection Λ M, Continuous fun t => W ι.toLattice t ω :=
    ae_all_iff.2 fun ι => (hW.2.1 ι.toLattice).cont
  -- after `a`, a time `≤ σ` is at most the exit, and the bounds hold at `a`
  have hoka : ∀ ω t, σ ω = ((sEx ω).toNNReal : WithTop ℝ≥0) → a < t → (t : WithTop ℝ≥0) ≤ σ ω → ok ω a := by
    intro ω t hσω hat ht
    by_contra hn
    have h1 := hnot ω hn
    rw [hσω, WithTop.coe_le_coe, ← NNReal.coe_le_coe, Real.coe_toNNReal _ (sIn.2.trans (hsEx ω))] at ht
    have : (a : ℝ) < t := hat
    linarith
  by_cases hgood : ∃ ωo, ok ωo a
  swap
  · -- no path satisfies the bounds at `a`: the event is null
    push Not at hgood
    have hnull : P {ω | ¬ σ ω = ((sEx ω).toNNReal : WithTop ℝ≥0)} = 0 := ae_iff.1 hσ
    have hsub : A ∩ {ω | ∃ t : ℝ≥0, a < t ∧ t ≤ b ∧ (t : WithTop ℝ≥0) ≤ σ ω ∧
        φ (oriL adj (G a ω), p ω) + cf * (cn ω * ξ t - cn ω * ξ a) + cn ω * ξ t * (∫ s in (a : ℝ)..t, max (e s) 0) +
          2 * x * (cn ω * ξ t) < φ (oriL adj (Gpc t ω), p ω)} ⊆
        {ω | ¬ σ ω = ((sEx ω).toNNReal : WithTop ℝ≥0)} := by
      rintro ω ⟨-, t, h1, -, h3, -⟩ hσω
      exact hgood ω (hoka ω t hσω h1 h3)
    rw [measure_mono_null hsub hnull]
    exact zero_le
  obtain ⟨ωo, hωo⟩ := hgood
  obtain ⟨hHs, hHerm, hlive, hid, hidb⟩ := piece_live (P := P) (ℱ := ℱ) (σ := σ) hrel hWc hpre hσ hsEx hokEx hokLive
    hleft hg hgpre ha hab hb hT hnot hokm hH'm hH'h ωo hωo
  have hσb : IsStoppingTime ℱ fun ω => min (σ ω) (b : WithTop ℝ≥0) := hσs.min_const b
  have hlive' := hlive
  let gp : ℝ≥0 → Ω → Λ → ℂ := fun t ω =>
    if t = a then (if ok ω a then g a ω else g a ωo) else if t = b ∧ b ∈ T then gpre b ω else g t ω
  have key := piece_test' (gp := gp) (p := p) hM2 hIto hMax hEx hc0 hc1 ha₀ hab₀ hb₀ hcube hc hdeg hM hzre hzim hzim1 hW ha0 hab.le hb1 hσb
    hHs hHerm adj isOpen_univ hφ.contDiffOn hp hcn hcn0 hξ0 hr0 hr hrate hcf he hv hv0 hV hV0 hx0 hx hA ?_
    (Filter.Eventually.of_forall fun _ _ _ => Set.mem_univ _) ?_ ?_
  · refine le_trans (measure_mono_ae ?_) key
    filter_upwards [hσ, hid, hidb] with ω hσω hidω hidbω
    rintro ⟨hωA, t, h1, h2, h3, hbad⟩
    have hω := hoka ω t hσω h1 h3
    have hlt : (t : WithTop ℝ≥0) ≤ min (σ ω) (b : WithTop ℝ≥0) := le_min h3 (WithTop.coe_le_coe.2 h2)
    refine ⟨hωA, t, h1.le, h2, hlt, ?_⟩
    have hla : a ≤ a ∧ a ≤ b ∧ (a : WithTop ℝ≥0) ≤ σ ω := ⟨le_rfl, hab.le, (WithTop.coe_le_coe.2 h1.le).trans h3⟩
    obtain ⟨ea1, ea2⟩ := hidω a hla (Or.inr hω) (Or.inl hab)
    rw [ea1, show gp a ω = g a ω from ea2]
    by_cases hbT : t = b ∧ b ∈ T
    · obtain ⟨rfl, hbT'⟩ := hbT
      obtain ⟨eb1, eb2⟩ := hidbω ⟨h1.le, le_rfl, h3⟩ hbT'
      rw [eb1, show gp t ω = gpre t ω from eb2]
      have hG : Gpc t ω = shiftedResolvent (Hpre t ω) S t z (gpre t ω) := by simp [Gpc, hbT']
      rw [hG] at hbad
      exact hbad
    · have hor : t < b ∨ b ∉ T := by
        rcases h2.lt_or_eq with h | h
        · exact Or.inl h
        · exact Or.inr fun hb' => hbT ⟨h, hb'⟩
      obtain ⟨et1, et2⟩ := hidω t ⟨h1.le, h2, h3⟩ (Or.inl h1) hor
      rw [et1, show gp t ω = g t ω from et2]
      have hG : Gpc t ω = G t ω := by simp [Gpc, hbT]
      rw [hG] at hbad
      exact hbad
  · -- the live condition up to `min σ b`
    filter_upwards [hlive'] with ω hω t ht
    exact hω t ⟨ht.1, ht.2.1, ht.2.2.trans (min_le_left _ _)⟩
  · filter_upwards [hσ, hid, hDle] with ω hσω hidω hd s h1 h2 h3
    have h3' : (s : WithTop ℝ≥0) < σ ω := lt_of_lt_of_le h3 (min_le_left _ _)
    obtain ⟨e1, e2⟩ := hidω s ⟨h1.le, h2.le, h3'.le⟩ (Or.inl h1) (Or.inl h2)
    rw [e1, show gp s ω = g s ω from e2]
    exact hd s h1 h2 h3'
  · filter_upwards [hσ, hid, hvar] with ω hσω hidω hd s h1 h2 h3
    have h3' : (s : WithTop ℝ≥0) < σ ω := lt_of_lt_of_le h3 (min_le_left _ _)
    have h2' : s < b := by
      have := lt_of_lt_of_le h3 (min_le_right _ _)
      exact WithTop.coe_lt_coe.1 this
    have hω : ok ω a := by
      rcases h1.lt_or_eq with h | h
      · exact hoka ω s hσω h h3'.le
      · by_contra hn
        have hle := hnot ω hn
        have h3'' := h3'
        rw [hσω, ← h, WithTop.coe_lt_coe, ← NNReal.coe_lt_coe,
          Real.coe_toNNReal _ (sIn.2.trans (hsEx ω))] at h3''
        linarith
    obtain ⟨e1, e2⟩ := hidω s ⟨h1, h2'.le, h3'.le⟩ (Or.inr hω) (Or.inl h2')
    rw [e1, show gp s ω = g s ω from e2]
    exact hd s h1 h2' h3'

end QD.Persist
