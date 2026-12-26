module

public import QD.Proofs.Persist.PieceLive

/-!
# Persistence: the tail bound of one test on one piece, abstract in the test

Proposition 8.11 ((8.32)) and (Step 4). `QD.Persist.piece_bound` with the chain
for the increment input (`QD.Persist.piece_test'` there) replaced by an abstract hypothesis `QD.Persist.ChainBound`: for every
stopping time `σ`, every start `H_s` known at `a` and every trace field with the live condition up to `σ`, a drift condition `Dr`
(at `a < s < b`, `s < σ`) and a bracket condition `Va` (at `a ≤ s ≤ b`, `s < σ`) on the resolvent give the tail bound for the
test value `X(G, ω)` with the bound `Bd`. This serves the smooth tests and the Schatten test (Lemma 6.7 (iii)) alike.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Matrix NNReal ENNReal

namespace QD.Persist

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The tail bound of a test `X` on the piece `[a, b]` for the increment input started at any `H_s` known at `a`, given the
live condition, the drift condition `Dr` and the bracket condition `Va` strictly before a stopping time. -/
@[expose] def ChainBound {Ω : Type} {mΩ : MeasurableSpace Ω} (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ) (S : Matrix Λ Λ ℝ) (z : ℂ) (a b : ℝ≥0) (A : Set Ω) (K : ℝ≥0∞)
    (X : Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Ω → ℝ) (Bd : ℝ≥0 → Ω → ℝ)
    (Dr Va : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Prop) : Prop :=
  ∀ σ : Ω → WithTop ℝ≥0, IsStoppingTime ℱ σ →
  ∀ (Hs : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (gp : ℝ≥0 → Ω → Λ → ℂ),
    Measurable[ℱ a] Hs → (∀ ω, (Hs ω).IsHermitian) →
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0, a ≤ t ∧ t ≤ b ∧ (t : WithTop ℝ≥0) ≤ σ ω →
      LiveOK S z (Hs ω + ∑ ι : CubeDirection Λ M, ((W ι.toLattice t ω - W ι.toLattice a ω : ℝ) : ℂ) • direction S ι)
        t (gp t ω)) →
    (∀ᵐ ω ∂P, ∀ s : ℝ≥0, a < s → s < b → (s : WithTop ℝ≥0) < σ ω →
      Dr s ω (shiftedResolvent (Hs ω + ∑ ι : CubeDirection Λ M,
        ((W ι.toLattice s ω - W ι.toLattice a ω : ℝ) : ℂ) • direction S ι) S s z (gp s ω))) →
    (∀ᵐ ω ∂P, ∀ s : ℝ≥0, a ≤ s → s ≤ b → (s : WithTop ℝ≥0) < σ ω →
      Va s ω (shiftedResolvent (Hs ω + ∑ ι : CubeDirection Λ M,
        ((W ι.toLattice s ω - W ι.toLattice a ω : ℝ) : ℂ) • direction S ι) S s z (gp s ω))) →
    P (A ∩ {ω | ∃ t : ℝ≥0, a ≤ t ∧ t ≤ b ∧ (t : WithTop ℝ≥0) ≤ σ ω ∧
      X (shiftedResolvent (Hs ω + ∑ ι : CubeDirection Λ M,
          ((W ι.toLattice a ω - W ι.toLattice a ω : ℝ) : ℂ) • direction S ι) S a z (gp a ω)) ω + Bd t ω <
        X (shiftedResolvent (Hs ω + ∑ ι : CubeDirection Λ M,
          ((W ι.toLattice t ω - W ι.toLattice a ω : ℝ) : ℂ) • direction S ι) S t z (gp t ω)) ω}) ≤ K * P A

/-- **One test on one piece, for the input path, abstract in the test.** -/
theorem piece_gen {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {c : Cond} {z : ℂ} {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W)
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
    {a b : ℝ≥0} (ha : sIn ≤ a) (hab : a < b) (hb : b ≤ sFin)
    (hT : ∀ u ∈ T, ¬ (a < u ∧ u < b)) (hnot : ∀ ω, ¬ ok ω a → sEx ω ≤ a)
    (hokm : MeasurableSet[ℱ a] {ω | ok ω a}) (hH'm : Measurable[ℱ a] (H' a)) (hH'h : ∀ ω, (H' a ω).IsHermitian)
    {A : Set Ω} {K : ℝ≥0∞} {X : Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Ω → ℝ} {Bd : ℝ≥0 → Ω → ℝ}
    {Dr Va : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Prop}
    (hchain : (∃ ωo, ok ωo a) → ChainBound P ℱ W (walkMatrix c Λ) z a b A K X Bd Dr Va) :
    let S := walkMatrix c Λ
    let G : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => shiftedResolvent (H' t ω) S t z (g t ω)
    let Gpc : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => by
      classical exact if t = b ∧ b ∈ T then shiftedResolvent (Hpre b ω) S b z (gpre b ω) else G t ω
    (∀ᵐ ω ∂P, ∀ s : ℝ≥0, a < s → s < b → (s : WithTop ℝ≥0) < σ ω → Dr s ω (G s ω)) →
    (∀ᵐ ω ∂P, ∀ s : ℝ≥0, a ≤ s → s < b → (s : WithTop ℝ≥0) < σ ω → Va s ω (G s ω)) →
    P (A ∩ {ω | ∃ t : ℝ≥0, a < t ∧ t ≤ b ∧ (t : WithTop ℝ≥0) ≤ σ ω ∧ X (G a ω) ω + Bd t ω < X (Gpc t ω) ω}) ≤
      K * P A := by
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
    have hsub : A ∩ {ω | ∃ t : ℝ≥0, a < t ∧ t ≤ b ∧ (t : WithTop ℝ≥0) ≤ σ ω ∧ X (G a ω) ω + Bd t ω < X (Gpc t ω) ω} ⊆
        {ω | ¬ σ ω = ((sEx ω).toNNReal : WithTop ℝ≥0)} := by
      rintro ω ⟨-, t, h1, -, h3, -⟩ hσω
      exact hgood ω (hoka ω t hσω h1 h3)
    rw [measure_mono_null hsub hnull]
    exact zero_le
  have hch := hchain hgood
  obtain ⟨ωo, hωo⟩ := hgood
  obtain ⟨hHs, hHerm, hlive, hid, hidb⟩ := piece_live (P := P) (ℱ := ℱ) (σ := σ) hrel hWc hpre hσ hsEx hokEx hokLive
    hleft hg hgpre ha hab hb hT hnot hokm hH'm hH'h ωo hωo
  have hσb : IsStoppingTime ℱ fun ω => min (σ ω) (b : WithTop ℝ≥0) := hσs.min_const b
  have hlive' := hlive
  let gp : ℝ≥0 → Ω → Λ → ℂ := fun t ω =>
    if t = a then (if ok ω a then g a ω else g a ωo) else if t = b ∧ b ∈ T then gpre b ω else g t ω
  have key := hch _ hσb _ gp hHs hHerm ?_ ?_ ?_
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
