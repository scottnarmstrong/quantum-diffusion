module

public import QD.Proofs.Persist.LiveCond
public import QD.Lib.M8TailShared

/-!
# Persistence: the input on a piece between corrections, with a good start

Proposition 8.11, Definition 8.10 and Lemma 8.20. On a piece `[a, b]` (no correction in
`(a, b)`, possibly one at `b`) Lemma 6.1 is applied (`QD.Persist.piece_test`) to the input
`H_t = H_s + ∑ (W_ι(t) - W_ι(a)) V_ι` with the start `H_s = H'_a` where the bounds hold at `a`, and a fixed good start
`H'_a(ωo)` elsewhere (there the exit is at most `a`, so only the time `a` is live); the trace field is `g` (the substitute at `a`,
`gpre b` at a correction `b`). The live condition holds up to the exit: before it from the bounds (`hokLive`), at it and at
a correction `b` from the left limit (`hleft`). The input agrees with `H'` before `b` (and at `b` if `b ∉ T`) and with `Hpre b`
at a correction `b`.
-/

public section

open MeasureTheory Filter Topology
open scoped Matrix NNReal

namespace QD.Persist
open QD.Lib.M8TailShared (hermitianBM_sub)

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The increment input is continuous in time when the Brownian paths are. -/
lemma continuous_increment {Ω : Type*} {S : Matrix Λ Λ ℝ} {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hW : ∀ ι : CubeDirection Λ M, Continuous fun t => W ι.toLattice t ω) (Hs : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (a : ℝ≥0) :
    Continuous fun t => Hs + ∑ ι : CubeDirection Λ M, ((W ι.toLattice t ω - W ι.toLattice a ω : ℝ) : ℂ) • direction S ι :=
  continuous_const.add (continuous_finsetSum _ fun ι _ =>
    (Complex.continuous_ofReal.comp ((hW ι).sub continuous_const)).smul continuous_const)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {S : Matrix Λ Λ ℝ} {z : ℂ} {W : LatticeDirection M → ℝ≥0 → Ω → ℝ}
  {H' Hpre : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g gpre : ℝ≥0 → Ω → Λ → ℂ}
  {sIn sFin : ℝ≥0} {T : Finset ℝ≥0} {ok : Ω → ℝ → Prop} {sEx : Ω → ℝ} {σ : Ω → WithTop ℝ≥0}

/-- **The live condition on a piece, with a good start.** -/
theorem piece_live
    (hrel : ∀ s t, sIn ≤ s → s ≤ t → t ≤ sFin → (∀ u ∈ T, ¬ (s < u ∧ u ≤ t)) → ∀ ω,
      H' t ω - hermitianBM S W t ω = H' s ω - hermitianBM S W s ω)
    (hWc : ∀ᵐ ω ∂P, ∀ ι : CubeDirection Λ M, Continuous fun t => W ι.toLattice t ω)
    (hpre : ∀ᵐ ω ∂P, ∀ t ∈ T, Tendsto (fun u => H' u ω) (𝓝[<] t) (𝓝 (Hpre t ω)))
    (hσ : ∀ᵐ ω ∂P, σ ω = ((sEx ω).toNNReal : WithTop ℝ≥0)) (hsEx : ∀ ω, (sIn : ℝ) ≤ sEx ω)
    (hokEx : ∀ ω (u : ℝ), (sIn : ℝ) ≤ u → u < sEx ω → ok ω u)
    (hokLive : ∀ ω (t : ℝ≥0), sIn ≤ t → t ≤ sFin → ok ω t → LiveOK S z (H' t ω) t (g t ω))
    (hleft : ∀ ω (t : ℝ≥0) (Hl : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (gl : Λ → ℂ), sIn < t → t ≤ sFin →
      Tendsto (fun u => H' u ω) (𝓝[<] t) (𝓝 Hl) →
      ((∃ g', M4.IsStabilityBranch Hl S t z g') → M4.IsStabilityBranch Hl S t z gl) →
      (∀ᶠ u : ℝ≥0 in 𝓝[<] t, ok ω u) → LiveOK S z Hl t gl)
    (hg : ∀ t ω, (∃ g', M4.IsStabilityBranch (H' t ω) S t z g') → M4.IsStabilityBranch (H' t ω) S t z (g t ω))
    (hgpre : ∀ t ∈ T, ∀ ω, (∃ g', M4.IsStabilityBranch (Hpre t ω) S t z g') →
      M4.IsStabilityBranch (Hpre t ω) S t z (gpre t ω))
    {a b : ℝ≥0} (ha : sIn ≤ a) (hab : a < b) (hb : b ≤ sFin) (hT : ∀ u ∈ T, ¬ (a < u ∧ u < b))
    (hnot : ∀ ω, ¬ ok ω a → sEx ω ≤ a)
    (hokm : MeasurableSet[ℱ a] {ω | ok ω a}) (hH'm : Measurable[ℱ a] (H' a)) (hH'h : ∀ ω, (H' a ω).IsHermitian)
    (ωo : Ω) (hωo : ok ωo a) :
    let Hs : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ω => by
      classical exact if ok ω a then H' a ω else H' a ωo
    let gp : ℝ≥0 → Ω → Λ → ℂ := fun t ω => by
      classical exact if t = a then (if ok ω a then g a ω else g a ωo) else if t = b ∧ b ∈ T then gpre b ω else g t ω
    let Hp : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω =>
      Hs ω + ∑ ι : CubeDirection Λ M, ((W ι.toLattice t ω - W ι.toLattice a ω : ℝ) : ℂ) • direction S ι
    let live : ℝ≥0 → Ω → Prop := fun t ω => a ≤ t ∧ t ≤ b ∧ (t : WithTop ℝ≥0) ≤ σ ω
    Measurable[ℱ a] Hs ∧ (∀ ω, (Hs ω).IsHermitian) ∧
      (∀ᵐ ω ∂P, ∀ t, live t ω → LiveOK S z (Hp t ω) t (gp t ω)) ∧
      (∀ᵐ ω ∂P, ∀ t, live t ω → (a < t ∨ ok ω a) → (t < b ∨ b ∉ T) → Hp t ω = H' t ω ∧ gp t ω = g t ω) ∧
      (∀ᵐ ω ∂P, live b ω → b ∈ T → Hp b ω = Hpre b ω ∧ gp b ω = gpre b ω) := by
  classical
  intro Hs gp Hp live
  have hba : b ≠ a := hab.ne'
  -- a live time is at most the exit
  have hle : ∀ ω t, σ ω = ((sEx ω).toNNReal : WithTop ℝ≥0) → live t ω → (t : ℝ) ≤ sEx ω := by
    intro ω t hσω ht
    have h := ht.2.2
    rw [hσω, WithTop.coe_le_coe] at h
    have h0 : (0 : ℝ) ≤ sEx ω := sIn.2.trans (hsEx ω)
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ h0] at h
    exact h
  -- after `a` the bounds hold at `a`
  have hoka : ∀ ω t, σ ω = ((sEx ω).toNNReal : WithTop ℝ≥0) → live t ω → a < t → ok ω a := by
    intro ω t hσω ht hat
    by_contra hn
    have h1 := hnot ω hn
    have h2 := hle ω t hσω ht
    have : (a : ℝ) < t := hat
    linarith
  -- on the piece the increment input is `H'`
  have hinc : ∀ ω, ok ω a → ∀ t, a ≤ t → t ≤ b → (t < b ∨ b ∉ T) → Hp t ω = H' t ω := by
    intro ω hω t h1 h2 h3
    have hnoT : ∀ u ∈ T, ¬ (a < u ∧ u ≤ t) := by
      rintro u hu ⟨hu1, hu2⟩
      rcases h3 with h3 | h3
      · exact hT u hu ⟨hu1, hu2.trans_lt h3⟩
      · rcases (hu2.trans h2).lt_or_eq with h4 | h4
        · exact hT u hu ⟨hu1, h4⟩
        · exact h3 (h4 ▸ hu)
    have h := hrel a t ha h1 (h2.trans hb) hnoT ω
    simp only [Hp, Hs, hω, ite_true]
    rw [sub_eq_iff_eq_add] at h
    rw [h, ← hermitianBM_sub]
    abel
  -- left limits of `H'` inside the piece
  have hlim : ∀ ω, (∀ ι : CubeDirection Λ M, Continuous fun t => W ι.toLattice t ω) → ok ω a → ∀ t, a < t → t ≤ b →
      Tendsto (fun u => H' u ω) (𝓝[<] t) (𝓝 (Hp t ω)) := by
    intro ω hW hω t h1 h2
    have hc : Tendsto (fun u => Hp u ω) (𝓝[<] t) (𝓝 (Hp t ω)) :=
      ((continuous_increment (S := S) hW (Hs ω) a).tendsto t).mono_left nhdsWithin_le_nhds
    refine hc.congr' ?_
    have hmem : Set.Ioo a t ∈ 𝓝[<] t := Ioo_mem_nhdsLT h1
    filter_upwards [hmem] with u hu
    exact hinc ω hω u hu.1.le (hu.2.le.trans h2) (Or.inl (hu.2.trans_le h2))
  -- the bounds hold eventually before a time `≤` the exit after `a`
  have hev : ∀ ω t, a < t → (t : ℝ) ≤ sEx ω → ∀ᶠ u : ℝ≥0 in 𝓝[<] t, ok ω u := by
    intro ω t h1 h2
    have hmem : Set.Ioo a t ∈ 𝓝[<] t := Ioo_mem_nhdsLT h1
    filter_upwards [hmem] with u hu
    have hu1 : (sIn : ℝ) ≤ u := NNReal.coe_le_coe.2 (ha.trans hu.1.le)
    have hu2 : (u : ℝ) < t := hu.2
    exact hokEx ω u hu1 (hu2.trans_le h2)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact Measurable.ite hokm hH'm measurable_const
  · intro ω
    simp only [Hs]
    split_ifs
    · exact hH'h ω
    · exact hH'h ωo
  · filter_upwards [hσ, hWc, hpre] with ω hσω hW hpω t ht
    rcases ht.1.lt_or_eq with hat | hat
    · -- after `a`
      have hω := hoka ω t hσω ht hat
      have htEx := hle ω t hσω ht
      have hta : t ≠ a := hat.ne'
      have hsIn : sIn < t := lt_of_le_of_lt ha hat
      by_cases hbT : t = b ∧ b ∈ T
      · -- at a correction: the left limit `Hpre b`
        obtain ⟨rfl, hbT⟩ := hbT
        have hgp : gp t ω = gpre t ω := by simp [gp, hta, hbT]
        have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨a, hat⟩
        have hlim1 := hlim ω hW hω t hat le_rfl
        have heq : Hp t ω = Hpre t ω := tendsto_nhds_unique hlim1 (hpω t hbT)
        rw [hgp]
        refine hleft ω t (Hp t ω) (gpre t ω) hsIn hb hlim1 ?_ (hev ω t hat htEx)
        rw [heq]
        exact hgpre t hbT ω
      · have hor : t < b ∨ b ∉ T := by
          rcases ht.2.1.lt_or_eq with h | h
          · exact Or.inl h
          · exact Or.inr fun hb' => hbT ⟨h, hb'⟩
        have hgp : gp t ω = g t ω := by simp [gp, hta, hbT]
        have hH := hinc ω hω t ht.1 ht.2.1 hor
        rw [hgp]
        rcases htEx.lt_or_eq with h | h
        · rw [hH]
          exact hokLive ω t (ha.trans ht.1) (ht.2.1.trans hb) (hokEx ω t (NNReal.coe_le_coe.2 (ha.trans ht.1)) h)
        · -- at the exit: the left limit
          refine hleft ω t (Hp t ω) (g t ω) hsIn (ht.2.1.trans hb) (hlim ω hW hω t hat ht.2.1) ?_
            (hev ω t hat htEx)
          rw [hH]
          exact hg t ω
    · -- at `a`: the start, or the substitute
      subst hat
      have hHa : Hp a ω = Hs ω := by simp [Hp]
      rw [hHa]
      by_cases hω : ok ω a
      · have e1 : Hs ω = H' a ω := by simp [Hs, hω]
        have e2 : gp a ω = g a ω := by simp [gp, hω]
        rw [e1, e2]
        exact hokLive ω a ha (hab.le.trans hb) hω
      · have e1 : Hs ω = H' a ωo := by simp [Hs, hω]
        have e2 : gp a ω = g a ωo := by simp [gp, hω]
        rw [e1, e2]
        exact hokLive ωo a ha (hab.le.trans hb) hωo
  · filter_upwards [hσ] with ω hσω t ht hor hbt
    have hω : ok ω a := by
      rcases hor with h | h
      · exact hoka ω t hσω ht h
      · exact h
    refine ⟨hinc ω hω t ht.1 ht.2.1 hbt, ?_⟩
    rcases ht.1.lt_or_eq with hat | hat
    · have hbT : ¬ (t = b ∧ b ∈ T) := by
        rintro ⟨h1, h2⟩
        rcases hbt with h | h
        · exact h.ne h1
        · exact h h2
      simp [gp, hat.ne', hbT]
    · subst hat
      simp [gp, hω]
  · filter_upwards [hσ, hWc, hpre] with ω hσω hW hpω hlb hbT
    have hω := hoka ω b hσω hlb hab
    have : (𝓝[<] b).NeBot := nhdsLT_neBot_of_exists_lt ⟨a, hab⟩
    refine ⟨tendsto_nhds_unique (hlim ω hW hω b hab le_rfl) (hpω b hbT), ?_⟩
    simp [gp, hba, hbT]

end QD.Persist
