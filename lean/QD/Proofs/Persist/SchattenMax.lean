module

public import QD.Proofs.Persist.FourthChain
public import QD.Proofs.Persist.SchattenPiece


/-!
# Persistence: the larger of the two restricted Schatten norms across a window

Proposition 8.11, Definition 8.5 (the normalized Schatten test is
`max(‖P_{Λ'}Φ_k‖_{2q_pol}, ‖Φ_k P_{Λ'}‖_{2q_pol})² / (𝖿h²)²`), §8.2 ((P3) bounds the jumps of this normalized test) and
the proof of Proposition 8.11 (Step 2). The comparison (8.32) is applied to the larger of the two sides: on each piece, the
event for the
maximum lies in the union of the events of `QD.Persist.schatten_piece` for the two sides, and `QD.Persist.chain_window` chains
the maximum across the corrections with the jumps of the maximum, which are those bounded by (P3).
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Matrix NNReal ENNReal

namespace QD.Persist

open QD.Lib.BranchRegularity

/-- **The larger of two Schatten tests across the pieces of a window.** -/
theorem schatten_max_window (hS2 : QD.M2Schatten.Stmt) (hM2 : QD.M2Ito.Stmt) (hIto : QD.ItoFormula.Stmt)
    (hMax : QD.M2Maximal.Stmt) (hEx : QD.ItoIntegralExists.Stmt) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {cstar a₀ b₀ : ℝ} {n : ℕ} {c : Cond} {E η : ℝ} {cont : Bool}
      {L R ε₂ δ J s₀ : ℝ} {sIn sFin : ℝ≥0} {qpol qstar qmaxIn : ℕ} {Cd : ℝ} {further : List (ℕ × ℝ)} {T : Finset ℝ≥0}
      {qmax : ℝ≥0 → ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
      {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} {H₀ : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₀ : Ω → Λ → ℂ}
      {H' Hpre : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g gpre : ℝ≥0 → Ω → Λ → ℂ},
    Setup cstar a₀ b₀ n c E η cont L R ε₂ δ J s₀ sIn sFin qpol qstar qmaxIn Cd further T qmax P ℱ W H₀ g₀ H' Hpre g
      gpre →
    ∀ {s₁ w : ℝ≥0}, sIn ≤ s₁ → s₁ < w → w ≤ sFin →
    ∀ (q : ℕ), 1 ≤ q → ∀ (k : Fin 3 → ℕ) (Pl Pr : Bool → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (adj : Bool),
    Measurable[ℱ sIn] g₀ →
    ∀ {A : Set Ω}, MeasurableSet[ℱ sIn] A →
    ∀ {ξ r B Bv v : ℝ → ℝ} {cf K V x : ℝ}, 0 ≤ cf → 0 ≤ K → 0 < V → 0 < x → 16 * V ≤ x ^ 2 →
    let S := walkMatrix c Λ
    let z : ℂ := ⟨E, η⟩
    let hf : ℝ → ℝ := fun t => heightLength (1 - t) η
    let G : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => shiftedResolvent (H' t ω) S t z (g t ω)
    let Gpre : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => shiftedResolvent (Hpre t ω) S t z (gpre t ω)
    let ok : Ω → ℝ → Prop := fun ω t => okAt cont n L R ε₂ η (if 0 < η then scStieltjes z else mscBoundary E) z S J
      sIn sFin qpol qstar Cd further qmax (g₀ ω) (shiftedResolvent (H₀ ω) S s₀ z (g₀ ω)) (fun t => H' t ω)
      (fun t => g t ω) t
    let Φ : Bool → (Λ → ℂ) → ((Λ × Fin M) → (Λ × Fin M) → ℂ) → ℝ := fun i g Z =>
      schattenNorm (2 * q) (Pl i * M4.weightedDisplaced S g (fun _ => 1) k (Matrix.of Z) * Pr i) ^ 2
    let Bn : Bool → (Λ → ℂ) → ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → CubeDirection Λ M →
        Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun i g s G ι =>
      Pl i * M4.weightedDisplaced S g (fun _ => 1) k
        (if adj then (resolventNoise S s G ι)ᴴ else resolventNoise S s G ι) * Pr i
    let X : Bool → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Ω → ℝ := fun i G ω =>
      Φ i (g₀ ω) (Matrix.of.symm (if adj then Gᴴ else G))
    let Y : ℝ≥0 → Ω → ℝ := fun t ω => max (X false (G t ω) ω / ξ t) (X true (G t ω) ω / ξ t)
    let Ypre : ℝ≥0 → Ω → ℝ := fun t ω => max (X false (Gpre t ω) ω / ξ t) (X true (Gpre t ω) ω / ξ t)
    let Tw := T.filter fun u => s₁ < u ∧ u ≤ w
    (∀ u : ℝ≥0, s₁ ≤ u → u ≤ w → 0 < ξ u) → (∀ u u' : ℝ≥0, s₁ ≤ u → u ≤ u' → u' ≤ w → ξ u ≤ ξ u') →
    -- Lemma 8.18 where the bounds hold, for both sides
    (∀ (i : Bool) ω (t : ℝ≥0), s₁ ≤ t → t < w → ok ω t →
      (∀ u, (s₁ : ℝ) ≤ u → u ≤ w → 0 < ξ u) ∧
      (∀ t₁ t₂, (s₁ : ℝ) ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ w → ∫ u in t₁..t₂, r u ≤ Real.log (ξ t₂) - Real.log (ξ t₁)) ∧
      fderiv ℝ (Φ i (g₀ ω)) (Matrix.of.symm (if adj then (G t ω)ᴴ else G t ω))
          (Matrix.of.symm (if adj then (resolventDrift S t (G t ω))ᴴ else resolventDrift S t (G t ω))) +
          C * q * max (schattenNorm q (∑ ι, (Bn i (g₀ ω) t (G t ω) ι)ᴴ * Bn i (g₀ ω) t (G t ω) ι))
            (schattenNorm q (∑ ι, Bn i (g₀ ω) t (G t ω) ι * (Bn i (g₀ ω) t (G t ω) ι)ᴴ)) ≤ B t * ξ t ∧
      ∑ ι, fderiv ℝ (Φ i (g₀ ω)) (Matrix.of.symm (if adj then (G t ω)ᴴ else G t ω))
          (Matrix.of.symm (if adj then (resolventNoise S t (G t ω) ι)ᴴ else resolventNoise S t (G t ω) ι)) ^ 2 ≤
        Bv t * ξ t ^ 2) →
    (∀ u ∈ Icc (s₁ : ℝ) w, 0 ≤ r u) → ContinuousOn r (Icc (s₁ : ℝ) w) →
    (∀ u, (s₁ : ℝ) ≤ u → u ≤ w → B u ≤ cf * r u + K * hf u ^ 2) →
    (∀ u, (s₁ : ℝ) ≤ u → u ≤ w → hf u ≤ n → Bv u ≤ v u) →
    IntervalIntegrable v volume s₁ w → (∀ s ∈ Icc (s₁ : ℝ) w, 0 ≤ v s) → ∫ s in (s₁ : ℝ)..w, v s ≤ V →
    P (A ∩ {ω | ∃ t : ℝ≥0, s₁ ≤ t ∧ t ≤ w ∧ (t : ℝ) ≤ M4.exitTime sIn sFin (ok ω) ∧
        ξ s₁ / ξ t * Y s₁ ω + cf * (1 - ξ s₁ / ξ t) + (K * (∫ s in (s₁ : ℝ)..t, hf s ^ 2) +
          2 * x * (Tw.card + 1) + ∑ u ∈ Tw with u ≤ t, |Y u ω - Ypre u ω|) < Y t ω}) ≤
      ((Tw.card + 1 : ℕ) : ℝ≥0∞) * (2 * ENNReal.ofReal (2 * Real.exp (-(x ^ 2 / (16 * V))))) * P A := by
  obtain ⟨C, hC, hpiece⟩ := schatten_piece hS2 hM2 hIto hMax hEx
  refine ⟨C, hC, ?_⟩
  intro Λ M cstar a₀ b₀ n c E η cont L R ε₂ δ J s₀ sIn sFin qpol qstar qmaxIn Cd further T qmax Ω mΩ P ℱ W H₀ g₀ H'
    Hpre g gpre hS s₁ w hs₁ hw hwF q hq k Pl Pr adj hg₀m A hA ξ r B Bv v cf K V x hcf hK0 hV0 hx0 hx S z hf G Gpre ok
    Φ Bn X Y Ypre Tw hξ0 hξ hF hr0 hr hK hBv hvi hv0 hV
  have hsw : (s₁ : ℝ) ≤ w := NNReal.coe_le_coe.2 hw.le
  have hwF' : (w : ℝ) ≤ sFin := NNReal.coe_le_coe.2 hwF
  refine chain_window (P := P) hw T (Y := Y) (Ypre := Ypre) hξ0 hξ (hS.intervalIntegrable_hsq hsw hwF')
    (cf := cf) hK0 hx0.le (τ := fun ω => M4.exitTime sIn sFin (ok ω)) (A := A)
    (ε := 2 * ENNReal.ofReal (2 * Real.exp (-(x ^ 2 / (16 * V))))) (fun a b ha hab hb hT => ?_)
  have ha' : (s₁ : ℝ) ≤ a := NNReal.coe_le_coe.2 ha
  have hb' : (b : ℝ) ≤ w := NNReal.coe_le_coe.2 hb
  have hab' : (a : ℝ) ≤ b := NNReal.coe_le_coe.2 hab.le
  have hIa : sIn ≤ a := hs₁.trans ha
  have hm : ℱ sIn ≤ ℱ.rightCont a := (ℱ.mono hIa).trans (ℱ.le_rightCont a)
  have hA' : MeasurableSet[ℱ.rightCont a] A := hm _ hA
  have hsub : Icc (a : ℝ) b ⊆ Icc (s₁ : ℝ) w := Icc_subset_Icc ha' hb'
  have hvi' : IntervalIntegrable v volume a b :=
    hvi.mono_set (by rw [uIcc_of_le hab', uIcc_of_le hsw]; exact hsub)
  have hv0' : ∀ s ∈ Icc (a : ℝ) b, 0 ≤ v s := fun s hs => hv0 s (hsub hs)
  have hV' : ∫ s in (a : ℝ)..b, v s ≤ V := by
    refine le_trans ?_ hV
    refine intervalIntegral.integral_mono_interval ha' hab' hb' ?_ hvi
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with s hs
    exact hv0 s ⟨hs.1.le, hs.2⟩
  have hside := fun i : Bool => hpiece hS hIa hab (hb.trans hwF) hT q hq k (Pl i) (Pr i) adj (hg₀m.mono hm le_rfl) hA'
    hcf hK0 hV0 hx0 hx
    (fun ω t h1 h2 hok => by
      obtain ⟨p1, p2, p3, p4⟩ := hF i ω t (ha.trans h1) (lt_of_lt_of_le h2 hb) hok
      exact ⟨fun u hu1 hu2 => p1 u (ha'.trans hu1) (hu2.trans hb'),
        fun t₁ t₂ k1 k12 k2 => p2 t₁ t₂ (ha'.trans k1) k12 (k2.trans hb'), p3, p4⟩)
    (fun s hs => hr0 s (hsub hs)) (hr.mono hsub)
    (fun u hu1 hu2 => hK u (ha'.trans hu1) (hu2.trans hb')) (fun u hu1 hu2 => hBv u (ha'.trans hu1) (hu2.trans hb'))
    hvi' hv0' hV'
  have hU := (measure_union_le _ _).trans (add_le_add (hside false) (hside true))
  refine le_trans (measure_mono ?_) (hU.trans (le_of_eq ?_))
  swap
  · ring
  rintro ω ⟨hωA, t, h1, h2, h3, hbad⟩
  have hξa : 0 < ξ a := hξ0 a ha (hab.le.trans hb)
  have hξt : 0 < ξ t := hξ0 t (ha.trans h1.le) (h2.trans hb)
  have hρ : 0 ≤ ξ a / ξ t := (div_pos hξa hξt).le
  -- the side that attains the maximum at `t`
  have key : ∀ i : Bool, (if t = b ∧ b ∈ T then Ypre b ω else Y t ω) =
      (if t = b ∧ b ∈ T then X i (Gpre b ω) ω / ξ b else X i (G t ω) ω / ξ t) →
      ω ∈ A ∩ {ω | ∃ t : ℝ≥0, a < t ∧ t ≤ b ∧ (t : ℝ) ≤ M4.exitTime sIn sFin (ok ω) ∧
        ξ a / ξ t * (X i (G a ω) ω / ξ a) + cf * (1 - ξ a / ξ t) + K * (∫ s in (a : ℝ)..t, hf s ^ 2) + 2 * x <
          X i ((fun t ω => by
            classical exact if t = b ∧ b ∈ T then shiftedResolvent (Hpre b ω) S b z (gpre b ω) else G t ω) t ω) ω /
            ξ t} := by
    intro i hi
    refine ⟨hωA, t, h1, h2, h3, ?_⟩
    have hle : ξ a / ξ t * (X i (G a ω) ω / ξ a) ≤ ξ a / ξ t * Y a ω :=
      mul_le_mul_of_nonneg_left (by cases i <;> simp [Y]) hρ
    by_cases hc : t = b ∧ b ∈ T
    · simp only [hc, and_self, ↓reduceIte] at hi hbad ⊢
      obtain ⟨rfl, -⟩ := hc
      rw [hi] at hbad
      linarith
    · simp only [hc, ↓reduceIte] at hi hbad ⊢
      rw [hi] at hbad
      linarith
  by_cases hc : t = b ∧ b ∈ T
  · rcases le_total (X false (Gpre b ω) ω / ξ t) (X true (Gpre b ω) ω / ξ t) with hlt | hlt
    · right
      refine key true ?_
      simp only [hc, and_self, ↓reduceIte, Ypre]
      obtain ⟨rfl, -⟩ := hc
      exact max_eq_right hlt
    · left
      refine key false ?_
      simp only [hc, and_self, ↓reduceIte, Ypre]
      obtain ⟨rfl, -⟩ := hc
      exact max_eq_left hlt
  · rcases le_total (X false (G t ω) ω / ξ t) (X true (G t ω) ω / ξ t) with hlt | hlt
    · right
      refine key true ?_
      simp only [hc, ↓reduceIte, Y]
      exact max_eq_right hlt
    · left
      refine key false ?_
      simp only [hc, ↓reduceIte, Y]
      exact max_eq_left hlt

end QD.Persist
