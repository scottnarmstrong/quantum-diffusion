module

public import QD.Statements.M4.Schatten
public import QD.Proofs.Persist.SchattenGood
public import QD.Proofs.Persist.RangeOne
public import QD.Proofs.Persist.Part2Ok

/-!
# Persistence, part 3 (Schatten): Lemma 8.18 in the setting of the parts

Proposition 8.11 (Step 1). `QD.Persist.schatten_at`: Lemma 8.18 with the forcing constant
`C_F = C` given first (that of Lemma 6.7, from `QD.Persist.schatten_max_window`), its hypotheses read off those of
`QD.Persist.PartsBound` at a time with `ok` (`q_pol = 10⁹` for the continuation), its bounds multiplied out by `Ξ > 0`, the side
`left` of the lemma being the side `!i` of `sideL`/`sideR`, in the form of the hypothesis of `schatten_max_window`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal

namespace QD.Persist

open QD.Lib.BranchRegularity

/-- The conclusion of `QD.Persist.schatten_at` after its constants. -/
@[expose] def SchattenAtBound (cstar a b ε₂₀ C : ℝ) (Cq : ℕ → ℝ) (CS Cw : ℝ) (qpol qstar : ℕ) (Cd : ℝ)
    (further : List (ℕ × ℝ)) (L₀ : ℝ) : Prop :=
    ∀ ν₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → ∀ ε₂ : ℝ, 0 < ε₂ → ε₂ ≤ ε₂₀ →
    ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)) (c : Cond) (M : ℕ), 1 ≤ M →
    ∀ (E η s₀ : ℝ) (sIn sFin : ℝ≥0) (cont : Bool) (J : ℝ) (T : Finset ℝ≥0) (qmax : ℝ≥0 → ℕ) (qmaxIn : ℕ),
    ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : LatticeDirection M → ℝ≥0 → Ω → ℝ) (H₀ : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g₀ : Ω → Λ → ℂ)
      (H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : ℝ≥0 → Ω → Λ → ℂ),
    let S := walkMatrix c Λ
    let z : ℂ := ⟨E, η⟩
    let R := M3.lengthR L ν₀
    let m : ℂ := if 0 < η then scStieltjes z else mscBoundary E
    let hf : ℝ → ℝ := fun u => heightLength (1 - u) η
    let htf : ℝ → ℝ := fun u => if cont then hf u else heightLength (1 - u) 0
    let hdf : ℝ → ℝ := fun u => M3.familyLength Cd M3.baseLengthExp J (hf u) (hf (timeOf J))
    let ff : ℝ → ℝ := fun u => if cont then M4.fCont (hf u) else M4.fJump L
    let q : ℕ := if cont then 10 ^ 9 else qpol
    M4.IsOrbitalSetting P ℱ c cstar n W (Set.Icc a b) ν₀ L z s₀ sIn sFin H₀ g₀ H' T →
    (cont = true → (∀ ω, M4.ContinuationSystem J L R sIn T (H' sIn ω) qstar Cd further) ∧ 100 ≤ Cd) →
    (cont = false → M4.JumpSystem (Λ := Λ) (M := M) ν₀ sFin L qpol qstar T qmax qmaxIn) →
    (cont = true → ∀ ω, M4.PersistP1 η J Cd Cw n S (g₀ ω)) →
    ∀ F : Option (ℕ × ℝ), (F = none ∨ (cont = true ∧ ∃ F' ∈ further, F = some F')) →
    ∀ k : Fin 3 → ℕ, (cont = true → multiIndexAbs k = famOrd qstar F) →
    ∀ ω (t : ℝ≥0), sIn ≤ t → t ≤ sFin →
    okAt cont n L R ε₂ η m z S J sIn sFin qpol qstar Cd further qmax (g₀ ω) (shiftedResolvent (H₀ ω) S s₀ z (g₀ ω))
      (fun t => H' t ω) (fun t => g t ω) t →
    (cont = false → qstar ≤ multiIndexAbs k ∧ multiIndexAbs k ≤ qmax t) →
    ∀ (adj : Bool) (Λ' : Finset (Fin 3 → ℤ)),
    (if cont then M4.IsContinuationBox Λ n (M4.doublingStart (hf sIn) (hf sFin) (hf t)) Λ' else Λ' = Λ) →
    ∀ i : Bool,
    let G := shiftedResolvent (H' t ω) S t z (g t ω)
    let Φ : ((Λ × Fin M) → (Λ × Fin M) → ℂ) → ℝ := fun Z =>
      schattenNorm (2 * q) (sideL M Λ' i * M4.weightedDisplaced S (g₀ ω) (fun _ => 1) k (Matrix.of Z) * sideR M Λ' i) ^ 2
    let Bn : CubeDirection Λ M → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ι =>
      sideL M Λ' i * M4.weightedDisplaced S (g₀ ω) (fun _ => 1) k
        (if adj then (resolventNoise S t G ι)ᴴ else resolventNoise S t G ι) * sideR M Λ' i
    let Ξ : ℝ → ℝ := fun u => famGamma cont L J Cd η qstar F u (multiIndexAbs k) ^ 2 * ff u ^ 2 * hf u ^ 4
    let υ := if cont then M4.upsilonCont R (hdf t) (hf t) else M4.upsilonJump L
    (∀ u, (sIn : ℝ) ≤ u → u ≤ sFin → 0 < Ξ u) ∧
      (∀ t₁ t₂, (sIn : ℝ) ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ sFin →
        IntervalIntegrable (fun u => 3 / 4 * (multiIndexAbs k : ℝ) * htf u ^ 2) volume t₁ t₂ ∧
        ∫ u in t₁..t₂, 3 / 4 * (multiIndexAbs k : ℝ) * htf u ^ 2 ≤ Real.log (Ξ t₂) - Real.log (Ξ t₁)) ∧
      fderiv ℝ Φ (Matrix.of.symm (if adj then Gᴴ else G))
          (Matrix.of.symm (if adj then (resolventDrift S t G)ᴴ else resolventDrift S t G)) +
          C * q * max (schattenNorm q (∑ ι, (Bn ι)ᴴ * Bn ι)) (schattenNorm q (∑ ι, Bn ι * (Bn ι)ᴴ)) ≤
        (CS * q * htf t ^ 2 + Cq (famOrd qstar F) * R ^ 201 * υ * ff t ^ (105 / 100 : ℝ) * hf t ^ 2) * Ξ t ∧
      ∑ ι, fderiv ℝ Φ (Matrix.of.symm (if adj then Gᴴ else G))
          (Matrix.of.symm (if adj then (resolventNoise S t G ι)ᴴ else resolventNoise S t G ι)) ^ 2 ≤
        (Cq (famOrd qstar F) * (M : ℝ)⁻¹ * R ^ 6 * ff t ^ (-(8 / 10 : ℝ)) * hf t ^ 2) * Ξ t ^ 2

/-- `a / Ξ ≤ X` gives `a ≤ X Ξ`. -/
lemma le_mul_of_div_le' {a X Ξ : ℝ} (hΞ : 0 < Ξ) (h : a / Ξ ≤ X) : a ≤ X * Ξ := (div_le_iff₀ hΞ).1 h

/-- **Lemma 8.18 in the setting of the parts.** -/
theorem schatten_at (hsch : QD.Schatten.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) {a b : ℝ}
    (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) {C : ℝ} (hC : 0 < C) :
    ∃ (ε₂₀ : ℝ) (Cq : ℕ → ℝ), 0 < ε₂₀ ∧ (∀ q, 0 < Cq q) ∧ ∀ Cw : ℝ, 1 ≤ Cw → ∃ CS : ℝ, 0 < CS ∧
    ∀ (qpol qstar : ℕ) (Cd : ℝ) (further : List (ℕ × ℝ)),
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧ SchattenAtBound cstar a b ε₂₀ C Cq CS Cw qpol qstar Cd further L₀ := by
  obtain ⟨-, ε₂₀, Cq, -, hε, hCq, hF⟩ := hsch cstar hc0 hc1 a b ha hab hb
  refine ⟨ε₂₀, Cq, hε, hCq, fun Cw hCw => ?_⟩
  obtain ⟨CS, hCS, hF'⟩ := hF C hC Cw hCw
  refine ⟨CS, hCS, fun qpol qstar Cd further => ?_⟩
  obtain ⟨L₁, hL₁, h1⟩ := hF' qpol qstar Cd (further.map Prod.fst) (further.map Prod.snd)
  obtain ⟨L₂, hL₂, h2⟩ := hF' (10 ^ 9) qstar Cd (further.map Prod.fst) (further.map Prod.snd)
  have hzip := zip_map_fst_snd further
  have hlen : (further.map Prod.snd).length = (further.map Prod.fst).length := by simp
  refine ⟨max L₁ L₂, hL₁.trans (le_max_left _ _), fun ν₀ L hL ε₂ hε2 hε2' n Λ c M hM E η s₀ sIn sFin cont J T qmax
    qmaxIn Ω mΩ P ℱ W H₀ g₀ H' g => ?_⟩
  intro S z R m hf htf hdf ff q hset hcs hjs hP1 F hFam k hk1 ω t ht1 ht2 hok hk2 adj Λ' hΛ' i G Φ Bn Ξ υ
  obtain ⟨⟨-, -, hc, hdeg⟩, hcube, -, hpar, -, hH₀, hpath⟩ := hset
  obtain ⟨hE, hη, hη1, hs1, hs2, hs3, hs4, hs5, -, hν0, hν⟩ := hpar
  have hH' : (H' t ω).IsHermitian := ((hpath.2.1 t ht1 ht2).2 ω)
  simp only [okAt, Real.toNNReal_coe] at hok
  obtain ⟨hbr, hbasic, hoff, hcore, hmom, hjw, htests⟩ := hok
  have ht1' : (sIn : ℝ) ≤ t := ht1
  have ht2' : (t : ℝ) ≤ sFin := ht2
  cases cont
  · obtain ⟨j1, j2, j3, j4, j5, j6, j7⟩ := hjs rfl
    have hF' : F = none := by
      rcases hFam with h | ⟨h, -⟩
      · exact h
      · exact absurd h (by decide)
    subst hF'
    have hΛ'' : Λ' ∈ ({Λ} : Set (Finset (Fin 3 → ℤ))) := by simpa using hΛ'
    obtain ⟨-, hpos, hrate, hdr, hbk⟩ := h1 ν₀ hν0 hν L ((le_max_left _ _).trans hL) n Λ hcube c hc hdeg M hM E η hE
      hη hη1 s₀ sIn sFin t hs1 hs2 hs3 hs4 hs5 ht1' ht2' (H₀ ω) (H' t ω) (g₀ ω) (g t ω) (hH₀ ω).1 hH' (hH₀ ω).2 hbr
      false J (qmax t) hlen (fun h => absurd h (by decide))
      (fun _ => ⟨j1, j2, j3, j4, j5, qstar_le_qmax j6 j7 t⟩) ε₂ hε2 hε2' (fun h => absurd h (by decide))
      ⟨hbasic, hoff⟩ hcore (fun h => absurd h (by decide)) hjw htests none (Or.inl rfl) k (hk2 rfl) adj Λ' hΛ'' (!i)
    have hΞ := hpos t ht1' ht2'
    refine ⟨hpos, hrate, ?_, ?_⟩
    · cases i
      · exact le_mul_of_div_le' hΞ hdr
      · exact le_mul_of_div_le' hΞ hdr
    · cases i
      · exact (div_le_iff₀ (pow_pos hΞ 2)).1 hbk
      · exact (div_le_iff₀ (pow_pos hΞ 2)).1 hbk
  · obtain ⟨hsys, c9⟩ := hcs rfl
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := hsys ω
    have hrel : ∀ s t, sIn ≤ s → s ≤ t → t ≤ sFin → (∀ u ∈ (∅ : Finset ℝ≥0), ¬ (s < u ∧ u ≤ t)) → ∀ ω,
        H' t ω - hermitianBM S W t ω = H' s ω - hermitianBM S W s ω := fun s t h1 h2 h3 _ =>
      hpath.2.2 s t h1 h2 h3 (by rw [c4]; exact fun u hu => absurd hu (Finset.notMem_empty u))
    have htests' : M4.ContinuationTests 1 S (g₀ ω) (shiftedResolvent (H₀ ω) S s₀ z (g₀ ω))
        (shiftedResolvent (H' t ω) S t z (g t ω)) n J η t sIn sFin qstar Cd
        ((further.map Prod.fst).zip (further.map Prod.snd)) := by
      rw [hzip]; exact htests
    have hFam' : F = none ∨ (true = true ∧ ∃ F' ∈ (further.map Prod.fst).zip (further.map Prod.snd), F = some F') := by
      rw [hzip]; exact hFam
    have hΛ'' : Λ' ∈ {Λ' | M4.IsContinuationBox Λ n (M4.doublingStart (hf sIn) (hf sFin) (hf t)) Λ'} := hΛ'
    obtain ⟨-, hpos, hrate, hdr, hbk⟩ := h2 ν₀ hν0 hν L ((le_max_right _ _).trans hL) n Λ hcube c hc hdeg M hM E η hE
      hη hη1 s₀ sIn sFin t hs1 hs2 hs3 hs4 hs5 ht1' ht2' (H₀ ω) (H' t ω) (g₀ ω) (g t ω) (hH₀ ω).1 hH' (hH₀ ω).2 hbr
      true J (qmax t) hlen (fun _ => ⟨c1, c2, c3, rfl, isRangeOne_input_path hrel ht1 ht2 ω c5, c6, c7,
        by rw [hzip]; exact c8⟩) (fun h => absurd h (by decide)) ε₂ hε2 hε2' (fun _ => ⟨hP1 rfl ω, c9⟩)
      ⟨hbasic, hoff⟩ hcore hmom (fun h => absurd h (by decide)) htests' F hFam' k (hk1 rfl) adj Λ' hΛ'' (!i)
    have hΞ := hpos t ht1' ht2'
    refine ⟨?_, ?_, ?_, ?_⟩
    · rcases F with _ | F' <;> exact hpos
    · rcases F with _ | F' <;> exact hrate
    · cases i <;> rcases F with _ | F' <;> exact le_mul_of_div_le' hΞ hdr
    · cases i <;> rcases F with _ | F' <;> exact (div_le_iff₀ (pow_pos hΞ 2)).1 hbk

end QD.Persist
