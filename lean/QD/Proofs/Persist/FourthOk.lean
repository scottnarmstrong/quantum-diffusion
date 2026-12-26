module

public import QD.Statements.M4.Fourth
public import QD.Lib.BranchRegularity.OkRight
public import QD.Proofs.Persist.TestIto

/-!
# Persistence: Lemma 8.17 at a time at which the bounds hold

Proposition 8.11 (Step 1: "By Lemma 8.17-Lemma 8.20, the drift of every normalized test
satisfies ..."). At a time `t ∈ [s_in, s_fin]` at which `ok` of the statement holds (`QD.Lib.BranchRegularity.okAt`), the
hypotheses of Lemma 8.17 hold (with `q_pol = 10⁹` for the continuation, the further families split into orders and constants, and
the multi-index `q_* e₀`, the fourth-power test not depending on it), so its drift and bracket bounds hold, multiplied out by the
normalization `Ξ(t) > 0`, in the form of the drift and bracket hypotheses of `QD.Persist.piece_inst`.
-/

public section

open MeasureTheory
open scoped Matrix NNReal

namespace QD.Persist

open QD.Lib.BranchRegularity

/-- The multi-index `q e₀`, of order `q`. -/
lemma multiIndexAbs_single (q : ℕ) : multiIndexAbs (Pi.single 0 q : Fin 3 → ℕ) = q := by
  simp [multiIndexAbs]

lemma zip_map_fst_snd {α β : Type*} (l : List (α × β)) : (l.map Prod.fst).zip (l.map Prod.snd) = l := by
  induction l with
  | nil => rfl
  | cons p l ih => simp [ih]

/-- **Lemma 8.17 where the bounds hold.** -/
theorem fourth_ok (hfour : QD.Fourth.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) {a b : ℝ}
    (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) :
    ∃ C ε₂₀ : ℝ, 0 < C ∧ 0 < ε₂₀ ∧ ∀ Cw : ℝ, 1 ≤ Cw → ∀ (qpol qstar : ℕ) (Cd : ℝ) (further : List (ℕ × ℝ)),
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧ ∀ ν₀ : ℝ, 0 < ν₀ → ν₀ ≤ 1 / 10 ^ 16 → ∀ L : ℝ, L₀ ≤ L → ∀ ε₂ : ℝ, 0 < ε₂ → ε₂ ≤ ε₂₀ →
    ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) → ∀ M : ℕ, 1 ≤ M →
    ∀ E η : ℝ, E ∈ Set.Icc a b → 0 ≤ η → η ≤ 1 →
    ∀ (s₀ : ℝ) (sIn sFin : ℝ≥0) (cont : Bool) (J : ℝ) (qmax : ℝ≥0 → ℕ) (H₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
      (g₀ : Λ → ℂ) (H' : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : ℝ≥0 → Λ → ℂ) (t : ℝ≥0),
    let S := walkMatrix c Λ
    let z : ℂ := ⟨E, η⟩
    let R := M3.lengthR L ν₀
    let m : ℂ := if 0 < η then scStieltjes z else mscBoundary E
    let G₀ := shiftedResolvent H₀ S s₀ z g₀
    let G := shiftedResolvent (H' t) S t z (g t)
    let hf : ℝ → ℝ := fun u => heightLength (1 - u) η
    let hdf : ℝ → ℝ := fun u => M3.familyLength Cd M3.baseLengthExp J (hf u) (hf (timeOf J))
    let υ := if cont then M4.upsilonCont R (hdf t) (hf t) else M4.upsilonJump L
    1 / 2 ≤ s₀ → s₀ ≤ sIn → sIn < sFin → (sFin : ℝ) ≤ 1 → (η = 0 → (sFin : ℝ) < 1) → sIn ≤ t → t ≤ sFin →
    H₀.IsHermitian → (H' t).IsHermitian → M4.IsStabilityBranch H₀ S s₀ z g₀ →
    (cont = true → L = J ∧ timeOf J ≤ sIn ∧ (M : ℝ) ≤ R ∧ IsRangeOne (H' t) ∧ 1 ≤ qstar ∧ 1 ≤ Cd ∧
      (∀ F ∈ further, qstar ≤ F.1 ∧ Cd ≤ F.2) ∧ M4.PersistP1 η J Cd Cw n S g₀ ∧ 100 ≤ Cd) →
    (cont = false → ν₀ = 1 / 10 ^ 16 ∧ (sFin : ℝ) < 1 ∧ 1 ≤ qpol ∧
      ((M : ℝ) * Λ.card) ^ (1 / (2 * (qpol : ℝ))) ≤ L ^ (5 / 10 ^ 6 : ℝ) ∧ 1 ≤ qstar ∧ qstar ≤ qmax t) →
    okAt cont n L R ε₂ η m z S J sIn sFin qpol qstar Cd further qmax g₀ G₀ H' g t →
    ∀ (adj : Bool) (x₀ : Λ) (ψ : Fin M → ℂ), M3.IsUnitVec ψ →
    let Ξ : ℝ → ℝ := fun u => if cont then M4.wCont (hdf u) (M4.testU G₀ x₀ ψ) else M4.wJump L (hf u)
    let Φ : ((Λ × Fin M) → (Λ × Fin M) → ℂ) → ℝ := fun Z => ∑ x, M3.columnWeight (Matrix.of Z) x₀ ψ x ^ 2
    (∀ u, (sIn : ℝ) ≤ u → u ≤ sFin → 0 < Ξ u) ∧
      (∀ t₁ t₂, (sIn : ℝ) ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ sFin →
        IntervalIntegrable (fun u => 3 / 8 * hf u ^ 2) volume t₁ t₂ ∧
        ∫ u in t₁..t₂, 3 / 8 * hf u ^ 2 ≤ Real.log (Ξ t₂) - Real.log (Ξ t₁)) ∧
      fderiv ℝ Φ (oriL adj G) (oriL adj (resolventDrift S t G)) +
          (1 / 2 : ℝ) * ∑ ι, fderiv ℝ (fderiv ℝ Φ) (oriL adj G)
            (oriL adj (resolventNoise S t G ι)) (oriL adj (resolventNoise S t G ι)) ≤
        (C * ε₂ * hf t ^ 2 + (if cont then C * (1 + Cw) * (hdf t / hf t) ^ (-(2 / 5 : ℝ)) * hf t ^ 2 else 0) +
          C * R ^ 155 * υ ^ (1 / 2 : ℝ) * hf t ^ 2) * Ξ t ∧
      ∑ ι, fderiv ℝ Φ (oriL adj G) (oriL adj (resolventNoise S t G ι)) ^ 2 ≤
        (C * R * (M : ℝ)⁻¹ * υ ^ (1 / 2 : ℝ) * hf t ^ 2) * Ξ t ^ 2 := by
  obtain ⟨C, ε₂₀, Cq, hC, hε, -, hF⟩ := hfour cstar hc0 hc1 a b ha hab hb
  refine ⟨C, ε₂₀, hC, hε, fun Cw hCw qpol qstar Cd further => ?_⟩
  obtain ⟨L₁, hL₁, h1⟩ := hF Cw hCw qpol qstar Cd (further.map Prod.fst) (further.map Prod.snd)
  obtain ⟨L₂, hL₂, h2⟩ := hF Cw hCw (10 ^ 9) qstar Cd (further.map Prod.fst) (further.map Prod.snd)
  have hzip := zip_map_fst_snd further
  have hlen : (further.map Prod.snd).length = (further.map Prod.fst).length := by simp
  refine ⟨max L₁ L₂, hL₁.trans (le_max_left _ _), fun ν₀ hν hν' L hL ε₂ hε2 hε2' n Λ hcube c hc hdeg M hM E η hE hη
    hη1 s₀ sIn sFin cont J qmax H₀ g₀ H' g t => ?_⟩
  intro S z R m G₀ G hf hdf υ hs1 hs2 hs3 hs4 hs5 ht1 ht2 hH₀ hH' hg₀ hcont hjump hok adj x₀ ψ hψ Ξ Φ
  simp only [okAt, Real.toNNReal_coe] at hok
  simp only [oriL_apply]
  obtain ⟨hbr, hbasic, hoff, hcore, hmom, hjw, htests⟩ := hok
  have hsIF : (sIn : ℝ) < sFin := hs3
  have ht1' : (sIn : ℝ) ≤ t := ht1
  have ht2' : (t : ℝ) ≤ sFin := ht2
  cases cont
  · obtain ⟨j1, j2, j3, j4, j5, j6⟩ := hjump rfl
    obtain ⟨-, hpos, hrate, hdr, hbk⟩ := h1 ν₀ hν hν' L ((le_max_left _ _).trans hL) n Λ hcube c hc hdeg M hM E η hE hη
      hη1 s₀ sIn sFin t hs1 hs2 hsIF hs4 hs5 ht1' ht2' H₀ (H' t) g₀ (g t) hH₀ hH' hg₀ hbr false J (qmax t) hlen
      (fun h => absurd h (by decide)) (fun _ => ⟨j1, j2, j3, j4, j5, j6⟩) ε₂ hε2 hε2'
      (fun h => absurd h (by decide)) ⟨hbasic, hoff⟩ hcore (fun h => absurd h (by decide)) hjw
      htests none (Or.inl rfl) (Pi.single 0 qstar) ⟨(multiIndexAbs_single qstar).ge, (multiIndexAbs_single qstar).le.trans j6⟩
      adj x₀ ψ hψ
    have hΞ := hpos t ht1' ht2'
    exact ⟨hpos, hrate, (div_le_iff₀ hΞ).1 hdr, (div_le_iff₀ (pow_pos hΞ 2)).1 hbk⟩
  · obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := hcont rfl
    have htests' : M4.ContinuationTests 1 S g₀ G₀ G n J η t sIn sFin qstar Cd
        ((further.map Prod.fst).zip (further.map Prod.snd)) := by
      rw [hzip]; exact htests
    obtain ⟨-, hpos, hrate, hdr, hbk⟩ := h2 ν₀ hν hν' L ((le_max_right _ _).trans hL) n Λ hcube c hc hdeg M hM E η hE hη
      hη1 s₀ sIn sFin t hs1 hs2 hsIF hs4 hs5 ht1' ht2' H₀ (H' t) g₀ (g t) hH₀ hH' hg₀ hbr true J (qmax t) hlen
      (fun _ => ⟨c1, c2, c3, rfl, c4, c5, c6, by rw [hzip]; exact c7⟩) (fun h => absurd h (by decide)) ε₂ hε2
      hε2' (fun _ => ⟨c8, c9⟩) ⟨hbasic, hoff⟩ hcore hmom (fun h => absurd h (by decide)) htests' none (Or.inl rfl)
      (Pi.single 0 qstar) (multiIndexAbs_single qstar) adj x₀ ψ hψ
    have hΞ := hpos t ht1' ht2'
    exact ⟨hpos, hrate, (div_le_iff₀ hΞ).1 hdr, (div_le_iff₀ (pow_pos hΞ 2)).1 hbk⟩

end QD.Persist
