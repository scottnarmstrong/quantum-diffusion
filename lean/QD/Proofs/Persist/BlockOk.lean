module

public import QD.Statements.M4.Block
public import QD.Proofs.Persist.ColumnOk

/-!
# Persistence: Lemma 8.20 at a time at which the bounds hold

Proposition 8.11 (Step 1). As `QD.Persist.fourth_ok`: at a time `t ∈ [s_in, s_fin]` at which `ok`
of the statement holds, the hypotheses of Lemma 8.20 hold for every tested family `F` and multi-index `k`, so its bounds hold
for
the unnormalized block `G^{[k]}_{xy}` and its noise directions, multiplied out by the normalization `Ξ = γ_{F,|k|} 𝖻 > 0`.
-/

public section

open MeasureTheory
open scoped Matrix NNReal

namespace QD.Persist

open QD.Lib.BranchRegularity

/-- A bound for `c A` with `|c| = Ξ⁻¹` is a bound for `A` times `Ξ`. -/
lemma matOpNorm_le_of_smul {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ℂ} {Ξ X : ℝ} (hΞ : 0 < Ξ) (hc : ‖c‖ = Ξ⁻¹) {A : Matrix ι ι ℂ}
    (h : matOpNorm (c • A) ≤ X) : matOpNorm A ≤ X * Ξ := by
  unfold matOpNorm at *
  rw [map_smul, norm_smul, hc] at h
  have := mul_le_mul_of_nonneg_left h hΞ.le
  rw [← mul_assoc, mul_inv_cancel₀ hΞ.ne', one_mul] at this
  linarith

/-- A bracket bound for `c B_ι` with `|c| = Ξ⁻¹` is one for `B_ι` times `Ξ²`. -/
lemma sum_sq_le_of_smul {ι : Type*} [Fintype ι] {κ : Type*} [Fintype κ] {c : ℂ} {Ξ X : ℝ} (hΞ : 0 < Ξ) (hc : ‖c‖ = Ξ⁻¹)
    {B : κ → Matrix ι ι ℂ} {u u' : ι → ℂ} (h : ∑ j, ‖star u ⬝ᵥ ((c • B j) *ᵥ u')‖ ^ 2 ≤ X) :
    ∑ j, ‖star u ⬝ᵥ (B j *ᵥ u')‖ ^ 2 ≤ X * Ξ ^ 2 := by
  simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, norm_mul, hc, mul_pow] at h
  rw [← Finset.mul_sum] at h
  have := mul_le_mul_of_nonneg_left h (pow_nonneg hΞ.le 2)
  rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hΞ.ne', one_pow, one_mul] at this
  linarith

/-- **Lemma 8.20 where the bounds hold.** -/
theorem block_ok (hblock : QD.Block.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) {a b : ℝ}
    (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) :
    ∃ (C ε₂₀ : ℝ) (Cq : ℕ → ℝ), 0 < C ∧ 0 < ε₂₀ ∧ (∀ q, 0 < Cq q) ∧ ∀ Cw : ℝ, 1 ≤ Cw →
    ∀ (qpol qstar : ℕ) (Cd : ℝ) (further : List (ℕ × ℝ)),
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
    let bf : ℝ → ℝ := fun u => if cont then M4.bCont J (hf u) else M4.bJump L
    let υ := if cont then M4.upsilonCont R (hdf t) (hf t) else M4.upsilonJump L
    1 / 2 ≤ s₀ → s₀ ≤ sIn → sIn < sFin → (sFin : ℝ) ≤ 1 → (η = 0 → (sFin : ℝ) < 1) → sIn ≤ t → t ≤ sFin →
    H₀.IsHermitian → (H' t).IsHermitian → M4.IsStabilityBranch H₀ S s₀ z g₀ →
    (cont = true → L = J ∧ timeOf J ≤ sIn ∧ (M : ℝ) ≤ R ∧ IsRangeOne (H' t) ∧ 1 ≤ qstar ∧ 1 ≤ Cd ∧
      (∀ F ∈ further, qstar ≤ F.1 ∧ Cd ≤ F.2) ∧ M4.PersistP1 η J Cd Cw n S g₀ ∧ 100 ≤ Cd) →
    (cont = false → ν₀ = 1 / 10 ^ 16 ∧ (sFin : ℝ) < 1 ∧ 1 ≤ qpol ∧
      ((M : ℝ) * Λ.card) ^ (1 / (2 * (qpol : ℝ))) ≤ L ^ (5 / 10 ^ 6 : ℝ) ∧ 1 ≤ qstar ∧ qstar ≤ qmax t) →
    okAt cont n L R ε₂ η m z S J sIn sFin qpol qstar Cd further qmax g₀ G₀ H' g t →
    ∀ F : Option (ℕ × ℝ), (F = none ∨ (cont = true ∧ ∃ F' ∈ further, F = some F')) →
    ∀ k : Fin 3 → ℕ, (cont = true → multiIndexAbs k = famOrd qstar F) →
      (cont = false → qstar ≤ multiIndexAbs k ∧ multiIndexAbs k ≤ qmax t) →
    ∀ (adj : Bool) (x y : Λ),
    let Ξ : ℝ → ℝ := fun u => famGamma cont L J Cd η qstar F u (multiIndexAbs k) * bf u
    (∀ u, (sIn : ℝ) ≤ u → u ≤ sFin → 0 < Ξ u) ∧
      (∀ t₁ t₂, (sIn : ℝ) ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ sFin →
        IntervalIntegrable (fun u => (if cont then (3 / 8 * (multiIndexAbs k : ℝ) - 1 / 4) * hf u ^ 2 else 0)) volume
          t₁ t₂ ∧
        ∫ u in t₁..t₂, (if cont then (3 / 8 * (multiIndexAbs k : ℝ) - 1 / 4) * hf u ^ 2 else 0) ≤
          Real.log (Ξ t₂) - Real.log (Ξ t₁)) ∧
      matOpNorm (block (orbDisplace k (if adj then (resolventDrift S t G)ᴴ else resolventDrift S t G)) x y) ≤
        (Cq (famOrd qstar F) * R ^ 200 * (υ / bf t) * hf t ^ 2) * Ξ t ∧
      ∀ u u' : Fin M → ℂ, M3.IsUnitVec u → M3.IsUnitVec u' →
        ∑ ι, ‖star u ⬝ᵥ (block (orbDisplace k (if adj then (resolventNoise S t G ι)ᴴ else resolventNoise S t G ι)) x y *ᵥ u')‖ ^ 2 ≤
          (Cq (famOrd qstar F) * (M : ℝ)⁻¹ * R ^ 4 * hf t ^ 2 *
            (υ / bf t + if cont = false ∧ qstar < multiIndexAbs k then L ^ (-20 : ℤ) else 0)) * Ξ t ^ 2 := by
  obtain ⟨C, ε₂₀, Cq, hC, hε, hCq, hF⟩ := hblock cstar hc0 hc1 a b ha hab hb
  refine ⟨C, ε₂₀, Cq, hC, hε, hCq, fun Cw hCw qpol qstar Cd further => ?_⟩
  obtain ⟨L₁, hL₁, h1⟩ := hF Cw hCw qpol qstar Cd (further.map Prod.fst) (further.map Prod.snd)
  obtain ⟨L₂, hL₂, h2⟩ := hF Cw hCw (10 ^ 9) qstar Cd (further.map Prod.fst) (further.map Prod.snd)
  have hzip := zip_map_fst_snd further
  have hlen : (further.map Prod.snd).length = (further.map Prod.fst).length := by simp
  refine ⟨max L₁ L₂, hL₁.trans (le_max_left _ _), fun ν₀ hν hν' L hL ε₂ hε2 hε2' n Λ hcube c hc hdeg M hM E η hE hη
    hη1 s₀ sIn sFin cont J qmax H₀ g₀ H' g t => ?_⟩
  intro S z R m G₀ G hf hdf bf υ hs1 hs2 hs3 hs4 hs5 ht1 ht2 hH₀ hH' hg₀ hcont hjump hok F hFam k hk1 hk2 adj x y Ξ
  simp only [okAt, Real.toNNReal_coe] at hok
  obtain ⟨hbr, hbasic, hoff, hcore, hmom, hjw, htests⟩ := hok
  have hsIF : (sIn : ℝ) < sFin := hs3
  have ht1' : (sIn : ℝ) ≤ t := ht1
  have ht2' : (t : ℝ) ≤ sFin := ht2
  have hnorm : ∀ r : ℝ, 0 < r → ‖((r : ℂ))⁻¹‖ = r⁻¹ := fun r hr => by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le]
  cases cont
  · obtain ⟨j1, j2, j3, j4, j5, j6⟩ := hjump rfl
    have hF' : F = none := by
      rcases hFam with h | ⟨h, -⟩
      · exact h
      · exact absurd h (by decide)
    subst hF'
    obtain ⟨hpos, hrate, hdr, hbk⟩ := h1 ν₀ hν hν' L ((le_max_left _ _).trans hL) n Λ hcube c hc hdeg M hM E η hE hη
      hη1 s₀ sIn sFin t hs1 hs2 hsIF hs4 hs5 ht1' ht2' H₀ (H' t) g₀ (g t) hH₀ hH' hg₀ hbr false J (qmax t) hlen
      (fun h => absurd h (by decide)) (fun _ => ⟨j1, j2, j3, j4, j5, j6⟩) ε₂ hε2 hε2'
      (fun h => absurd h (by decide)) ⟨hbasic, hoff⟩ hcore (fun h => absurd h (by decide)) hjw
      htests none (Or.inl rfl) k (hk2 rfl) adj x y
    have hΞ := hpos t ht1' ht2'
    exact ⟨hpos, hrate, matOpNorm_le_of_smul hΞ (hnorm _ hΞ) hdr,
      fun u u' hu hu' => sum_sq_le_of_smul hΞ (hnorm _ hΞ) (hbk u u' hu hu')⟩
  · obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := hcont rfl
    have htests' : M4.ContinuationTests 1 S g₀ G₀ G n J η t sIn sFin qstar Cd
        ((further.map Prod.fst).zip (further.map Prod.snd)) := by
      rw [hzip]; exact htests
    have hFam' : F = none ∨ (true = true ∧ ∃ F' ∈ (further.map Prod.fst).zip (further.map Prod.snd), F = some F') := by
      rw [hzip]; exact hFam
    rcases F with _ | F'
    · obtain ⟨hpos, hrate, hdr, hbk⟩ := h2 ν₀ hν hν' L ((le_max_right _ _).trans hL) n Λ hcube c hc hdeg M hM E η hE
        hη hη1 s₀ sIn sFin t hs1 hs2 hsIF hs4 hs5 ht1' ht2' H₀ (H' t) g₀ (g t) hH₀ hH' hg₀ hbr true J (qmax t) hlen
        (fun _ => ⟨c1, c2, c3, rfl, c4, c5, c6, by rw [hzip]; exact c7⟩) (fun h => absurd h (by decide)) ε₂ hε2
        hε2' (fun _ => ⟨c8, c9⟩) ⟨hbasic, hoff⟩ hcore hmom (fun h => absurd h (by decide)) htests' none hFam' k
        (hk1 rfl) adj x y
      have hΞ := hpos t ht1' ht2'
      exact ⟨hpos, hrate, matOpNorm_le_of_smul hΞ (hnorm _ hΞ) hdr,
        fun u u' hu hu' => sum_sq_le_of_smul hΞ (hnorm _ hΞ) (hbk u u' hu hu')⟩
    · obtain ⟨hpos, hrate, hdr, hbk⟩ := h2 ν₀ hν hν' L ((le_max_right _ _).trans hL) n Λ hcube c hc hdeg M hM E η hE
        hη hη1 s₀ sIn sFin t hs1 hs2 hsIF hs4 hs5 ht1' ht2' H₀ (H' t) g₀ (g t) hH₀ hH' hg₀ hbr true J (qmax t) hlen
        (fun _ => ⟨c1, c2, c3, rfl, c4, c5, c6, by rw [hzip]; exact c7⟩) (fun h => absurd h (by decide)) ε₂ hε2
        hε2' (fun _ => ⟨c8, c9⟩) ⟨hbasic, hoff⟩ hcore hmom (fun h => absurd h (by decide)) htests' (some F') hFam' k
        (hk1 rfl) adj x y
      have hΞ := hpos t ht1' ht2'
      exact ⟨hpos, hrate, matOpNorm_le_of_smul hΞ (hnorm _ hΞ) hdr,
        fun u u' hu hu' => sum_sq_le_of_smul hΞ (hnorm _ hΞ) (hbk u u' hu hu')⟩

end QD.Persist
