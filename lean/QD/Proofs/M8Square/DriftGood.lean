module

public import QD.Proofs.M8Square.DriftLive
public import QD.Proofs.M8Square.SquareQ
public import QD.Proofs.M8Square.PhiBox
public import QD.Lib.M8GoodSet.Set

/-!
# Lemma 13.10, Step 1 at the states of the good set (`hD` of `stretch_expect_patch`)

proof of Lemma 13.10. `DriftLiveAt` is the conclusion of `drift_live` at fixed constants
(`exists_driftLiveAt`). At a state of `goodSet c s_a s_b E' η n R(ℓ_in) μ (squareQ …)` with the trace field `branchSel`, the
Itô drift of `φ = b + C_f Q_f` is at most `C_f·128 C_k² R⁶ h (#Λ_obs)² + (1 + 5C_f) β h² φ` (`drift_good`): `T = ∑ Im g ≤
R² #Λ_obs` (clause of `M4.EvolutionCore`, `g = siteTrace G`) and `b ≤ φ` (`boxdataMass_le_phiV`).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder NNReal

namespace QD.M8Square

open QD.Lib.M8GoodSet QD.Lib.BranchSel

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The conclusion of `drift_live` at fixed constants. -/
def DriftLiveAt (cstar a b Cf Ck CU CV L₀ ε₀ : ℝ) : Prop :=
    ∀ ℓin : ℝ, L₀ ≤ ℓin → ∀ μ : ℝ, 0 < μ → μ ≤ ε₀ → μ ≤ 1 / 16 →
    ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) → ∀ M : ℕ, 1 ≤ M →
    ∀ E' η : ℝ, E' ∈ Set.Icc a b → 0 < η → η ≤ 1 →
    ∀ s₀ sF u : ℝ, 1 / 2 ≤ s₀ → s₀ < sF → sF < 1 → s₀ ≤ u → u ≤ sF →
    ∀ qpol qstar qmax : ℕ, 1 ≤ qpol → ((M : ℝ) * Λ.card) ^ (1 / (2 * (qpol : ℝ))) ≤ ℓin ^ (5 / 10 ^ 6 : ℝ) →
      1 ≤ qstar → qstar ≤ qmax →
    ∀ (H₀ A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g₀ g : Λ → ℂ), H₀.IsHermitian → A.IsHermitian →
      M4.IsStabilityBranch H₀ (walkMatrix c Λ) s₀ ⟨E', η⟩ g₀ → IsUpperSolution A (walkMatrix c Λ) u ⟨E', η⟩ g →
    M4.EvolutionCore (walkMatrix c Λ) u η (scStieltjes ⟨E', η⟩) n (M8.radius ℓin) μ
      (shiftedResolvent A (walkMatrix c Λ) u ⟨E', η⟩ g) g →
    M4.BasicBounds n ℓin (M8.radius ℓin) (heightLength (1 - u) η)
      (shiftedResolvent H₀ (walkMatrix c Λ) s₀ ⟨E', η⟩ g₀) (shiftedResolvent A (walkMatrix c Λ) u ⟨E', η⟩ g) →
    ∀ υ : ℝ, 0 < υ → υ ≤ 1 →
      M3.FourthPowerHyp υ (heightLength (1 - u) η) (shiftedResolvent A (walkMatrix c Λ) u ⟨E', η⟩ g) →
      (4 * CU * M8.radius ℓin ^ 151 + CV * M8.radius ℓin ^ 154 + CV * M8.radius ℓin ^ 8) * υ ≤ 1 / 16 →
    ∀ Λobs : Finset (Fin 3 → ℤ),
      driftV (QD.indicator Λobs) Cf (1 + η) u
          (Matrix.of.symm (twoRes (shiftedResolvent A (walkMatrix c Λ) u ⟨E', η⟩ g)
            (shiftedResolvent A (walkMatrix c Λ) u ⟨E', η⟩ g)ᴴ))
          (Matrix.of.symm (M3.pairDriftOn (walkMatrix c Λ) u (shiftedResolvent A (walkMatrix c Λ) u ⟨E', η⟩ g)
            (shiftedResolvent A (walkMatrix c Λ) u ⟨E', η⟩ g)ᴴ Finset.univ))
          (fun ι => Matrix.of.symm (pairNoise (walkMatrix c Λ) u (shiftedResolvent A (walkMatrix c Λ) u ⟨E', η⟩ g)
            (shiftedResolvent A (walkMatrix c Λ) u ⟨E', η⟩ g)ᴴ ι)) ≤
        Cf * (32 * (Ck * √(heightLength (1 - u) η) * ((2 * M8.radius ℓin * heightLength (1 - u) η ^ 2) *
          ∑ y ∈ Finset.univ.filter (fun y : Λ => y.1 ∈ Λobs),
            (siteTrace (shiftedResolvent A (walkMatrix c Λ) u ⟨E', η⟩ g) y).im)) ^ 2 /
            heightLength (1 - u) η ^ 4) +
        (1 + 5 * Cf) * ((4 * CU * M8.radius ℓin ^ 151 + CV * M8.radius ℓin ^ 154 + CV * M8.radius ℓin ^ 8) * υ) *
          heightLength (1 - u) η ^ 2 * M8.boxdataMass Λobs (shiftedResolvent A (walkMatrix c Λ) u ⟨E', η⟩ g)

/-- **The constants of `drift_live`.** -/
theorem exists_driftLiveAt (hWard : QD.Ward.Stmt) (hBr : QD.M2Bracket.Stmt) (hDrift : QD.M4DriftClaim.Stmt)
    (hRes : QD.M3Residual.Stmt) (hInp : QD.M4InputsClaim.Stmt) {cstar a b : ℝ} (hc0 : 0 < cstar)
    (hc1 : cstar ≤ 1 / 12) (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) :
    ∃ Cf Ck CU CV L₀ ε₀ : ℝ, 0 < Cf ∧ 1 ≤ Cf ∧ 0 < Ck ∧ 0 < CU ∧ 0 < CV ∧ 2 ≤ L₀ ∧ 0 < ε₀ ∧
      DriftLiveAt cstar a b Cf Ck CU CV L₀ ε₀ :=
  drift_live hWard hBr hDrift hRes hInp hc0 hc1 ha hab hb

/-- The arithmetic of the first term: `32 (C_k √h (2Rh² T))²/h⁴ ≤ 128 C_k² R⁶ h c²` for `0 ≤ T ≤ R² c`. -/
lemma first_term_le {Ck R h T c : ℝ} (hh : 0 < h) (hT0 : 0 ≤ T) (hT : T ≤ R ^ 2 * c) :
    32 * (Ck * √h * ((2 * R * h ^ 2) * T)) ^ 2 / h ^ 4 ≤ 128 * Ck ^ 2 * R ^ 6 * h * c ^ 2 := by
  have e : 32 * (Ck * √h * ((2 * R * h ^ 2) * T)) ^ 2 / h ^ 4 = 128 * Ck ^ 2 * R ^ 2 * h * T ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hh.le]
    field_simp
    ring
  rw [e]
  have h1 : T ^ 2 ≤ (R ^ 2 * c) ^ 2 := pow_le_pow_left₀ hT0 hT 2
  have h2 : 0 ≤ 128 * Ck ^ 2 * R ^ 2 * h := by positivity
  calc 128 * Ck ^ 2 * R ^ 2 * h * T ^ 2 ≤ 128 * Ck ^ 2 * R ^ 2 * h * (R ^ 2 * c) ^ 2 := mul_le_mul_of_nonneg_left h1 h2
    _ = 128 * Ck ^ 2 * R ^ 6 * h * c ^ 2 := by ring

/-- `∑_{y ∈ Λ_obs} Im g_y ≤ R² #Λ_obs` when `Im g ≤ R²`. -/
lemma sum_im_le {g : Λ → ℂ} {R : ℝ} (hg : ∀ x, (g x).im ≤ R ^ 2) (hg0 : ∀ x, 0 ≤ (g x).im)
    (Λobs : Finset (Fin 3 → ℤ)) :
    0 ≤ ∑ y ∈ Finset.univ.filter (fun y : Λ => y.1 ∈ Λobs), (g y).im ∧
      ∑ y ∈ Finset.univ.filter (fun y : Λ => y.1 ∈ Λobs), (g y).im ≤ R ^ 2 * Λobs.card := by
  refine ⟨Finset.sum_nonneg fun y _ => hg0 y, ?_⟩
  have hcard : ((Finset.univ.filter (fun y : Λ => y.1 ∈ Λobs)).card : ℝ) ≤ Λobs.card :=
    Nat.cast_le.2 (Finset.card_le_card_of_injOn (fun x : Λ => x.1) (fun x hx => (Finset.mem_filter.1 hx).2)
      Subtype.val_injective.injOn)
  calc ∑ y ∈ Finset.univ.filter (fun y : Λ => y.1 ∈ Λobs), (g y).im
      ≤ ∑ _y ∈ Finset.univ.filter (fun y : Λ => y.1 ∈ Λobs), R ^ 2 := Finset.sum_le_sum fun y _ => hg y
    _ = R ^ 2 * (Finset.univ.filter (fun y : Λ => y.1 ∈ Λobs)).card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ R ^ 2 * Λobs.card := mul_le_mul_of_nonneg_left hcard (sq_nonneg R)

/-- **The drift of `b + C_f Q_f` at a state of the good set** (see the module docstring). -/
theorem drift_good (hstab : QD.Stability.Stmt) {cstar a b Cf Ck CU CV L₀ ε₀ : ℝ} (hc0 : 0 < cstar)
    (hc1 : cstar ≤ 1 / 12) (hDL : DriftLiveAt cstar a b Cf Ck CU CV L₀ ε₀) (hCf : 0 < Cf) (hCU : 0 < CU) (hCV : 0 < CV) (hL₀ : 2 ≤ L₀) {ℓin : ℝ} (hL : L₀ ≤ ℓin)
    {μ : ℝ} (hμ0 : 0 < μ) (hμε : μ ≤ ε₀) (hμ16 : μ ≤ 1 / 16) {n : ℕ} (hΛ : IsCubeOfSide Λ n) (hbox : IsBox Λ)
    {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 1 ≤ M) {E' η : ℝ}
    (hE : E' ∈ Set.Icc a b) (hη : 0 < η) (hη1 : η ≤ 1) {s₀ sF : ℝ} (hs₀ : 1 / 2 ≤ s₀) (hs₀F : s₀ < sF) (hsF1 : sF < 1)
    {qpol qstar qmax : ℕ} (hq1 : 1 ≤ qpol)
    (hqv : ((M : ℝ) * Λ.card) ^ (1 / (2 * (qpol : ℝ))) ≤ ℓin ^ (5 / 10 ^ 6 : ℝ)) (hqs1 : 1 ≤ qstar)
    (hqs : qstar ≤ qmax) {υ Rq : ℝ} (hυ0 : 0 < υ) (hυ1 : υ ≤ 1)
    (hβ : (4 * CU * M8.radius ℓin ^ 151 + CV * M8.radius ℓin ^ 154 + CV * M8.radius ℓin ^ 8) * υ ≤ 1 / 16)
    {sa sb : ℝ≥0} (hb1 : (sb : ℝ) ≤ 1) {u : ℝ} (hu1 : s₀ ≤ u) (hu2 : u ≤ sF)
    {A A₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hp : (u, (A : Λ × Fin M → Λ × Fin M → ℂ), (A₀ : Λ × Fin M → Λ × Fin M → ℂ)) ∈
      goodSet c sa sb E' η n (M8.radius ℓin) μ (squareQ c E' η ℓin (M8.radius ℓin) Rq υ s₀ n))
    (Λobs : Finset (Fin 3 → ℤ)) :
    let G := shiftedResolvent A (walkMatrix c Λ) u ⟨E', η⟩ (branchSel (walkMatrix c Λ) u ⟨E', η⟩ A)
    driftV (QD.indicator Λobs) Cf (1 + η) u (Matrix.of.symm (twoRes G Gᴴ))
        (Matrix.of.symm (M3.pairDriftOn (walkMatrix c Λ) u G Gᴴ Finset.univ))
        (fun ι => Matrix.of.symm (pairNoise (walkMatrix c Λ) u G Gᴴ ι)) ≤
      Cf * (128 * Ck ^ 2 * M8.radius ℓin ^ 6 * heightLength (1 - u) η * (Λobs.card : ℝ) ^ 2) +
        (1 + 5 * Cf) * ((4 * CU * M8.radius ℓin ^ 151 + CV * M8.radius ℓin ^ 154 + CV * M8.radius ℓin ^ 8) * υ) *
          heightLength (1 - u) η ^ 2 * phiV (QD.indicator Λobs) Cf (1 + η) (u, Matrix.of.symm (twoRes G Gᴴ)) := by
  intro G
  have hM0 : 0 < M := hM
  obtain ⟨hAH, hup, hev, hA₀H, g₀, hbr, -, -, hBB, hFP⟩ := liveAt_branchSel hstab hc0 hc1 hbox hc hdeg hM0 hb1 hp
  have key := hDL ℓin hL μ hμ0 hμε hμ16 n Λ hΛ c hc hdeg M hM E' η hE hη hη1 s₀ sF u hs₀ hs₀F hsF1 hu1 hu2 qpol qstar
    qmax hq1 hqv hqs1 hqs A₀ A g₀ _ hA₀H hAH hbr hup hev hBB υ hυ0 hυ1 hFP hβ Λobs
  refine key.trans (add_le_add ?_ ?_)
  · have hpos : 0 < 1 - u + η := by linarith
    have hh : 0 < heightLength (1 - u) η := Real.rpow_pos_of_pos (by linarith) _
    have htr : ∀ y, siteTrace (shiftedResolvent A (walkMatrix c Λ) u ⟨E', η⟩
        (branchSel (walkMatrix c Λ) u ⟨E', η⟩ A)) y = branchSel (walkMatrix c Λ) u ⟨E', η⟩ A y := fun y =>
      (hup.2.1.2 y).symm
    obtain ⟨hT0, hT⟩ := sum_im_le (g := branchSel (walkMatrix c Λ) u ⟨E', η⟩ A) (fun x => (hev.2.1 x).2)
      hup.2.2 Λobs
    simp only [htr]
    exact mul_le_mul_of_nonneg_left (first_term_le hh hT0 hT) hCf.le
  · have hpos : 0 < 1 - u + η := by linarith
    refine mul_le_mul_of_nonneg_left (boxdataMass_le_phiV Λobs G hCf.le hpos).2 ?_
    have hR0 : 0 ≤ M8.radius ℓin := Real.rpow_nonneg (by linarith) _
    positivity

end QD.M8Square
