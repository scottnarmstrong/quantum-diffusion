module

public import QD.Proofs.M8Square.StretchGood
public import QD.Proofs.M8Square.StretchF
public import QD.Proofs.M8Square.StretchCase

/-!
# Lemma 13.10, item (1)-(2) of "Left": one stretch, its stop, values and the stretch bound

proof of Lemma 13.10. For one stretch `[s_a, s_b]`, given the regularized family `W'` and null set `N` of
`exists_stretchStop` (its last conjunct `hdata`, the data for every closed set) and a stopping time `τ ∈ [s_a, s_b]` (the clause
stop of the stretch), and an event `A ∈ ℱ_{s_a}` whose samples off `N` start in `stretchF`, `stretch_pack` gives:
* a stopping time `ρ ∈ [s_a, τ]` (`= min σ τ` in the good case, `= τ` when `A ⊆ N`), equal to `τ` at the samples of `A \ N`
  whose free path stays in `stretchF` up to `τ`;
* for every parameter `j ≤ j_fin` and `t ∈ [s_a, s_b]`, with `V_j(t) = stretchVal … t (freePath t)` (the true value along the free
  path, `= φ` of the stretch off `N`): integrability of `1_A 1_{t ≤ ρ} V_j(t)` and `1_A V_j(t ∧ ρ)`, and
  `E[V_j(t ∧ ρ); A] ≤ E[V_j(s_a); A] + ∫_{s_a}^t a_j + B ∫_{s_a}^t β_j` whenever `B ≥ 0` bounds `E[V_j(s); A, s ≤ ρ]` on
  `(s_a, t]` (`stretch_good`, transported off `N`; in the case `A ⊆ N` both sides are trivial).
Junk data of `exists_stretchStop` are never read: the values are written along `freePath`, which is defined for every sample.
`stretchVal_nonneg`: the values are nonnegative everywhere (before time `1 + η`). `V_j(s_a) = stretchVal … s_a (comparisonPath s_a)`
(`freePath_start`).
-/

@[expose] public section

open MeasureTheory
open scoped NNReal Matrix

namespace QD.M8Square

open QD.Lib.M8Stretch QD.Lib.M8GoodSet QD.Lib.BranchSel

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The value `φ = b + C_f Q_f` at the time `t` and the input `H`, with the selected branch. -/
noncomputable def stretchVal (c : Cond) (Λobs : Finset (Fin 3 → ℤ)) (Cf η : ℝ) (z : ℂ) (t : ℝ≥0)
    (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : ℝ :=
  phiV (QD.indicator Λobs) Cf (1 + η) ((t : ℝ), Matrix.of.symm (twoRes
    (shiftedResolvent H (walkMatrix c Λ) t z (branchSel (walkMatrix c Λ) t z H))
    (shiftedResolvent H (walkMatrix c Λ) t z (branchSel (walkMatrix c Λ) t z H))ᴴ))

lemma stretchVal_nonneg (c : Cond) (Λobs : Finset (Fin 3 → ℤ)) {Cf η : ℝ} (hCf : 0 ≤ Cf) (z : ℂ) {t : ℝ≥0}
    (ht : 0 < 1 - (t : ℝ) + η) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : 0 ≤ stretchVal c Λobs Cf η z t H :=
  (boxdataMass_le_phiV Λobs _ hCf ht).1

lemma phiPath_eq_stretchVal {Ω : Type} {c : Cond} {Λobs : Finset (Fin 3 → ℤ)} {Cf η : ℝ} {z : ℂ} {sa sb : ℝ≥0}
    {H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {s : ℝ≥0} (h1 : sa ≤ s) (h2 : s ≤ sb) (ω : Ω) :
    phiPath (QD.indicator Λobs) Cf (1 + η) (walkMatrix c Λ) z H' (branchProc c sa sb z H') s ω =
      stretchVal c Λobs Cf η z s (H' s ω) := by
  simp only [phiPath, pairX, branchProc_eq h1 h2, stretchVal]

lemma freePath_start {Ω : Type} (S : Matrix Λ Λ ℝ) (ℓ ℓin : ℝ) (What : LatticeDirection M → ℝ≥0 → Ω → ℝ)
    (Ytilde : Ω → ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (sa : ℝ≥0) (ω : Ω) :
    freePath S ℓ ℓin What Ytilde sa sa ω = M8.comparisonPath ℓ ℓin (hatPath S What ω) (Ytilde ω) sa := by
  simp only [freePath, corrConst, hatPath_coe, add_sub_cancel]

section Integrable

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

lemma integrable_indicator_of_subset {N A : Set Ω} (hN : P N = 0) (hAN : A ⊆ N) (f : Ω → ℝ) :
    Integrable (A.indicator f) P := by
  refine (integrable_zero Ω ℝ P).congr ?_
  have hae : ∀ᵐ ω ∂P, ω ∉ N := measure_eq_zero_iff_ae_notMem.1 hN
  filter_upwards [hae] with ω hω
  exact (Set.indicator_of_notMem (fun h => hω (hAN h)) f).symm

lemma integrable_indicator_of_bdd [IsFiniteMeasure P] {N A : Set Ω} (hN : P N = 0) (hA : MeasurableSet A)
    {f g : Ω → ℝ} (hg : Measurable g) {K : ℝ} (hgK : ∀ ω, |g ω| ≤ K) (hfg : ∀ ω ∈ A, ω ∉ N → f ω = g ω) :
    Integrable (A.indicator f) P := by
  have hgi : Integrable (A.indicator g) P := by
    refine Integrable.of_bound (hg.indicator hA).aestronglyMeasurable K (ae_of_all _ fun ω => ?_)
    exact (norm_indicator_le_norm_self (s := A) (f := g) (a := ω)).trans (by simpa only [Real.norm_eq_abs] using hgK ω)
  refine hgi.congr ?_
  have hae : ∀ᵐ ω ∂P, ω ∉ N := measure_eq_zero_iff_ae_notMem.1 hN
  filter_upwards [hae] with ω hω
  by_cases hωA : ω ∈ A
  · rw [Set.indicator_of_mem hωA, Set.indicator_of_mem hωA, hfg ω hωA hω]
  · rw [Set.indicator_of_notMem hωA, Set.indicator_of_notMem hωA]

end Integrable

lemma timeIntegral_nonneg {f : ℝ≥0 → ℝ} {sa t : ℝ≥0} (hst : sa ≤ t) (hf : ∀ s, s ≤ t → 0 ≤ f s) :
    0 ≤ timeIntegral f sa t := by
  unfold timeIntegral
  refine intervalIntegral.integral_nonneg (NNReal.coe_le_coe.2 hst) fun u hu => hf _ ?_
  exact Real.toNNReal_le_iff_le_coe.2 hu.2

section Pack

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Integrability of the values of a stretch, from the bounded jointly measurable clamped process `φ` that equals them on
`A \ N`. -/
lemma integrable_pack [IsFiniteMeasure P] {N A : Set Ω} (hN0 : P N = 0) (hAm : MeasurableSet A)
    {φ V : ℝ≥0 → Ω → ℝ} {σ τ : Ω → ℝ≥0} {sa sb t : ℝ≥0} {K : ℝ}
    (hmeas : Measurable fun p : ℝ≥0 × Ω => φ (max sa (min p.1 (σ p.2))) p.2) (hσm : Measurable σ)
    (hτm : Measurable τ) (hσa : ∀ ω, sa ≤ σ ω) (hτa : ∀ ω, sa ≤ τ ω)
    (hV : ∀ s ω, sa ≤ s → s ≤ σ ω → 0 ≤ φ s ω ∧ φ s ω ≤ K)
    (hφV : ∀ ω ∈ A, ω ∉ N → ∀ s, sa ≤ s → s ≤ sb → φ s ω = V s ω) (hst : sa ≤ t) (htb : t ≤ sb) :
    Integrable (A.indicator fun ω => if t ≤ min (σ ω) (τ ω) then V t ω else 0) P ∧
      Integrable (A.indicator fun ω => V (min t (min (σ ω) (τ ω))) ω) P := by
  have hK : ∀ (u : ℝ≥0) ω, |φ (max sa (min u (σ ω))) ω| ≤ K := fun u ω => by
    obtain ⟨h0, h1⟩ := hV (max sa (min u (σ ω))) ω (le_max_left _ _) (max_le (hσa ω) (min_le_right _ _))
    exact abs_le.2 ⟨by linarith, h1⟩
  have e2 : ∀ ω, max sa (min (min t (τ ω)) (σ ω)) = min t (min (σ ω) (τ ω)) := fun ω => by
    rw [max_eq_right (le_min (le_min hst (hτa ω)) (hσa ω)), min_assoc, min_comm (τ ω)]
  refine ⟨integrable_indicator_of_bdd (g := {ω | t ≤ min (σ ω) (τ ω)}.indicator
    fun ω => φ (max sa (min t (σ ω))) ω) (K := K) hN0 hAm ?_ (fun ω => ?_) fun ω hω hN => ?_,
    integrable_indicator_of_bdd (g := fun ω => φ (max sa (min (min t (τ ω)) (σ ω))) ω) (K := K) hN0 hAm
      (hmeas.comp ((measurable_const.min hτm).prodMk measurable_id)) (fun ω => hK _ ω) fun ω hω hN => ?_⟩
  · exact (hmeas.comp (measurable_const.prodMk measurable_id)).indicator
      (measurableSet_le measurable_const (hσm.min hτm))
  · by_cases h : t ≤ min (σ ω) (τ ω)
    · rw [Set.indicator_of_mem (by exact h)]
      exact hK t ω
    · rw [Set.indicator_of_notMem (by exact h), abs_zero]
      exact (abs_nonneg _).trans (hK t ω)
  · by_cases h : t ≤ min (σ ω) (τ ω)
    · simp only [h, ↓reduceIte]
      rw [Set.indicator_of_mem (by exact h), min_eq_left (h.trans (min_le_left _ _)), max_eq_right hst,
        hφV ω hω hN t hst htb]
    · simp only [h, ↓reduceIte]
      rw [Set.indicator_of_notMem (by exact h)]
  · rw [e2, hφV ω hω hN _ (le_min hst (le_min (hσa ω) (hτa ω))) ((min_le_left _ _).trans htb)]

/-- The stretch bound for the values, from the one for the process `φ` that equals them on `A \ N`. -/
lemma transport_pack {N A : Set Ω} (hN0 : P N = 0) {φ V : ℝ≥0 → Ω → ℝ} {ρ : Ω → ℝ≥0} {sa sb t : ℝ≥0} {D B : ℝ}
    (hφV : ∀ ω ∈ A, ω ∉ N → ∀ s, sa ≤ s → s ≤ sb → φ s ω = V s ω) (hρa : ∀ ω, sa ≤ ρ ω) (hst : sa ≤ t)
    (htb : t ≤ sb)
    (key : (∀ s, sa < s → s ≤ t → ∫ ω, A.indicator (fun ω => if s ≤ ρ ω then φ s ω else 0) ω ∂P ≤ B) →
      ∫ ω, A.indicator (fun ω => φ (min t (ρ ω)) ω) ω ∂P ≤ ∫ ω, A.indicator (φ sa) ω ∂P + D)
    (hB : ∀ s, sa < s → s ≤ t → ∫ ω, A.indicator (fun ω => if s ≤ ρ ω then V s ω else 0) ω ∂P ≤ B) :
    ∫ ω, A.indicator (fun ω => V (min t (ρ ω)) ω) ω ∂P ≤ ∫ ω, A.indicator (V sa) ω ∂P + D := by
  have hB' : ∀ s, sa < s → s ≤ t → ∫ ω, A.indicator (fun ω => if s ≤ ρ ω then φ s ω else 0) ω ∂P ≤ B :=
    fun s h1 h2 => by
      refine le_of_eq_of_le (integral_indicator_congr_off hN0 fun ω hω hN => ?_) (hB s h1 h2)
      by_cases h : s ≤ ρ ω
      · simp only [h, ↓reduceIte]
        rw [hφV ω hω hN s h1.le (h2.trans htb)]
      · simp only [h, ↓reduceIte]
  have c1 : ∫ ω, A.indicator (fun ω => V (min t (ρ ω)) ω) ω ∂P = ∫ ω, A.indicator (fun ω => φ (min t (ρ ω)) ω) ω ∂P :=
    integral_indicator_congr_off hN0 fun ω hω hN =>
      (hφV ω hω hN _ (le_min hst (hρa ω)) ((min_le_left _ _).trans htb)).symm
  have c2 : ∫ ω, A.indicator (V sa) ω ∂P = ∫ ω, A.indicator (φ sa) ω ∂P :=
    integral_indicator_congr_off hN0 fun ω hω hN => (hφV ω hω hN sa le_rfl (hst.trans htb)).symm
  rw [c1, c2]
  exact key hB'

end Pack

/-- **The good case of `stretch_pack`**, for one parameter `j` and one time `t`, with `ρ = min σ τ`. -/
theorem stretch_pack_good (hIto : QD.M2Ito.Stmt) (hFormula : QD.ItoFormula.Stmt) (hEx : QD.ItoIntegralExists.Stmt)
    (hIso : QD.ItoIsometry.Stmt) (hstab : QD.Stability.Stmt)
    {cstar a b Cf Ck CU CV L₀ ε₀ : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hDL : DriftLiveAt cstar a b Cf Ck CU CV L₀ ε₀) (hCf : 0 < Cf) (hCU : 0 < CU) (hCV : 0 < CV) (hL₀ : 2 ≤ L₀)
    {ℓ ℓin : ℝ} (hL : L₀ ≤ ℓin) (hR : 0 < M8.radius ℓin) {μ δ : ℝ} (hμ0 : 0 < μ) (hμε : μ ≤ ε₀) (hμ16 : μ ≤ 1 / 16)
    (hμδ : 2 * μ < δ) {n : ℕ} (hΛ : IsCubeOfSide Λ n) (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j)
    (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 1 ≤ M) {E A' : ℝ} (hE : √(M8.finTime ℓ) * E ∈ Set.Icc a b) (hA' : A' < 2)
    (hre : |√(M8.finTime ℓ) * E| ≤ A') (hLA : 1024 / (4 - A' ^ 2) ≤ ℓin) (hE4 : (√(M8.finTime ℓ) * E) ^ 2 ≤ 4)
    (hδ : 0 < δ)
    (hlam : 1 / 2 + δ ≤ ‖(mscBoundary (√(M8.finTime ℓ) * E) * mscBoundary (√(M8.finTime ℓ) * E))⁻¹ - 1 / 2‖)
    {j : ℕ} (hj : j ≤ M8.jFin ℓ ℓin) (hηj : 0 < M8.eta ℓ j) (hη1j : M8.eta ℓ j ≤ 1) {sF : ℝ}
    (hs₀ : 1 / 2 ≤ M8.startTime ℓin) (hs₀F : M8.startTime ℓin < sF) (hsF1 : sF < 1) {qpol qstar qmax : ℕ}
    (hq1 : 1 ≤ qpol) (hqv : ((M : ℝ) * Λ.card) ^ (1 / (2 * (qpol : ℝ))) ≤ ℓin ^ (5 / 10 ^ 6 : ℝ))
    (hqs1 : 1 ≤ qstar) (hqs : qstar ≤ qmax) (hυ1 : ℓin ^ (-(4 / 100 : ℝ)) ≤ 1)
    (hβ : (4 * CU * M8.radius ℓin ^ 151 + CV * M8.radius ℓin ^ 154 + CV * M8.radius ℓin ^ 8) *
      ℓin ^ (-(4 / 100 : ℝ)) ≤ 1 / 16)
    (hpar : ItoSetup.ItoParams Λ M c ⟨√(M8.finTime ℓ) * E, M8.eta ℓ j⟩)
    {sa sb : ℝ≥0} (hab : sa ≤ sb) (hsa : M8.startTime ℓin ≤ sa) (hsb : (sb : ℝ) ≤ sF)
    {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {ℱ₂ : Filtration ℝ≥0 mΩ}
    {What W' : LatticeDirection M → ℝ≥0 → Ω → ℝ} {Ytilde : Ω → ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {N : Set Ω} (hN0 : P N = 0) (hBr : IsBrownianFamily P ℱ₂ W') (hWc : ∀ ω i, Continuous fun t => W' i t ω)
    {H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {D' : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {σ : Ω → ℝ≥0}
    (hσ : IsStoppingTime ℱ₂ (fun ω => (σ ω : WithTop ℝ≥0))) (hσb : ∀ ω, sa ≤ σ ω ∧ σ ω ≤ sb)
    (hH0 : Measurable[ℱ₂ sa] (H' sa)) (hHm : ∀ t, sa ≤ t → Measurable[ℱ₂ t] (H' t))
    (hHerm : ∀ t ω, (H' t ω).IsHermitian) (hHc : ∀ ω, Continuous fun t => H' t ω)
    (hform : ∀ t ω, H' t ω = H' sa ω +
      ∑ ι : CubeDirection Λ M, ((W' ι.toLattice t ω - W' ι.toLattice sa ω : ℝ) : ℂ) • direction (walkMatrix c Λ) ι)
    (hlive : ∀ ω t, sa ≤ t → t ≤ σ ω → ((t : ℝ), (H' t ω : Λ × Fin M → Λ × Fin M → ℂ),
      (D' ω : Λ × Fin M → Λ × Fin M → ℂ)) ∈ stretchF c E ℓ ℓin μ n sa sb)
    (Λobs : Finset (Fin 3 → ℤ)) {τ : Ω → ℝ≥0} (hτ : IsStoppingTime ℱ₂ fun ω => (τ ω : WithTop ℝ≥0))
    (hτb : ∀ ω, sa ≤ τ ω ∧ τ ω ≤ sb) {A : Set Ω} (hA : MeasurableSet[ℱ₂ sa] A)
    (hoff : ∀ ω ∈ A, ω ∉ N → ∀ s, H' s ω = freePath (walkMatrix c Λ) ℓ ℓin What Ytilde sa s ω)
    {t : ℝ≥0} (hst : sa ≤ t) (htb : t ≤ sb) :
    let V : ℝ≥0 → Ω → ℝ := fun s ω => stretchVal c Λobs Cf (M8.eta ℓ j) ⟨√(M8.finTime ℓ) * E, M8.eta ℓ j⟩ s
      (freePath (walkMatrix c Λ) ℓ ℓin What Ytilde sa s ω)
    Integrable (A.indicator fun ω => if t ≤ min (σ ω) (τ ω) then V t ω else 0) P ∧
    Integrable (A.indicator fun ω => V (min t (min (σ ω) (τ ω))) ω) P ∧
    ∀ B, (∀ s, sa < s → s ≤ t →
        ∫ ω, A.indicator (fun ω => if s ≤ min (σ ω) (τ ω) then V s ω else 0) ω ∂P ≤ B) →
      ∫ ω, A.indicator (fun ω => V (min t (min (σ ω) (τ ω))) ω) ω ∂P ≤ ∫ ω, A.indicator (V sa) ω ∂P +
        (timeIntegral (stretchDrift Cf Ck (M8.radius ℓin) (M8.eta ℓ j) Λobs.card) sa t +
          B * timeIntegral (stretchRate Cf ((4 * CU * M8.radius ℓin ^ 151 + CV * M8.radius ℓin ^ 154 +
            CV * M8.radius ℓin ^ 8) * ℓin ^ (-(4 / 100 : ℝ))) (M8.eta ℓ j)) sa t) := by
  intro V
  have hM0 : 0 < M := hM
  have hℓ0 : 0 < ℓin := by linarith
  have hb1 : (sb : ℝ) ≤ 1 := hsb.trans hsF1.le
  have hσm : Measurable σ := measurable_of_le_fin hσ fun ω => (hσb ω).2
  have hτm : Measurable τ := measurable_of_le_fin hτ fun ω => (hτb ω).2
  have hρ : IsStoppingTime ℱ₂ fun ω => ((min (σ ω) (τ ω) : ℝ≥0) : WithTop ℝ≥0) := by
    have h := hσ.min hτ
    simpa only [WithTop.coe_min] using h
  have hI := itoSetup_of_stretchF hstab hc0 hc1 hbox hc hdeg hM0 hR hA' hre hLA hE4 hδ hlam hμδ (by linarith) hab
    hsa hb1 hBr hWc hσ hσb hH0 hHm hHerm hHc hform hlive hj hηj hη1j
  have hlivej : ∀ ω t, sa ≤ t → t ≤ σ ω → ((t : ℝ), (H' t ω : Λ × Fin M → Λ × Fin M → ℂ),
      (D' ω : Λ × Fin M → Λ × Fin M → ℂ)) ∈ goodSetJ c E ℓ ℓin μ n sa sb j := fun ω t h1 h2 =>
    mem_stretchF.1 (hlive ω t h1 h2) j hj
  obtain ⟨K, -, -, -, hV, -⟩ := stretch_bounds hstab hc0 hc1 hbox hc hdeg hM0 hA' hre hηj hη1j hLA
    (by linarith : μ ≤ 1 / 4) hsa hb1 Λobs hCf.le (fun ω => (hσb ω).2) hlivej
  have hφV : ∀ ω ∈ A, ω ∉ N → ∀ s, sa ≤ s → s ≤ sb →
      phiPath (QD.indicator Λobs) Cf (1 + M8.eta ℓ j) (walkMatrix c Λ) ⟨√(M8.finTime ℓ) * E, M8.eta ℓ j⟩ H'
        (branchProc c sa sb ⟨√(M8.finTime ℓ) * E, M8.eta ℓ j⟩ H') s ω = V s ω := fun ω hω hN s h1 h2 => by
    rw [phiPath_eq_stretchVal h1 h2, hoff ω hω hN]
  obtain ⟨hi1, hi2⟩ := integrable_pack hN0 (ℱ₂.le sa A hA)
    (measurable_phiPath_clamp hI (QD.indicator Λobs) Cf (1 + M8.eta ℓ j)) hσm hτm (fun ω => (hσb ω).1)
    (fun ω => (hτb ω).1) hV hφV hst htb
  refine ⟨hi1, hi2, fun B hB => transport_pack hN0 hφV (fun ω => le_min (hσb ω).1 (hτb ω).1) hst htb
    (fun hB' => ?_) hB⟩
  exact stretch_good hIto hFormula hEx hIso hstab hc0 hc1 hDL hCf hCU hCV hL₀ hL hμ0 hμε hμ16 hΛ hbox hc hdeg
    hM hE hηj hη1j hA' hre hLA hs₀ hs₀F hsF1 le_rfl hq1 hqv hqs1 hqs (Real.rpow_pos_of_pos hℓ0 _) hυ1 hβ
    hpar hsa hsb hI hlivej Λobs hρ (fun ω => le_min (hσb ω).1 (hτb ω).1) (fun ω => min_le_left _ _) hA hst
    htb hB'

/-- **One stretch: its stop, its values and the stretch bound** (see the module docstring). -/
theorem stretch_pack (hIto : QD.M2Ito.Stmt) (hFormula : QD.ItoFormula.Stmt) (hEx : QD.ItoIntegralExists.Stmt)
    (hIso : QD.ItoIsometry.Stmt) (hstab : QD.Stability.Stmt)
    {cstar a b Cf Ck CU CV L₀ ε₀ : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hDL : DriftLiveAt cstar a b Cf Ck CU CV L₀ ε₀) (hCf : 0 < Cf) (hCU : 0 < CU) (hCV : 0 < CV) (hL₀ : 2 ≤ L₀)
    {ℓ ℓin : ℝ} (hL : L₀ ≤ ℓin) (hR : 0 < M8.radius ℓin) {μ δ : ℝ} (hμ0 : 0 < μ) (hμε : μ ≤ ε₀) (hμ16 : μ ≤ 1 / 16)
    (hμδ : 2 * μ < δ) {n : ℕ} (hΛ : IsCubeOfSide Λ n) (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j)
    (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 1 ≤ M) {E A' : ℝ} (hE : √(M8.finTime ℓ) * E ∈ Set.Icc a b) (hA' : A' < 2)
    (hre : |√(M8.finTime ℓ) * E| ≤ A') (hLA : 1024 / (4 - A' ^ 2) ≤ ℓin) (hE4 : (√(M8.finTime ℓ) * E) ^ 2 ≤ 4)
    (hδ : 0 < δ)
    (hlam : 1 / 2 + δ ≤ ‖(mscBoundary (√(M8.finTime ℓ) * E) * mscBoundary (√(M8.finTime ℓ) * E))⁻¹ - 1 / 2‖)
    (hη : ∀ j, 0 < M8.eta ℓ j) (hη1 : ∀ j ≤ M8.jFin ℓ ℓin, M8.eta ℓ j ≤ 1) {sF : ℝ}
    (hs₀ : 1 / 2 ≤ M8.startTime ℓin) (hs₀F : M8.startTime ℓin < sF) (hsF1 : sF < 1) {qpol qstar qmax : ℕ}
    (hq1 : 1 ≤ qpol) (hqv : ((M : ℝ) * Λ.card) ^ (1 / (2 * (qpol : ℝ))) ≤ ℓin ^ (5 / 10 ^ 6 : ℝ))
    (hqs1 : 1 ≤ qstar) (hqs : qstar ≤ qmax) (hυ1 : ℓin ^ (-(4 / 100 : ℝ)) ≤ 1)
    (hβ : (4 * CU * M8.radius ℓin ^ 151 + CV * M8.radius ℓin ^ 154 + CV * M8.radius ℓin ^ 8) *
      ℓin ^ (-(4 / 100 : ℝ)) ≤ 1 / 16)
    (hpar : ∀ j ≤ M8.jFin ℓ ℓin, ItoSetup.ItoParams Λ M c ⟨√(M8.finTime ℓ) * E, M8.eta ℓ j⟩)
    {sa sb : ℝ≥0} (hab : sa ≤ sb) (hsa : M8.startTime ℓin ≤ sa) (hsb : (sb : ℝ) ≤ sF)
    {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {ℱ₂ : Filtration ℝ≥0 mΩ}
    {What W' : LatticeDirection M → ℝ≥0 → Ω → ℝ} {Ytilde : Ω → ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {N : Set Ω} (hN0 : P N = 0) (hBr : IsBrownianFamily P ℱ₂ W') (hWc : ∀ ω i, Continuous fun t => W' i t ω)
    (hdata : ∀ F : Set (StateSpace Λ M), IsClosed F → ∀ ωp, ωp ∉ N →
      ((sa : ℝ), (M8.comparisonPath ℓ ℓin (hatPath (walkMatrix c Λ) What ωp) (Ytilde ωp) sa :
        Λ × Fin M → Λ × Fin M → ℂ),
        (hatPath (walkMatrix c Λ) What ωp (M8.startTime ℓin) : Λ × Fin M → Λ × Fin M → ℂ)) ∈ F →
      ∃ (H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (D' : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
        (σ : Ω → ℝ≥0),
        IsStoppingTime ℱ₂ (fun ω => (σ ω : WithTop ℝ≥0)) ∧ (∀ ω, sa ≤ σ ω ∧ σ ω ≤ sb) ∧
        Measurable[ℱ₂ sa] (H' sa) ∧ (∀ t, sa ≤ t → Measurable[ℱ₂ t] (H' t)) ∧
        Measurable[ℱ₂ sa] D' ∧ (∀ t ω, (H' t ω).IsHermitian) ∧ (∀ ω, (D' ω).IsHermitian) ∧
        (∀ ω, Continuous fun t => H' t ω) ∧
        (∀ t ω, H' t ω = H' sa ω +
          ∑ ι : CubeDirection Λ M, ((W' ι.toLattice t ω - W' ι.toLattice sa ω : ℝ) : ℂ) • direction (walkMatrix c Λ) ι) ∧
        (∀ ω t, sa ≤ t → t ≤ σ ω → ((t : ℝ), (H' t ω : Λ × Fin M → Λ × Fin M → ℂ),
          (D' ω : Λ × Fin M → Λ × Fin M → ℂ)) ∈ F) ∧
        ∀ ω, ω ∉ N → ∀ s, sa ≤ s → s ≤ sb →
          (∀ t, sa ≤ t → t ≤ s → ((t : ℝ), (freePath (walkMatrix c Λ) ℓ ℓin What Ytilde sa t ω :
            Λ × Fin M → Λ × Fin M → ℂ),
            (hatPath (walkMatrix c Λ) What ω (M8.startTime ℓin) : Λ × Fin M → Λ × Fin M → ℂ)) ∈ F) →
          s ≤ σ ω ∧ D' ω = hatPath (walkMatrix c Λ) What ω (M8.startTime ℓin) ∧
            ∀ t, H' t ω = freePath (walkMatrix c Λ) ℓ ℓin What Ytilde sa t ω)
    (Λobs : Finset (Fin 3 → ℤ)) {τ : Ω → ℝ≥0} (hτ : IsStoppingTime ℱ₂ fun ω => (τ ω : WithTop ℝ≥0))
    (hτb : ∀ ω, sa ≤ τ ω ∧ τ ω ≤ sb) {A : Set Ω} (hA : MeasurableSet[ℱ₂ sa] A)
    (hAF : ∀ ω ∈ A, ω ∉ N →
      ((sa : ℝ), (M8.comparisonPath ℓ ℓin (hatPath (walkMatrix c Λ) What ω) (Ytilde ω) sa :
        Λ × Fin M → Λ × Fin M → ℂ),
        (hatPath (walkMatrix c Λ) What ω (M8.startTime ℓin) : Λ × Fin M → Λ × Fin M → ℂ)) ∈
        stretchF c E ℓ ℓin μ n sa sb) :
    ∃ ρ : Ω → ℝ≥0, IsStoppingTime ℱ₂ (fun ω => (ρ ω : WithTop ℝ≥0)) ∧ (∀ ω, sa ≤ ρ ω ∧ ρ ω ≤ τ ω) ∧
      (∀ ω ∈ A, ω ∉ N → (∀ t, sa ≤ t → t ≤ τ ω → ((t : ℝ),
          (freePath (walkMatrix c Λ) ℓ ℓin What Ytilde sa t ω : Λ × Fin M → Λ × Fin M → ℂ),
          (hatPath (walkMatrix c Λ) What ω (M8.startTime ℓin) : Λ × Fin M → Λ × Fin M → ℂ)) ∈
          stretchF c E ℓ ℓin μ n sa sb) → ρ ω = τ ω) ∧
      (∀ ω ∈ A, ω ∉ N → ∀ t, sa ≤ t → t ≤ ρ ω → ((t : ℝ),
          (freePath (walkMatrix c Λ) ℓ ℓin What Ytilde sa t ω : Λ × Fin M → Λ × Fin M → ℂ),
          (hatPath (walkMatrix c Λ) What ω (M8.startTime ℓin) : Λ × Fin M → Λ × Fin M → ℂ)) ∈
          stretchF c E ℓ ℓin μ n sa sb) ∧
      ∀ j ≤ M8.jFin ℓ ℓin, ∀ t, sa ≤ t → t ≤ sb →
        let V : ℝ≥0 → Ω → ℝ := fun s ω => stretchVal c Λobs Cf (M8.eta ℓ j) ⟨√(M8.finTime ℓ) * E, M8.eta ℓ j⟩ s
          (freePath (walkMatrix c Λ) ℓ ℓin What Ytilde sa s ω)
        Integrable (A.indicator fun ω => if t ≤ ρ ω then V t ω else 0) P ∧
        Integrable (A.indicator fun ω => V (min t (ρ ω)) ω) P ∧
        ∀ B, 0 ≤ B → (∀ s, sa < s → s ≤ t → ∫ ω, A.indicator (fun ω => if s ≤ ρ ω then V s ω else 0) ω ∂P ≤ B) →
          ∫ ω, A.indicator (fun ω => V (min t (ρ ω)) ω) ω ∂P ≤ ∫ ω, A.indicator (V sa) ω ∂P +
            (timeIntegral (stretchDrift Cf Ck (M8.radius ℓin) (M8.eta ℓ j) Λobs.card) sa t +
              B * timeIntegral (stretchRate Cf ((4 * CU * M8.radius ℓin ^ 151 + CV * M8.radius ℓin ^ 154 +
                CV * M8.radius ℓin ^ 8) * ℓin ^ (-(4 / 100 : ℝ))) (M8.eta ℓ j)) sa t) := by
  classical
  have hM0 : 0 < M := hM
  have hℓ0 : 0 < ℓin := by linarith
  have hb1 : (sb : ℝ) ≤ 1 := hsb.trans hsF1.le
  have hsab : (sa : ℝ) ≤ sb := NNReal.coe_le_coe.2 hab
  have hs01 : 0 ≤ M8.startTime ℓin ∧ M8.startTime ℓin ≤ 1 := ⟨by linarith, by linarith⟩
  have hFc : IsClosed (stretchF (Λ := Λ) (M := M) c E ℓ ℓin μ n sa sb) :=
    isClosed_stretchF hc0 hc hdeg hM0 hR hη hE4 hδ hlam hs01 n hb1
  have hβ0 : 0 ≤ (4 * CU * M8.radius ℓin ^ 151 + CV * M8.radius ℓin ^ 154 + CV * M8.radius ℓin ^ 8) *
      ℓin ^ (-(4 / 100 : ℝ)) := by
    have := Real.rpow_pos_of_pos hℓ0 (-(4 / 100 : ℝ))
    positivity
  -- the drift terms are nonnegative (for the case `A ⊆ N`)
  have hD0 : ∀ j ≤ M8.jFin ℓ ℓin, ∀ t, sa ≤ t → t ≤ sb → ∀ B, 0 ≤ B →
      0 ≤ timeIntegral (stretchDrift Cf Ck (M8.radius ℓin) (M8.eta ℓ j) Λobs.card) sa t +
        B * timeIntegral (stretchRate Cf ((4 * CU * M8.radius ℓin ^ 151 + CV * M8.radius ℓin ^ 154 +
          CV * M8.radius ℓin ^ 8) * ℓin ^ (-(4 / 100 : ℝ))) (M8.eta ℓ j)) sa t := by
    intro j _ t hst htb B hB0
    have ht1 : 0 < 1 - (t : ℝ) + M8.eta ℓ j := by
      have : (t : ℝ) ≤ sb := NNReal.coe_le_coe.2 htb
      linarith [hη j]
    exact add_nonneg (timeIntegral_nonneg hst fun s hs => (stretchDrift_bounds hCf.le hs ht1).1)
      (mul_nonneg hB0 (timeIntegral_nonneg hst fun s hs => (stretchRate_bounds hCf.le hβ0 hs ht1).1))
  by_cases hex : ∃ ωp, ωp ∉ N ∧ ((sa : ℝ), (M8.comparisonPath ℓ ℓin (hatPath (walkMatrix c Λ) What ωp) (Ytilde ωp) sa :
        Λ × Fin M → Λ × Fin M → ℂ),
      (hatPath (walkMatrix c Λ) What ωp (M8.startTime ℓin) : Λ × Fin M → Λ × Fin M → ℂ)) ∈ stretchF c E ℓ ℓin μ n sa sb
  · obtain ⟨ωp, hpN, hpF⟩ := hex
    obtain ⟨H', D', σ, hσ, hσb, hH0, hHm, -, hHerm, -, hHc, hform, hlive, hfree⟩ := hdata _ hFc ωp hpN hpF
    have hρ : IsStoppingTime ℱ₂ fun ω => ((min (σ ω) (τ ω) : ℝ≥0) : WithTop ℝ≥0) := by
      have h := hσ.min hτ
      simpa only [WithTop.coe_min] using h
    -- off `N`, on `A`, the input of the stretch is the free path
    have hoff : ∀ ω ∈ A, ω ∉ N → ∀ s, H' s ω = freePath (walkMatrix c Λ) ℓ ℓin What Ytilde sa s ω := fun ω hω hN =>
      (hfree ω hN sa le_rfl hab fun t h1 h2 => by
        rw [le_antisymm h2 h1, freePath_start]
        exact hAF ω hω hN).2.2
    refine ⟨fun ω => min (σ ω) (τ ω), hρ, fun ω => ⟨le_min (hσb ω).1 (hτb ω).1, min_le_right _ _⟩,
      fun ω _ hN hF' => min_eq_right (hfree ω hN (τ ω) (hτb ω).1 (hτb ω).2 hF').1, fun ω hω hN t h1 h2 => ?_,
      fun j hj t hst htb => ?_⟩
    · have hD : D' ω = hatPath (walkMatrix c Λ) What ω (M8.startTime ℓin) :=
        (hfree ω hN sa le_rfl hab fun t h1 h2 => by
          rw [le_antisymm h2 h1, freePath_start]
          exact hAF ω hω hN).2.1
      have h := hlive ω t h1 (h2.trans (min_le_left _ _))
      rwa [hoff ω hω hN t, hD] at h
    obtain ⟨h1, h2, h3⟩ := stretch_pack_good hIto hFormula hEx hIso hstab hc0 hc1 hDL hCf hCU hCV hL₀ hL hR hμ0 hμε
      hμ16 hμδ hΛ hbox hc hdeg hM hE hA' hre hLA hE4 hδ hlam hj (hη j) (hη1 j hj) hs₀ hs₀F hsF1 hq1 hqv hqs1 hqs hυ1
      hβ (hpar j hj) hab hsa hsb hN0 hBr hWc hσ hσb hH0 hHm hHerm hHc hform hlive Λobs hτ hτb hA hoff hst htb
    exact ⟨h1, h2, fun B _ hB => h3 B hB⟩
  · have hAN : A ⊆ N := fun ω hω => by
      by_contra hN
      exact hex ⟨ω, hN, hAF ω hω hN⟩
    refine ⟨τ, hτ, fun ω => ⟨(hτb ω).1, le_rfl⟩, fun _ _ _ _ => rfl, fun ω hω hN => absurd (hAN hω) hN,
      fun j hj t hst htb => ?_⟩
    intro V
    refine ⟨integrable_indicator_of_subset hN0 hAN _, integrable_indicator_of_subset hN0 hAN _, fun B hB0 _ => ?_⟩
    rw [integral_indicator_eq_zero_of_subset hN0 hAN, integral_indicator_eq_zero_of_subset hN0 hAN, zero_add]
    exact hD0 j hj t hst htb B hB0

end QD.M8Square
