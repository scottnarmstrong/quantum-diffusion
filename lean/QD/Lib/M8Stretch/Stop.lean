module

public import QD.Lib.M8Stretch.StopProc
public import QD.Lib.M8Stretch.StopPath
public import QD.Lib.M8Stretch.StopBranch
public import QD.Defs.M8.Stopping

/-!
# `QD.Lib.M8Stretch`: the stop on one stretch `[s_a, s_b]` between consecutive correction times

proof of Lemma 13.8 applies Lemma 7.12 and Lemma 7.13 on a stretch `[s_a, s_b)` between consecutive correction
times; their hypotheses are pathwise (every `ω`) for a stopping time of the filtration of a Brownian family. They are met by the
following route, with the stop of §13 (§13.2).

**Names (for the parts (C), (D), (E)).**
* `hatPath S Ŵ ω` (the statement's `Ĥ` at one sample), `corrConst` (`C = H'_{s_a} - Ĥ_{s_a}`, known at `s_a`: `measurable_corrConst`),
  `freePath` (`Ĥ_t + C`, the path on the stretch: `comparisonPath_stretch`).
* `exists_stretchStop`: the regularized family `W' = 1_{Nᶜ} Ŵ` (`QD.Lib.RegularStop.exists_regular`, Brownian for
  `ℱ₂ = (ℱ'ᴺ)₊`, continuous for every `ω`, `= Ŵ` off the null set `N`); then, for every closed set `F` of states
  `(t, H, Ĥ_{s₀})` and a path `ω_p ∉ N` starting in `F`, an input `H'` (Hermitian, known at `s_a`, adapted from `s_a` on,
  continuous, the Brownian formula from `s_a` with `W'`), a frozen matrix `D'` (Hermitian, known at `s_a`) and an `ℱ₂`-stopping time
  `σ ∈ [s_a, s_b]` (`exitNN` of `F` patched to `s_a` on `K = Gᶜ ∪ N`, `QD.Lib.RegularStop.isStoppingTime_patch`,
  `isStoppingTime_exitNN`), with the state in `F` up to `σ` for every `ω`, and off `N`: `D' = Ĥ_{s₀}`, `H' = freePath`, and `σ ≥ s`
  wherever `freePath` stays in `F` on `[s_a, s]` (machinery: `exists_patchedStop` in `StopProc`).
* `le_stop_of_reached`: **`σ ≥ t` on the reached samples off `N`** (`M8.IsReachedRight` at `t ∈ (s_a, s_b)`), for a set `F` that
  contains the states at which the clauses of the stop hold (`clauses_of_reached`); there also `H'_u` is the comparison path on
  `[s_a, s_b)` and `D' = Ĥ_{s₀}`.
* `branchProc_facts`: the branch process `g = branchProc c s_a s_b z H'` (`StopBranch`) is adapted and continuous on `[s_a, σ]` when
  `F` carries the branch with the bounds of the evolution; `branchProc_eq_of_upper` identifies the statement's `g_a`, `g_t`, `g'`
  with it (`QD.Lib.BranchSel.branchSel_eq`, uniqueness of the branch by Proposition 5.1).
* Hermitian facts: `isHermitian_Ytilde`, `isHermitian_comparisonPath`, `isHermitian_hermitianBM`.
-/

@[expose] public section

open MeasureTheory Filter Set Topology
open scoped Matrix NNReal

namespace QD.Lib.M8Stretch

open QD.Lib.RegularStop QD.Lib.BranchSel

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The statement's path `Ĥ_s = hermitianBM S Ŵ s` at one sample, as a function of real time. -/
noncomputable def hatPath {Ω : Type} (S : Matrix Λ Λ ℝ) (What : LatticeDirection M → ℝ≥0 → Ω → ℝ) (ω : Ω) :
    ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  fun s => hermitianBM S What s.toNNReal ω

/-- The constant `C = H'_{s_a} - Ĥ_{s_a}` of the stretch starting at `s_a`. -/
noncomputable def corrConst {Ω : Type} (S : Matrix Λ Λ ℝ) (ℓ ℓin : ℝ) (What : LatticeDirection M → ℝ≥0 → Ω → ℝ)
    (Ytilde : Ω → ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (sa : ℝ) (ω : Ω) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  M8.comparisonPath ℓ ℓin (hatPath S What ω) (Ytilde ω) sa - hatPath S What ω sa

/-- The path `Ĥ_t + C` on the stretch starting at `s_a`. -/
noncomputable def freePath {Ω : Type} (S : Matrix Λ Λ ℝ) (ℓ ℓin : ℝ) (What : LatticeDirection M → ℝ≥0 → Ω → ℝ)
    (Ytilde : Ω → ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (sa : ℝ) (t : ℝ≥0) (ω : Ω) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  hermitianBM S What t ω + corrConst S ℓ ℓin What Ytilde sa ω

lemma hatPath_coe {Ω : Type} (S : Matrix Λ Λ ℝ) (What : LatticeDirection M → ℝ≥0 → Ω → ℝ) (ω : Ω) (t : ℝ≥0) :
    hatPath S What ω t = hermitianBM S What t ω := by
  simp only [hatPath, Real.toNNReal_coe]

lemma measurable_hermitianBM {Ω : Type} {m : MeasurableSpace Ω} (S : Matrix Λ Λ ℝ)
    {What : LatticeDirection M → ℝ≥0 → Ω → ℝ} {t : ℝ≥0} (hW : ∀ i, Measurable[m] (What i t)) :
    Measurable[m] fun ω => hermitianBM S What t ω := by
  refine @Measurable.of_eval_matrix _ _ ℂ _ Ω m _ fun a b => ?_
  simp only [hermitianBM, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact Finset.measurable_sum _ fun ι _ => (Complex.measurable_ofReal.comp (hW _)).mul_const _

lemma hermitianBM_sub {Ω : Type} (S : Matrix Λ Λ ℝ) (What : LatticeDirection M → ℝ≥0 → Ω → ℝ) (sa t : ℝ≥0) (ω : Ω) :
    hermitianBM S What t ω = hermitianBM S What sa ω +
      ∑ ι : CubeDirection Λ M, ((What ι.toLattice t ω - What ι.toLattice sa ω : ℝ) : ℂ) • direction S ι :=
  QD.Lib.M6Path.input_sub S _ _

/-- The matrices as plain functions (the states of the stop live in `ℝ × (n → n → ℂ) × (n → n → ℂ)`). -/
abbrev StateSpace (Λ : Finset (Fin 3 → ℤ)) (M : ℕ) : Type :=
  ℝ × (Λ × Fin M → Λ × Fin M → ℂ) × (Λ × Fin M → Λ × Fin M → ℂ)

/-- **The stop on one stretch.** See the module docstring. -/
theorem exists_stretchStop (haug : QD.AugmentBrownian.Stmt) (hrc : QD.BrownianRightCont.Stmt)
    (hex : QD.ExitStopping.Stmt) (S : Matrix Λ Λ ℝ) {ℓ ℓin : ℝ} (hL : 1 ≤ ℓin) (hLℓ : ℓin ≤ ℓ) {Ω : Type}
    {mΩ : MeasurableSpace Ω} {P' : Measure Ω} {ℱ' : Filtration ℝ≥0 mΩ} {What : LatticeDirection M → ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianFamily P' ℱ' What) {Ytilde : Ω → ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hY : ∀ s' : ℝ≥0, Measurable[ℱ' s'] fun ω => Ytilde ω (s' : ℝ))
    (hYH : ∀ ω s, M8.IsCorrectionTime ℓ ℓin s → (Ytilde ω s).IsHermitian) {sa sb : ℝ≥0} (hab : sa ≤ sb)
    (hs0 : M8.startTime ℓin ≤ sa) :
    ∃ (N : Set Ω) (W' : LatticeDirection M → ℝ≥0 → Ω → ℝ), MeasurableSet N ∧ P' N = 0 ∧
      IsBrownianFamily P' (filt₂ P' ℱ') W' ∧ (∀ ω i, Continuous fun t => W' i t ω) ∧
      (∀ ω, ω ∉ N → ∀ i t, W' i t ω = What i t ω) ∧
      ∀ F : Set (StateSpace Λ M), IsClosed F → ∀ ωp, ωp ∉ N →
      ((sa : ℝ), (M8.comparisonPath ℓ ℓin (hatPath S What ωp) (Ytilde ωp) sa : Λ × Fin M → Λ × Fin M → ℂ),
        (hatPath S What ωp (M8.startTime ℓin) : Λ × Fin M → Λ × Fin M → ℂ)) ∈ F →
      ∃ (H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (D' : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
        (σ : Ω → ℝ≥0),
        IsStoppingTime (filt₂ P' ℱ') (fun ω => (σ ω : WithTop ℝ≥0)) ∧ (∀ ω, sa ≤ σ ω ∧ σ ω ≤ sb) ∧
        Measurable[filt₂ P' ℱ' sa] (H' sa) ∧ (∀ t, sa ≤ t → Measurable[filt₂ P' ℱ' t] (H' t)) ∧
        Measurable[filt₂ P' ℱ' sa] D' ∧ (∀ t ω, (H' t ω).IsHermitian) ∧ (∀ ω, (D' ω).IsHermitian) ∧
        (∀ ω, Continuous fun t => H' t ω) ∧
        (∀ t ω, H' t ω = H' sa ω +
          ∑ ι : CubeDirection Λ M, ((W' ι.toLattice t ω - W' ι.toLattice sa ω : ℝ) : ℂ) • direction S ι) ∧
        (∀ ω t, sa ≤ t → t ≤ σ ω → ((t : ℝ), (H' t ω : Λ × Fin M → Λ × Fin M → ℂ),
          (D' ω : Λ × Fin M → Λ × Fin M → ℂ)) ∈ F) ∧
        ∀ ω, ω ∉ N → ∀ s, sa ≤ s → s ≤ sb →
          (∀ t, sa ≤ t → t ≤ s → ((t : ℝ), (freePath S ℓ ℓin What Ytilde sa t ω : Λ × Fin M → Λ × Fin M → ℂ),
            (hatPath S What ω (M8.startTime ℓin) : Λ × Fin M → Λ × Fin M → ℂ)) ∈ F) →
          s ≤ σ ω ∧ D' ω = hatPath S What ω (M8.startTime ℓin) ∧ ∀ t, H' t ω = freePath S ℓ ℓin What Ytilde sa t ω := by
  obtain ⟨N, hNm, hN0, hBr, hWc, hoff⟩ := exists_regular haug hrc hW
  refine ⟨N, _, hNm, hN0, hBr, hWc, hoff, fun F hF ωp hpN hpF => ?_⟩
  set W' : LatticeDirection M → ℝ≥0 → Ω → ℝ := fun i t => Nᶜ.indicator (What i t) with hW'
  set ℱ₂ := filt₂ P' ℱ' with hℱ₂
  have hH : ∀ ω s, (hatPath S What ω s).IsHermitian := fun ω s => isHermitian_hermitianBM S What _ ω
  have hHc : ∀ ω s, (M8.comparisonPath ℓ ℓin (hatPath S What ω) (Ytilde ω) s).IsHermitian := fun ω s =>
    isHermitian_comparisonPath hL (hH ω) (hYH ω) s
  -- the start input and the frozen matrix, known at `s_a`
  let H₀ : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ω => M8.comparisonPath ℓ ℓin (hatPath S What ω) (Ytilde ω) sa
  let D : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ω => hatPath S What ω (M8.startTime ℓin)
  have hH₀e : ∀ ω, H₀ ω = hermitianBM S What sa ω + corrConst S ℓ ℓin What Ytilde sa ω := fun ω => by
    simp only [H₀, corrConst, hatPath_coe, add_sub_cancel]
  have hH₀m : Measurable[ℱ₂ sa] H₀ := by
    have h1 : Measurable[ℱ' sa] fun ω => hermitianBM S What sa ω := measurable_hermitianBM S fun i => hW.2.2.2.1 i sa
    have h2 : Measurable[ℱ' sa] fun ω => corrConst S ℓ ℓin What Ytilde sa ω := measurable_corrConst ℱ' hL hLℓ hY sa
    have e : H₀ = fun ω => hermitianBM S What sa ω + corrConst S ℓ ℓin What Ytilde sa ω := funext hH₀e
    rw [e]
    refine (@Measurable.of_eval_matrix _ _ ℂ _ Ω (ℱ' sa) _ fun a b => ?_).mono (le_filt₂ P' ℱ' sa) le_rfl
    exact (@Measurable.eval_matrix _ _ ℂ _ Ω (ℱ' sa) a b _ h1).add (@Measurable.eval_matrix _ _ ℂ _ Ω (ℱ' sa) a b _ h2)
  have hs0' : (M8.startTime ℓin).toNNReal ≤ sa := Real.toNNReal_le_iff_le_coe.2 hs0
  have hDm : Measurable[ℱ₂ sa] D :=
    ((measurable_hermitianBM S fun i => hW.2.2.2.1 i _).mono (ℱ'.mono hs0') le_rfl).mono (le_filt₂ P' ℱ' sa) le_rfl
  have hWm : ∀ (ι : CubeDirection Λ M) t, Measurable[ℱ₂ t] (W' ι.toLattice t) := fun ι t => hBr.2.2.2.1 _ t
  obtain ⟨H', D', σ, hσ, hσb, hHm, hD'm, hH'c, hform, hstart, hlive, hfree⟩ :=
    exists_patchedStop hex (P := P') (ℱ := ℱ') (W := fun (ι : CubeDirection Λ M) t ω => W' ι.toLattice t ω) hWm
      (fun ω ι => hWc ω ι.toLattice) (direction S) hab hH₀m hDm hNm hN0 hF hpN hpF
  have hHsa : ∀ ω, (H' sa ω).IsHermitian := fun ω => by
    rcases hstart ω with h | h <;> rw [h.1] <;> exact hHc _ _
  refine ⟨H', D', σ, hσ, hσb, hHm sa le_rfl, hHm, hD'm, fun t ω => ?_, fun ω => ?_, hH'c, hform, hlive,
    fun ω hω s hs hsb hF' => ?_⟩
  · rw [hform t ω]
    exact (hHsa ω).add (QD.Lib.M6Path.isHermitian_input S fun ι => W' ι.toLattice t ω - W' ι.toLattice sa ω)
  · rcases hstart ω with h | h <;> rw [h.2] <;> exact hH _ _
  · -- off `N` the unpatched input is the free path
    have e : ∀ t, freeInput H₀ sa (fun (ι : CubeDirection Λ M) t ω => W' ι.toLattice t ω) (direction S) t ω =
        freePath S ℓ ℓin What Ytilde sa t ω := fun t => by
      simp only [freeInput, freePath, hH₀e, hW', hoff ω hω, hermitianBM_sub S What sa t ω]
      abel
    obtain ⟨h1, h2, h3⟩ := hfree ω hω s hs hsb fun t ht hts => by rw [e t]; exact hF' t ht hts
    exact ⟨h1, h2, fun t => (h3 t).trans (e t)⟩

variable {S : Matrix Λ Λ ℝ} {𝒬 : Matrix Λ Λ ℂ} {Cpr qin μ₀ μ E ℓ ℓin : ℝ} {Λobs : Finset (Fin 3 → ℤ)} {qpol qstar : ℕ}

/-- **The stop is not before a reached time.** Off `N` (where `exists_stretchStop` gives `hoffω`), at a sample whose right side of
`t ∈ (s_a, s_b)` is reached, if `F` contains every state at which the clauses of the stop hold (with the top order of `s_a`), then
`σ ≥ t`, the frozen matrix is `Ĥ_{s₀}` and the input is the comparison path on `[s_a, s_b)`. -/
theorem le_stop_of_reached {Ω : Type} {What : LatticeDirection M → ℝ≥0 → Ω → ℝ}
    {Ytilde : Ω → ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₀ : Ω → ℕ → Λ → ℂ} (hL : 1 ≤ ℓin)
    (hYH : ∀ ω s, M8.IsCorrectionTime ℓ ℓin s → (Ytilde ω s).IsHermitian) {sa sb : ℝ≥0}
    (hcons : ∀ s', M8.IsCorrectionTime ℓ ℓin s' → ¬ ((sa : ℝ) < s' ∧ s' < sb)) (hs0 : M8.startTime ℓin ≤ sa)
    {F : Set (StateSpace Λ M)}
    (hF : ∀ (u : ℝ≥0) (A A₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g0 : ℕ → Λ → ℂ), sa ≤ u → (u : ℝ) < sb →
      A.IsHermitian → A₀.IsHermitian → M8.InitialEstimate S 𝒬 Cpr qin μ₀ E ℓ ℓin Λobs A₀ →
      (∀ j ≤ M8.jFin ℓ ℓin, IsUpperSolution A₀ S (M8.startTime ℓin) (M8.param E ℓ j) (g0 j)) →
      M8.StopClausesAt S 𝒬 E ℓ ℓin μ qpol qstar A₀ g0 u A (M8.qMax qstar (M8.correctionsAfter ℓ ℓin sa)) →
      ((u : ℝ), (A : Λ × Fin M → Λ × Fin M → ℂ), (A₀ : Λ × Fin M → Λ × Fin M → ℂ)) ∈ F)
    {ω : Ω} {σω : ℝ≥0} {Dω : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {Hω : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hoffω : ∀ s, sa ≤ s → s ≤ sb →
      (∀ t, sa ≤ t → t ≤ s → ((t : ℝ), (freePath S ℓ ℓin What Ytilde sa t ω : Λ × Fin M → Λ × Fin M → ℂ),
        (hatPath S What ω (M8.startTime ℓin) : Λ × Fin M → Λ × Fin M → ℂ)) ∈ F) →
      s ≤ σω ∧ Dω = hatPath S What ω (M8.startTime ℓin) ∧ ∀ t, Hω t = freePath S ℓ ℓin What Ytilde sa t ω)
    {t : ℝ} (hsat : (sa : ℝ) < t) (htb : t < sb)
    (hR : M8.IsReachedRight S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar (hatPath S What ω) (Ytilde ω) (g₀ ω) t) :
    t ≤ σω ∧ Dω = hatPath S What ω (M8.startTime ℓin) ∧
      ∀ u : ℝ≥0, sa ≤ u → (u : ℝ) < sb → Hω u = M8.comparisonPath ℓ ℓin (hatPath S What ω) (Ytilde ω) u := by
  have ht0 : 0 ≤ t := sa.2.trans hsat.le
  have hfp : ∀ u : ℝ≥0, sa ≤ u → (u : ℝ) < sb →
      freePath S ℓ ℓin What Ytilde sa u ω = M8.comparisonPath ℓ ℓin (hatPath S What ω) (Ytilde ω) u := fun u hu hub => by
    rw [comparisonPath_stretch hL hcons (NNReal.coe_le_coe.2 hu) hub, freePath, corrConst]
    simp only [hatPath_coe]
  have hst : sa ≤ t.toNNReal := Real.le_toNNReal_iff_coe_le ht0 |>.2 hsat.le
  have htb' : t.toNNReal ≤ sb := Real.toNNReal_le_iff_le_coe.2 htb.le
  obtain ⟨h1, h2, h3⟩ := hoffω t.toNNReal hst htb' fun u hu hut => by
    have hut' : (u : ℝ) ≤ t := (Real.le_toNNReal_iff_coe_le ht0).1 hut
    have hub : (u : ℝ) < sb := hut'.trans_lt htb
    have hcl := clauses_of_reached hL hcons hs0 hsat htb hR (NNReal.coe_le_coe.2 hu) hut'
    rw [← comparisonPath_stretch hL hcons (NNReal.coe_le_coe.2 hu) hub] at hcl
    rw [hfp u hu hub]
    exact hF u _ _ (g₀ ω) hu hub (isHermitian_comparisonPath hL (fun s => isHermitian_hermitianBM S What _ ω) (hYH ω) u)
      (isHermitian_hermitianBM S What _ ω) hR.1.1 hR.1.2.1 hcl
  refine ⟨Real.toNNReal_le_iff_le_coe.1 h1, h2, fun u hu hub => (h3 u).trans (hfp u hu hub)⟩

/-- **The branch process of the stop** is adapted, and continuous on `[s_a, σ]` for every `ω`, when every state of `F` on
`[s_a, s_b]` carries the branch with the bounds of the evolution. -/
theorem branchProc_facts (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    {E' η δ ε₂ R : ℝ} (hR : 0 < R) (hη : 0 ≤ η) (hE : E' ^ 2 ≤ 4) (hδ : 0 < δ)
    (hlam : 1 / 2 + δ ≤ ‖(mscBoundary E' * mscBoundary E')⁻¹ - 1 / 2‖) (hε : 2 * ε₂ < δ) {m : ℂ}
    (hm : η = 0 → m = mscBoundary E') {n : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω} {ℱ₂ : Filtration ℝ≥0 mΩ}
    {H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {D' : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {σ : Ω → ℝ≥0}
    {sa sb : ℝ≥0} (hb1 : (sb : ℝ) ≤ 1) (hb1' : η = 0 → (sb : ℝ) < 1) (hσb : ∀ ω, σ ω ≤ sb)
    (hHm : ∀ t, sa ≤ t → Measurable[ℱ₂ t] (H' t)) (hHerm : ∀ t ω, (H' t ω).IsHermitian)
    (hHc : ∀ ω, Continuous fun t => H' t ω) {F : Set (StateSpace Λ M)}
    (hlive : ∀ ω t, sa ≤ t → t ≤ σ ω → ((t : ℝ), (H' t ω : Λ × Fin M → Λ × Fin M → ℂ),
      (D' ω : Λ × Fin M → Λ × Fin M → ℂ)) ∈ F)
    (hFev : ∀ (u : ℝ≥0) (A A₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ), sa ≤ u → u ≤ sb →
      ((u : ℝ), (A : Λ × Fin M → Λ × Fin M → ℂ), (A₀ : Λ × Fin M → Λ × Fin M → ℂ)) ∈ F →
      (∃ g, M4.IsStabilityBranch A (walkMatrix c Λ) u ⟨E', η⟩ g) ∧
      M4.EvolutionCore (walkMatrix c Λ) u η m n R ε₂
        (shiftedResolvent A (walkMatrix c Λ) u ⟨E', η⟩ (branchSel (walkMatrix c Λ) u ⟨E', η⟩ A))
        (branchSel (walkMatrix c Λ) u ⟨E', η⟩ A)) :
    StronglyAdapted ℱ₂ (branchProc c sa sb ⟨E', η⟩ H') ∧
      ∀ ω, ContinuousOn (fun t => branchProc c sa sb ⟨E', η⟩ H' t ω) (Icc sa (σ ω)) := by
  refine ⟨stronglyAdapted_branchProc hstab hc0 hc1 hbox hc hdeg hM hb1 hHm hHerm, fun ω => ?_⟩
  have hF' : ∀ t ∈ Icc sa (σ ω), _ := fun t ht => hFev t (H' t ω) (D' ω) ht.1 (ht.2.trans (hσb ω)) (hlive ω t ht.1 ht.2)
  exact continuousOn_branchProc hstab hc0 hc1 hbox hc hdeg hM hR hη hE hδ hlam hε hm (hσb ω) hb1 hb1' (hHc ω)
    (fun t => hHerm t ω) (fun t ht => (hF' t ht).1) fun t ht => (hF' t ht).2

end QD.Lib.M8Stretch
