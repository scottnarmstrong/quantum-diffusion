module

public import QD.Proofs.M8Square.StretchLive
public import QD.Proofs.M8Square.ClauseLast
public import QD.Proofs.M8Square.InitLeft
public import QD.Lib.InitialMeasurable

/-!
# Lemma 13.10, item (1') of "Left": the events on the grid and the start and end of a stretch

proof of Lemma 13.10.
* `gridEvent E₀ C D`: `E 0 = E₀`, `E (i + 1) = (E i ∩ C i) ∩ D i` (`C i` = the clauses at `a_i⁺` along `W'_i`, so
  `E' i = E i ∩ C i`; `D i` = the clause stop of stretch `i` is its end `a_{i+1}` and the clauses hold at `a_{i+1}⁻`). The two
  inclusions of `integral_prefix_le` (`gridEvent_succ_subset`) and adaptedness (`measurableSet_gridEvent`).
* `initEvent`: the measurable form of initialization, `InitialEstimate (Ĥ_{s₀})` and the selected trace fields upper solutions
  (`measurableSet_initEvent`; `upperSel_iff`: for `Im z > 0` the selected field is an upper solution iff a branch exists).
* `start_mem_stretchF`: off the null set, on `initEvent` with the clauses at `s_a⁺` along `W'`, the start state of the stretch is
  in `stretchF` (the `hAF` of `stretch_pack` on `E' i`).
* `freePath_mem_stretchF_stop`: the same samples keep the free path in `stretchF` up to the clause stop `clauseStop` (the
  hypothesis of `ρ = τ` in `stretch_pack`).
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal Matrix

namespace QD.M8Square

open QD.Lib.M8Stretch QD.Lib.BranchSel

section Abstract

variable {Ω : Type} {mΩ : MeasurableSpace Ω}

/-- The events of the grid: `E 0 = E₀`, `E (i + 1) = (E i ∩ C i) ∩ D i`. -/
def gridEvent (E₀ : Set Ω) (C D : ℕ → Set Ω) : ℕ → Set Ω
  | 0 => E₀
  | i + 1 => (gridEvent E₀ C D i ∩ C i) ∩ D i

lemma measurableSet_gridEvent {ℱ : MeasureTheory.Filtration ℝ≥0 mΩ} {a : ℕ → ℝ≥0} (ha : Monotone a)
    {E₀ : Set Ω} {C D : ℕ → Set Ω} (h0 : MeasurableSet[ℱ (a 0)] E₀) (hC : ∀ i, MeasurableSet[ℱ (a i)] (C i))
    (hD : ∀ i, MeasurableSet[ℱ (a (i + 1))] (D i)) : ∀ i, MeasurableSet[ℱ (a i)] (gridEvent E₀ C D i)
  | 0 => h0
  | i + 1 => by
    have hi := measurableSet_gridEvent ha h0 hC hD i
    have hle := ℱ.mono (ha (Nat.le_succ i))
    exact ((hle _ hi).inter (hle _ (hC i))).inter (hD i)

end Abstract

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- For `Im z > 0` the selected trace field is an upper solution iff a branch exists. -/
lemma upperSel_iff {S : Matrix Λ Λ ℝ} {s : ℝ} {z : ℂ} (hz : 0 < z.im) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    IsUpperSolution H S s z (branchSel S s z H) ↔ ∃ g, M4.IsStabilityBranch H S s z g := by
  refine ⟨fun h => ⟨_, Or.inl h⟩, fun h => ?_⟩
  rcases branchSel_spec h with h' | h'
  · exact h'
  · exact absurd h'.1 hz.ne'

lemma measurableSet_upperSel (S : Matrix Λ Λ ℝ) (s E ℓ : ℝ) (jfin : ℕ) (hη : ∀ j, 0 < M8.eta ℓ j) :
    MeasurableSet {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ | ∀ j ≤ jfin,
      IsUpperSolution H S s (M8.param E ℓ j) (branchSel S s (M8.param E ℓ j) H)} := by
  have e : {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ | ∀ j ≤ jfin,
      IsUpperSolution H S s (M8.param E ℓ j) (branchSel S s (M8.param E ℓ j) H)} =
      ⋂ j ∈ Finset.range (jfin + 1), {H | ∃ g, M4.IsStabilityBranch H S s (M8.param E ℓ j) g} := by
    ext H
    simp only [mem_ofPred_eq, mem_iInter, Finset.mem_range, Nat.lt_succ_iff]
    exact forall₂_congr fun j _ => upperSel_iff (by rw [param_im]; exact hη j) H
  rw [e]
  exact Finset.measurableSet_biInter _ fun j _ => measurableSet_exists_branch S s _

/-- The measurable form of initialization at one sample: the initial estimate of `Ĥ_{s₀}` and the selected upper solutions. -/
def initEvent {Ω : Type} (c : Cond) (𝒬 : Matrix Λ Λ ℂ) (Cpr qin μ₀ E ℓ ℓin : ℝ) (Λobs : Finset (Fin 3 → ℤ))
    (What : LatticeDirection M → ℝ≥0 → Ω → ℝ) : Set Ω :=
  {ω | M8.InitialEstimate (walkMatrix c Λ) 𝒬 Cpr qin μ₀ E ℓ ℓin Λobs (hatPath (walkMatrix c Λ) What ω (M8.startTime ℓin)) ∧
    ∀ j ≤ M8.jFin ℓ ℓin, IsUpperSolution (hatPath (walkMatrix c Λ) What ω (M8.startTime ℓin)) (walkMatrix c Λ)
      (M8.startTime ℓin) (M8.param E ℓ j)
      (branchSel (walkMatrix c Λ) (M8.startTime ℓin) (M8.param E ℓ j) (hatPath (walkMatrix c Λ) What ω (M8.startTime ℓin)))}

lemma measurableSet_initEvent {Ω : Type} {m : MeasurableSpace Ω} (c : Cond) (𝒬 : Matrix Λ Λ ℂ)
    (Cpr qin μ₀ E ℓ ℓin : ℝ) (Λobs : Finset (Fin 3 → ℤ)) {What : LatticeDirection M → ℝ≥0 → Ω → ℝ}
    (hη : ∀ j, 0 < M8.eta ℓ j)
    (hm : Measurable[m] fun ω => hatPath (walkMatrix c Λ) What ω (M8.startTime ℓin)) :
    MeasurableSet[m] (initEvent c 𝒬 Cpr qin μ₀ E ℓ ℓin Λobs What) :=
  hm ((QD.Lib.InitialMeasurable.measurableSet_initialEstimate (M := M) (walkMatrix c Λ) 𝒬 Cpr qin μ₀ E ℓ ℓin Λobs).inter
    (measurableSet_upperSel (walkMatrix c Λ) (M8.startTime ℓin) E ℓ (M8.jFin ℓ ℓin) hη))

variable {Ω : Type}

/-- **The start state of a stretch is in `stretchF`** off the null set, on `initEvent`, with the clauses at `s_a⁺`. -/
theorem start_mem_stretchF (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    {𝒬 : Matrix Λ Λ ℂ} {Cpr qin μ₀ μ E ℓ ℓin A' : ℝ} {Λobs : Finset (Fin 3 → ℤ)} {qpol qstar : ℕ}
    (hL : 1 ≤ ℓin) (hCq : 0 ≤ Cpr * qin * ℓin) (hq : 0 ≤ qin) (hη : ∀ j, 0 < M8.eta ℓ j)
    (hη1 : ∀ j ≤ M8.jFin ℓ ℓin, M8.eta ℓ j ≤ 1) (hEA : |√(M8.finTime ℓ) * E| ≤ A') (hA2 : A' < 2) (hμ : μ ≤ 3) {n : ℕ}
    (hRb : M8.radius ℓin + ℓin ^ (-0.01 : ℝ) ≤ M8.radius ℓin ^ 2)
    (hRi : (M8.radius ℓin ^ 2)⁻¹ ≤ (M8.radius ℓin)⁻¹ - ℓin ^ (-0.01 : ℝ))
    (hlog : Real.log ((n : ℝ) + M) ≤ M8.radius ℓin) (hθ : ℓin ^ (-0.01 : ℝ) ≤ (M8.radius ℓin ^ 2)⁻¹ / 10)
    {sa sb : ℝ≥0} (hab : sa < sb) (hb1 : (sb : ℝ) ≤ 1)
    (hhn : ∀ j ≤ M8.jFin ℓ ℓin, ∀ u : ℝ, (sa : ℝ) ≤ u → u ≤ sb → heightLength (1 - u) (M8.eta ℓ j) ≤ n)
    (hhL : ∀ j ≤ M8.jFin ℓ ℓin, ∀ u : ℝ, (sa : ℝ) ≤ u → u ≤ sb → ℓin / 2 ≤ heightLength (1 - u) (M8.eta ℓ j))
    {What W' : LatticeDirection M → ℝ≥0 → Ω → ℝ} {Ytilde : Ω → ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {ω : Ω}
    (hoff : ∀ i t, W' i t ω = What i t ω)
    (hYH : ∀ s, M8.IsCorrectionTime ℓ ℓin s → (Ytilde ω s).IsHermitian)
    (hinit : ω ∈ initEvent c 𝒬 Cpr qin μ₀ E ℓ ℓin Λobs What)
    (hcl : clauseW c 𝒬 E ℓ ℓin μ qpol qstar W' What Ytilde sa sa ω) :
    ((sa : ℝ), (M8.comparisonPath ℓ ℓin (hatPath (walkMatrix c Λ) What ω) (Ytilde ω) sa :
        Λ × Fin M → Λ × Fin M → ℂ),
      (hatPath (walkMatrix c Λ) What ω (M8.startTime ℓin) : Λ × Fin M → Λ × Fin M → ℂ)) ∈
      stretchF c E ℓ ℓin μ n sa sb := by
  have hH₀ : hermitianBM (walkMatrix c Λ) W' (M8.startTime ℓin).toNNReal ω =
      hatPath (walkMatrix c Λ) What ω (M8.startTime ℓin) := by
    simp only [hatPath, hermitianBM, hoff]
  have h := hcl
  rw [clauseW, hH₀, clausePath_eq_freePath hoff, freePath_start] at h
  exact hF_stretchF hstab hc0 hc1 hbox hc hdeg hM hL hCq hq hη hη1 hEA hA2 hμ hRb hRi hlog hθ hb1 hhn hhL sa _ _ _ le_rfl
    (NNReal.coe_lt_coe.2 hab) (isHermitian_comparisonPath hL (fun _ => isHermitian_hermitianBM _ What _ ω) hYH sa)
    (isHermitian_hermitianBM _ What _ ω) hinit.1 hinit.2 h

/-- **The free path stays in `stretchF` up to the clause stop** (`freePath_mem_stretchF` with the clauses before the stop). -/
theorem freePath_mem_stretchF_stop (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    {𝒬 : Matrix Λ Λ ℂ} {Cpr qin μ₀ μ E ℓ ℓin A' : ℝ} {Λobs : Finset (Fin 3 → ℤ)} {qpol qstar : ℕ}
    (hL : 1 ≤ ℓin) (hCq : 0 ≤ Cpr * qin * ℓin) (hq : 0 ≤ qin) (hη : ∀ j, 0 < M8.eta ℓ j)
    (hη1 : ∀ j ≤ M8.jFin ℓ ℓin, M8.eta ℓ j ≤ 1) (hEA : |√(M8.finTime ℓ) * E| ≤ A') (hA2 : A' < 2) (hμ : μ ≤ 3) {n : ℕ}
    (hRb : M8.radius ℓin + ℓin ^ (-0.01 : ℝ) ≤ M8.radius ℓin ^ 2)
    (hRi : (M8.radius ℓin ^ 2)⁻¹ ≤ (M8.radius ℓin)⁻¹ - ℓin ^ (-0.01 : ℝ))
    (hlog : Real.log ((n : ℝ) + M) ≤ M8.radius ℓin) (hθ : ℓin ^ (-0.01 : ℝ) ≤ (M8.radius ℓin ^ 2)⁻¹ / 10)
    {sa sb : ℝ≥0} (hb1 : (sb : ℝ) ≤ 1)
    (hhn : ∀ j ≤ M8.jFin ℓ ℓin, ∀ u : ℝ, (sa : ℝ) ≤ u → u ≤ sb → heightLength (1 - u) (M8.eta ℓ j) ≤ n)
    (hhL : ∀ j ≤ M8.jFin ℓ ℓin, ∀ u : ℝ, (sa : ℝ) ≤ u → u ≤ sb → ℓin / 2 ≤ heightLength (1 - u) (M8.eta ℓ j))
    (hFc : IsClosed (stretchF (Λ := Λ) (M := M) c E ℓ ℓin μ n sa sb))
    {What W' : LatticeDirection M → ℝ≥0 → Ω → ℝ} {Ytilde : Ω → ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {ω : Ω}
    (hoff : ∀ i t, W' i t ω = What i t ω) (hWc : ∀ i, Continuous fun t => W' i t ω)
    (hYH : ∀ s, M8.IsCorrectionTime ℓ ℓin s → (Ytilde ω s).IsHermitian)
    (hinit : ω ∈ initEvent c 𝒬 Cpr qin μ₀ E ℓ ℓin Λobs What)
    (hstart : ((sa : ℝ), (M8.comparisonPath ℓ ℓin (hatPath (walkMatrix c Λ) What ω) (Ytilde ω) sa :
        Λ × Fin M → Λ × Fin M → ℂ),
      (hatPath (walkMatrix c Λ) What ω (M8.startTime ℓin) : Λ × Fin M → Λ × Fin M → ℂ)) ∈ stretchF c E ℓ ℓin μ n sa sb) :
    ∀ t : ℝ≥0, sa ≤ t → t ≤ clauseStop c 𝒬 E ℓ ℓin μ qpol qstar W' What Ytilde sa sb ω →
      ((t : ℝ), (freePath (walkMatrix c Λ) ℓ ℓin What Ytilde sa t ω : Λ × Fin M → Λ × Fin M → ℂ),
        (hatPath (walkMatrix c Λ) What ω (M8.startTime ℓin) : Λ × Fin M → Λ × Fin M → ℂ)) ∈
        stretchF c E ℓ ℓin μ n sa sb :=
  freePath_mem_stretchF hstab hc0 hc1 hbox hc hdeg hM hL hCq hq hη hη1 hEA hA2 hμ hRb hRi hlog hθ hb1 hhn hhL hFc
    (𝒬 := 𝒬) (Cpr := Cpr) (qin := qin) (μ₀ := μ₀) (Λobs := Λobs) (qpol := qpol) (qstar := qstar) hoff hWc hYH hinit.1
    hinit.2 (firstFail_le ω) (fun _ hu hut => holds_of_lt_firstFail hu hut) hstart

end QD.M8Square
