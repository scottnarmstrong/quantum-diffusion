module

public import QD.Lib.M8Stretch.Stop
public import QD.Lib.M8Stretch.ItoSetup
public import QD.Lib.BranchRegularity.RightClosed
public import QD.Lib.BranchRegularity.ClosedBounds
public import QD.Lib.BranchRegularity.Thresholds
public import QD.Lib.Semicircle
public import QD.Lib.PersistShared

/-!
# `QD.Lib.M8GoodSet`: the closed good set of the stretch stop

The module `QD.Lib.M8GoodSet` (files `Set`, `Cap`, `Clauses`) holds `QD.Proofs.M8DampingClaim.LiveSet`, `LiveCap`, `LiveClauses`.

§13.2 (the stop: "the first time ... at which one of the following bounds reaches its threshold or
is violated") and the proof of Lemma 13.8 (the live hypotheses of Lemma 7.12 and Lemma 7.13 up to the stop). The stop
`QD.Lib.M8Stretch.exists_stretchStop` is the exit from a closed set `F` of states `(t, H, H₀)`. Here `F = goodSet`:
`t ∈ [s_a, s_b]`, `H` Hermitian, and the upper solution `g` of `H` at `z = E' + iη` (`η > 0`) exists with the bounds of the
evolution (`QD.M4.EvolutionCore` with `m = msc(z)`, `R`, `ε₂`) and a further condition `Q` closed along limits (`QClosed`), such
as the bound of clause (ii) before a deterministic time (`momentQ`, `qClosed_momentQ`).

* `isClosed_goodSet`: `F` is closed (limits of the branch, `QD.Lib.BranchRegularity.exists_branch_limit`, and of the bounds,
  `evolutionCore_of_tendsto`).
* `liveAt_branchSel`: at a state of `F` the selected branch (`QD.Lib.BranchSel.branchSel`) is the upper solution with the bounds;
  `fev_of_mem` is the hypothesis `hFev` of `QD.Lib.M8Stretch.branchProc_facts`.
* `distSame_le_of_evolutionCore`: `‖X⁺⁺ - K⁺⁺‖ ≤ μh²` is `dist_τ(X⁺⁺, K⁺⁺) ≤ μ`.
* `itoSetup_of_goodSet`: from the outputs of `exists_stretchStop` for `F = goodSet … Q` (the states in `F` up to the stop `σ`
  for every `ω`) and `IsUnit (1 - τX⁺⁺S)` at the states of `F`, the branch process `g = branchProc c s_a s_b z H'` gives
  `QD.Lib.M8Stretch.ItoSetup`.
-/

@[expose] public section

open Filter Topology Set MeasureTheory
open scoped Matrix NNReal ComplexConjugate Matrix.Norms.L2Operator

namespace QD.Lib.M8GoodSet

open QD.Lib.M8Stretch

open QD.Lib.BranchRegularity QD.Lib.BranchSel

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- A state's matrix entries read as a matrix. -/
abbrev asMat (A : Λ × Fin M → Λ × Fin M → ℂ) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ := A

/-- The live bounds at one state `(u, A, A₀)` with the trace field `g`: `g` is the upper solution of `A` at `z = E' + iη`, with the
bounds of the evolution and the condition `Q`. -/
def LiveAt (c : Cond) (E' η : ℝ) (n : ℕ) (R ε₂ : ℝ)
    (Q : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → (Λ → ℂ) → Prop) (u : ℝ)
    (A A₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : Λ → ℂ) : Prop :=
  IsUpperSolution A (walkMatrix c Λ) u ⟨E', η⟩ g ∧
    M4.EvolutionCore (walkMatrix c Λ) u η (scStieltjes ⟨E', η⟩) n R ε₂
      (shiftedResolvent A (walkMatrix c Λ) u ⟨E', η⟩ g) g ∧ Q u A A₀ g

/-- **The good set** of the stop on `[s_a, s_b]`. -/
def goodSet (c : Cond) (sa sb : ℝ≥0) (E' η : ℝ) (n : ℕ) (R ε₂ : ℝ)
    (Q : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → (Λ → ℂ) → Prop) :
    Set (StateSpace Λ M) :=
  {p | p.1 ∈ Icc (sa : ℝ) sb ∧ (asMat p.2.1).IsHermitian ∧ ∃ g, LiveAt c E' η n R ε₂ Q p.1 p.2.1 p.2.2 g}

/-- `Q` passes to limits of states with converging trace fields and resolvents, at times in `[0, 1]`. -/
def QClosed (c : Cond) (E' η : ℝ)
    (Q : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → (Λ → ℂ) → Prop) : Prop :=
  ∀ (uk : ℕ → ℝ) (Ak A₀k : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (gk : ℕ → Λ → ℂ) (u : ℝ)
    (A A₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : Λ → ℂ),
    Tendsto uk atTop (𝓝 u) → Tendsto Ak atTop (𝓝 A) → Tendsto A₀k atTop (𝓝 A₀) → Tendsto gk atTop (𝓝 g) →
    Tendsto (fun k => shiftedResolvent (Ak k) (walkMatrix c Λ) (uk k) ⟨E', η⟩ (gk k)) atTop
      (𝓝 (shiftedResolvent A (walkMatrix c Λ) u ⟨E', η⟩ g)) →
    0 ≤ u → u ≤ 1 → (∀ k, Q (uk k) (Ak k) (A₀k k) (gk k)) → Q u A A₀ g

lemma QClosed.and {c : Cond} {E' η : ℝ}
    {Q₁ Q₂ : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → (Λ → ℂ) → Prop}
    (h₁ : QClosed c E' η Q₁) (h₂ : QClosed c E' η Q₂) : QClosed c E' η fun u A A₀ g => Q₁ u A A₀ g ∧ Q₂ u A A₀ g :=
  fun uk Ak A₀k gk u A A₀ g hu hA hA₀ hg hG h0 h1 hQ =>
    ⟨h₁ uk Ak A₀k gk u A A₀ g hu hA hA₀ hg hG h0 h1 fun k => (hQ k).1,
      h₂ uk Ak A₀k gk u A A₀ g hu hA hA₀ hg hG h0 h1 fun k => (hQ k).2⟩

lemma isClosed_isHermitian : IsClosed {A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ | A.IsHermitian} :=
  isClosed_eq continuous_id.matrix_conjTranspose continuous_id

/-- The walk kernels at an upper parameter are continuous at the times of `[0, 1]`. -/
lemma walkKernels_continuousAt {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {E' η : ℝ}
    (hη : 0 < η) (hE : E' ^ 2 ≤ 4) (hlam : 1 / 2 < ‖(mscBoundary E' * mscBoundary E')⁻¹ - 1 / 2‖) {u : ℝ} (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1) :
    ContinuousAt (fun s => walkKernel (walkMatrix c Λ) s (scStieltjes ⟨E', η⟩) (scStieltjes ⟨E', η⟩)) u ∧
      ContinuousAt (fun s => walkKernel (walkMatrix c Λ) s (scStieltjes ⟨E', η⟩) (conj (scStieltjes ⟨E', η⟩))) u := by
  have h := continuousAt_walkKernels (Λ := Λ) hc hdeg hη.le hE hlam hu0 hu1 (fun h => absurd h hη.ne')
  simp only [hη, ↓reduceIte] at h
  exact h

/-- **The good set is closed.** -/
theorem isClosed_goodSet {cstar : ℝ} (hc0 : 0 < cstar) {c : Cond} (hc : ∀ x j, cstar ≤ c x j)
    (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M) {E' η δ ε₂ R : ℝ} (hR : 0 < R) (hη : 0 < η) (hE : E' ^ 2 ≤ 4)
    (hδ : 0 < δ) (hlam : 1 / 2 + δ ≤ ‖(mscBoundary E' * mscBoundary E')⁻¹ - 1 / 2‖) {n : ℕ}
    {sa sb : ℝ≥0} (hb1 : (sb : ℝ) ≤ 1)
    {Q : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → (Λ → ℂ) → Prop}
    (hQ : QClosed c E' η Q) : IsClosed (goodSet c sa sb E' η n R ε₂ Q) := by
  have hc' : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  refine IsSeqClosed.isClosed fun x p hx hlim => ?_
  have hu : Tendsto (fun k => (x k).1) atTop (𝓝 p.1) := (continuous_fst.tendsto _).comp hlim
  have hA : Tendsto (fun k => asMat (x k).2.1) atTop (𝓝 (asMat p.2.1)) :=
    ((continuous_fst.comp continuous_snd).tendsto _).comp hlim
  have hA₀ : Tendsto (fun k => asMat (x k).2.2) atTop (𝓝 (asMat p.2.2)) :=
    ((continuous_snd.comp continuous_snd).tendsto _).comp hlim
  have hpI : p.1 ∈ Icc (sa : ℝ) sb := isClosed_Icc.mem_of_tendsto hu (Eventually.of_forall fun k => (hx k).1)
  have hH : (asMat p.2.1).IsHermitian :=
    isClosed_isHermitian.mem_of_tendsto hA (Eventually.of_forall fun k => (hx k).2.1)
  have hex := fun k => (hx k).2.2
  choose gk hgk using hex
  have hq01 : ∀ k, 0 ≤ (x k).1 ∧ (x k).1 ≤ 1 := fun k =>
    ⟨sa.2.trans (hx k).1.1, (hx k).1.2.trans hb1⟩
  obtain ⟨g, hbr, -, φ, hφ, hgφ, hGφ⟩ := exists_branch_limit (ε₂ := 0) hc' hdeg hM hR hη.le hE hδ hlam (by linarith) hu hq01
    (fun h => absurd h hη.ne') hA hH (fun k => Or.inl (hgk k).1) (fun k x => (hgk k).2.1.1 x x)
    (fun k x => ((hgk k).2.1.2.1 x).1) (fun h => absurd h hη.ne')
  have hup : IsUpperSolution (asMat p.2.1) (walkMatrix c Λ) p.1 ⟨E', η⟩ g := by
    rcases hbr with h | ⟨h0, -⟩
    · exact h
    · exact absurd h0 hη.ne'
  have hu0 : 0 ≤ p.1 := sa.2.trans hpI.1
  have hu1 : p.1 ≤ 1 := hpI.2.trans hb1
  have hlam' : 1 / 2 < ‖(mscBoundary E' * mscBoundary E')⁻¹ - 1 / 2‖ := by linarith
  obtain ⟨hK, hK'⟩ := walkKernels_continuousAt (Λ := Λ) hc' hdeg hη hE hlam' hu0 hu1
  have huφ := hu.comp hφ.tendsto_atTop
  have hev := evolutionCore_of_tendsto (n := n) (R := R) (ε₂ := ε₂) huφ hGφ hgφ (by linarith) hK hK'
    fun k => (hgk (φ k)).2.1
  refine ⟨hpI, hH, g, hup, hev, ?_⟩
  exact hQ _ _ _ _ _ _ _ _ huφ (hA.comp hφ.tendsto_atTop) (hA₀.comp hφ.tendsto_atTop) hgφ hGφ hu0 hu1
    fun k => (hgk (φ k)).2.2

/-- **The branch at a state of the good set**: the selected trace field is the upper solution with the bounds. -/
theorem liveAt_branchSel (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    {E' η R ε₂ : ℝ} {n : ℕ} {sa sb : ℝ≥0} (hb1 : (sb : ℝ) ≤ 1)
    {Q : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → (Λ → ℂ) → Prop} {u : ℝ}
    {A A₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hp : (u, (A : Λ × Fin M → Λ × Fin M → ℂ), (A₀ : Λ × Fin M → Λ × Fin M → ℂ)) ∈ goodSet c sa sb E' η n R ε₂ Q) :
    A.IsHermitian ∧ LiveAt c E' η n R ε₂ Q u A A₀ (branchSel (walkMatrix c Λ) u ⟨E', η⟩ A) := by
  obtain ⟨hI, hH, g, hg⟩ := hp
  have e : branchSel (walkMatrix c Λ) u ⟨E', η⟩ A = g :=
    branchSel_eq hstab hc0 hc1 hbox hc hdeg hM hH (sa.2.trans hI.1) (hI.2.trans hb1) (Or.inl hg.1)
  rw [e]
  exact ⟨hH, hg⟩

/-- **The good set carries the branch with the bounds of the evolution** (the hypothesis `hFev` of `branchProc_facts`). -/
theorem fev_of_mem (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    {E' η R ε₂ : ℝ} {n : ℕ} {sa sb : ℝ≥0} (hb1 : (sb : ℝ) ≤ 1)
    {Q : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → (Λ → ℂ) → Prop} :
    ∀ (u : ℝ≥0) (A A₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ), sa ≤ u → u ≤ sb →
      ((u : ℝ), (A : Λ × Fin M → Λ × Fin M → ℂ), (A₀ : Λ × Fin M → Λ × Fin M → ℂ)) ∈ goodSet c sa sb E' η n R ε₂ Q →
      (∃ g, M4.IsStabilityBranch A (walkMatrix c Λ) u ⟨E', η⟩ g) ∧
      M4.EvolutionCore (walkMatrix c Λ) u η (scStieltjes ⟨E', η⟩) n R ε₂
        (shiftedResolvent A (walkMatrix c Λ) u ⟨E', η⟩ (branchSel (walkMatrix c Λ) u ⟨E', η⟩ A))
        (branchSel (walkMatrix c Λ) u ⟨E', η⟩ A) := fun u A A₀ _ _ hp => by
  obtain ⟨-, hg⟩ := liveAt_branchSel hstab hc0 hc1 hbox hc hdeg hM hb1 hp
  exact ⟨⟨_, Or.inl hg.1⟩, hg.2.1⟩

/-! ### Clause (ii) of the stop before a deterministic time -/

/-- The normalized displacement error is continuous in the time and the matrices. -/
lemma tendsto_displacementError {η : ℝ} {i : Fin 3} {uk : ℕ → ℝ} {u : ℝ} {Xk : ℕ → Matrix Λ Λ ℂ}
    {X : Matrix Λ Λ ℂ} {Kf : ℝ → Matrix Λ Λ ℂ} (hu : Tendsto uk atTop (𝓝 u)) (hX : Tendsto Xk atTop (𝓝 X))
    (hK : ContinuousAt Kf u) (hpos : 0 < 1 - u + η) :
    Tendsto (fun k => displacementError (1 - uk k) η i (Xk k) (Kf (uk k))) atTop
      (𝓝 (displacementError (1 - u) η i X (Kf u))) := by
  have hh : Tendsto (fun k => heightLength (1 - uk k) η) atTop (𝓝 (heightLength (1 - u) η)) :=
    (continuousAt_heightLength hpos).tendsto.comp hu
  have hh0 : heightLength (1 - u) η ≠ 0 := (heightLength_pos hpos).ne'
  have hD : Tendsto (fun k => Xk k - Kf (uk k)) atTop (𝓝 (X - Kf u)) := hX.sub (hK.tendsto.comp hu)
  have hc : Tendsto (fun k => (heightLength (1 - uk k) η : ℂ)) atTop (𝓝 (heightLength (1 - u) η : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp hh
  have hc0 : (heightLength (1 - u) η : ℂ) ≠ 0 := by exact_mod_cast hh0
  unfold displacementError
  refine (hh.rpow_const (Or.inl hh0)).mul ((continuous_matOpNorm.tendsto _).comp ?_)
  refine tendsto_pi_nhds.2 fun x => tendsto_pi_nhds.2 fun y => ?_
  exact ((tendsto_const_nhds.div hc hc0).pow _).mul
    (((continuous_apply y).tendsto _).comp (((continuous_apply x).tendsto _).comp hD))

/-- `‖X⁺⁺ - K⁺⁺‖ ≤ μh²` is `dist_τ(X⁺⁺, K⁺⁺) ≤ μ`. -/
lemma distSame_le_of_evolutionCore {S : Matrix Λ Λ ℝ} {u η μ R : ℝ} {m : ℂ} {n : ℕ}
    {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : Λ → ℂ} (hpos : 0 < 1 - u + η)
    (hev : M4.EvolutionCore S u η m n R μ G g) : distSame (1 - u) η (twoRes G G) (walkKernel S u m m) ≤ μ := by
  have h := hev.2.2.2.1
  rw [QD.Lib.PersistShared.heightLength_sq hpos, le_mul_inv_iff₀ hpos] at h
  unfold distSame
  nlinarith

/-- **The Itô setting of the stretch stop** for the good set `goodSet … Q`, when `1 - τX⁺⁺S` is invertible at its states
(the general form of `QD.M8DampingClaim.itoSetup_of_stop`). -/
theorem itoSetup_of_goodSet (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    {E' η δI ε₂ R : ℝ} (hR : 0 < R) (hη : 0 < η) (hE : E' ^ 2 ≤ 4) (hδ : 0 < δI)
    (hlam : 1 / 2 + δI ≤ ‖(mscBoundary E' * mscBoundary E')⁻¹ - 1 / 2‖) (hε : 2 * ε₂ < δI) {n : ℕ} {sa sb : ℝ≥0}
    (hab : sa ≤ sb) (hb1 : (sb : ℝ) ≤ 1)
    {Q : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → (Λ → ℂ) → Prop}
    (hunit : ∀ (u : ℝ) (A A₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ),
      (u, (A : Λ × Fin M → Λ × Fin M → ℂ), (A₀ : Λ × Fin M → Λ × Fin M → ℂ)) ∈ goodSet c sa sb E' η n R ε₂ Q →
      IsUnit (1 - ((1 - u : ℝ) : ℂ) • (twoRes (shiftedResolvent A (walkMatrix c Λ) u ⟨E', η⟩
        (branchSel (walkMatrix c Λ) u ⟨E', η⟩ A)) (shiftedResolvent A (walkMatrix c Λ) u ⟨E', η⟩
        (branchSel (walkMatrix c Λ) u ⟨E', η⟩ A)) * cplx (walkMatrix c Λ))))
    {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hBr : IsBrownianFamily P ℱ W) (hWc : ∀ ω i, Continuous fun t => W i t ω)
    {H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {D' : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {σ : Ω → ℝ≥0} (hσ : IsStoppingTime ℱ (fun ω => (σ ω : WithTop ℝ≥0))) (hσb : ∀ ω, sa ≤ σ ω ∧ σ ω ≤ sb)
    (hH0 : Measurable[ℱ sa] (H' sa)) (hHm : ∀ t, sa ≤ t → Measurable[ℱ t] (H' t))
    (hHerm : ∀ t ω, (H' t ω).IsHermitian) (hHc : ∀ ω, Continuous fun t => H' t ω)
    (hform : ∀ t ω, H' t ω = H' sa ω +
      ∑ ι : CubeDirection Λ M, ((W ι.toLattice t ω - W ι.toLattice sa ω : ℝ) : ℂ) • direction (walkMatrix c Λ) ι)
    (hlive : ∀ ω t, sa ≤ t → t ≤ σ ω → ((t : ℝ), (H' t ω : Λ × Fin M → Λ × Fin M → ℂ),
      (D' ω : Λ × Fin M → Λ × Fin M → ℂ)) ∈ goodSet c sa sb E' η n R ε₂ Q) :
    ItoSetup P ℱ W (walkMatrix c Λ) ⟨E', η⟩ sa sb σ H' (branchProc c sa sb ⟨E', η⟩ H') := by
  obtain ⟨hadapt, hcont⟩ := branchProc_facts hstab hc0 hc1 hbox hc hdeg hM hR hη.le hE hδ hlam hε
    (m := scStieltjes ⟨E', η⟩) (fun h => absurd h hη.ne') hb1 (fun h => absurd h hη.ne') (fun ω => (hσb ω).2) hHm hHerm
    hHc hlive (fev_of_mem hstab hc0 hc1 hbox hc hdeg hM hb1)
  refine ⟨hBr, hWc, hab, hb1, hσ, fun ω => (hσb ω).1, fun ω => (hσb ω).2, hH0, fun ω => hHerm sa ω,
    fun t ω _ => hform t ω, hadapt, hcont, fun t ω h1 h2 => ?_⟩
  have hp := hlive ω t h1 h2
  obtain ⟨hup, -⟩ := (liveAt_branchSel hstab hc0 hc1 hbox hc hdeg hM hb1 hp).2
  rw [branchProc_eq h1 (h2.trans (hσb ω).2) ω]
  exact ⟨Or.inl hup, hunit _ _ _ hp⟩

end QD.Lib.M8GoodSet
