module

public import QD.Proofs.Persist.ColumnChain
public import QD.Proofs.Persist.FourthGood
public import QD.Proofs.Persist.TestsMono
public import QD.Lib.Walk

/-!
# Persistence: the column test at all unit vectors up to the exit

Proposition 8.11 (Step 4). For one family `F` and multi-index `k`, tested on a window
`[s_in, w]` (all of `[s_in, s_fin]` for the continuation; up to the first correction after which `k` is not tested with jumps),
`QD.Persist.Setup.column_chain` at each orientation, site and net point; on the complement of these `2 |Λ| |N|` events, with
the start `≤ 1/8`, the jumps `≤ 1/8` ((P3)) and the error terms `≤ 1/8`, the normalized column test is `≤ 3/8` at the net points,
and `QD.Persist.net_column` passes to all unit vectors: `(10/9)² · 3/8 ≤ 3/4`. The normalization `γ_{|k|}² h² U(ψ)` of the
displaced matrix `G^{[k]}` is that of the test for `G^{(k)} = γ_{|k|}⁻¹ G^{[k]}` (`columnWeight_smul`). The conclusion is
asked only at the times of a predicate `Q` (the times at which `k` is tested), inside the window.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Matrix NNReal ENNReal ComplexOrder

namespace QD.Persist

open QD.Lib.BranchRegularity

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {cstar a₀ b₀ : ℝ} {n : ℕ} {c : Cond} {E η : ℝ} {cont : Bool}
  {L R ε₂ δ J s₀ : ℝ} {sIn sFin : ℝ≥0} {qpol qstar qmaxIn : ℕ} {Cd : ℝ} {further : List (ℕ × ℝ)} {T : Finset ℝ≥0}
  {qmax : ℝ≥0 → ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} {H₀ : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₀ : Ω → Λ → ℂ}
  {H' Hpre : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g gpre : ℝ≥0 → Ω → Λ → ℂ}

/-- The column part of the tests for the pair `(γ, k)` at one time, right sides multiplied by `θ`. -/
@[expose] def ColumnK (θ hh : ℝ) (S : Matrix Λ Λ ℝ) (g₀ : Λ → ℂ) (γ : ℕ → ℝ) (k : Fin 3 → ℕ)
    (G₀ G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  ∀ G' ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)), ∀ x₀ : Λ, ∀ ψ : Fin M → ℂ, M3.IsUnitVec ψ →
    M4.ColumnTest θ hh S g₀ G₀ (orbDisplaceNorm γ k G') x₀ ψ

lemma columnWeight_smul {σ : Type*} [Fintype σ] [DecidableEq σ] (c : ℂ) (Z : Matrix (σ × Fin M) (σ × Fin M) ℂ) (x₀ : σ)
    (ψ : Fin M → ℂ) (y : σ) : M3.columnWeight (c • Z) x₀ ψ y = ‖c‖ ^ 2 * M3.columnWeight Z x₀ ψ y := by
  unfold M3.columnWeight M3.euclidNormSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (block (c • Z) y x₀ *ᵥ ψ) i = c * (block Z y x₀ *ᵥ ψ) i := by
    simp only [block, Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  rw [h, norm_mul, mul_pow]

/-- The column sum of `G^{(k)} = γ_{|k|}⁻¹ G^{[k]}`. -/
lemma columnSum_norm (γ : ℕ → ℝ) (k : Fin 3 → ℕ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (Wt : Λ → ℝ) (x₀ : Λ)
    (ψ : Fin M → ℂ) :
    ∑ y, Wt y * M3.columnWeight (orbDisplaceNorm γ k G) x₀ ψ y =
      (γ (multiIndexAbs k) ^ 2)⁻¹ * ∑ y, Wt y * M3.columnWeight (orbDisplace k G) x₀ ψ y := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [orbDisplaceNorm, columnWeight_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_pow, sq_abs]
  ring

/-- **From the net points to all unit vectors**, at one time, for one matrix and site. -/
lemma column_net_step (hnets : QD.M2NetsClaim.Stmt) {R ε : ℝ} (hR : 1 ≤ R) (hε0 : 0 < ε) (hε : ε * R ^ 2 ≤ 1 / 100)
    {N : Finset (EuclideanSpace ℂ (Fin M))} (hN : IsSphereNet M ε N) {Wt : Λ → ℝ} (hW : ∀ x, 0 ≤ Wt x)
    {G₀ Gk : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (x₀ : Λ)
    (hlo : (matImPart (block G₀ x₀ x₀) - ((R⁻¹ : ℝ) : ℂ) • 1).PosSemidef)
    (hhi : (((R : ℝ) : ℂ) • 1 - matImPart (block G₀ x₀ x₀)).PosSemidef) {c : ℝ} (hc : 0 ≤ c)
    (hnet : ∀ w ∈ N, ∑ y, Wt y * M3.columnWeight Gk x₀ w.ofLp y ≤ 3 / 8 * (M4.testU G₀ x₀ w.ofLp * c)) :
    ∀ ψ : Fin M → ℂ, M3.IsUnitVec ψ → ∑ y, Wt y * M3.columnWeight Gk x₀ ψ y ≤ 3 / 4 * (c * M4.testU G₀ x₀ ψ) := by
  have hR0 : 0 < R := by linarith
  obtain ⟨hUlo, hUhi, hUd⟩ := quad_net_hyps hR0 hlo hhi
  simp only [← testU_eq_quadRe] at hUlo hUhi hUd
  have hmain := net_column hnets hR hε0 hε hN (U := fun w => M4.testU G₀ x₀ w.ofLp) hUlo hUhi hUd Gk x₀ hW
    (c := 3 / 8 * c) (by positivity) (fun w hw => by
      have h1 := hnet w hw
      linarith)
  intro ψ hψ
  have hψ' := (isUnitVec_iff_norm ψ).1 hψ
  have h1 := hmain _ hψ'
  have hU : 0 ≤ M4.testU G₀ x₀ ψ := by
    have := hUlo _ hψ'
    exact le_trans (inv_nonneg.2 hR0.le) this
  have hc' : (10 / 9 : ℝ) ^ 2 * (3 / 8) ≤ 3 / 4 := by norm_num
  calc ∑ y, Wt y * M3.columnWeight Gk x₀ ψ y ≤ (10 / 9) ^ 2 * (3 / 8 * c) * M4.testU G₀ x₀ ψ := h1
    _ = ((10 / 9) ^ 2 * (3 / 8)) * (c * M4.testU G₀ x₀ ψ) := by ring
    _ ≤ 3 / 4 * (c * M4.testU G₀ x₀ ψ) := mul_le_mul_of_nonneg_right hc' (mul_nonneg hc hU)

/-- **The column test persists** for one family `F` and multi-index `k` on a window `[s_in, w]`: outside `2 |Λ| |N|` events
of conditional probability `(|T_w| + 1) · 2 exp(-x²/(16V))` each, the column part of the tests for `(γ_t, k)` holds with
`3/4` at every `t ∈ (s_in, s_ex]`, `t ≤ w`, with `Q t`. -/
theorem Setup.column_good (hS : Setup cstar a₀ b₀ n c E η cont L R ε₂ δ J s₀ sIn sFin qpol qstar qmaxIn Cd further T
      qmax P ℱ W H₀ g₀ H' Hpre g gpre) {w : ℝ≥0} (hw : sIn < w) (hwF : w ≤ sFin) (hnets : QD.M2NetsClaim.Stmt)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε * R ^ 2 ≤ 1 / 100) (hR1 : 1 ≤ R) {N : Finset (EuclideanSpace ℂ (Fin M))}
    (hN : IsSphereNet M ε N) (F : Option (ℕ × ℝ)) (k : Fin 3 → ℕ)
    (hWm : Measurable[ℱ sIn] fun ω => M4.weightField (walkMatrix c Λ) (g₀ ω))
    {A : Set Ω} (hA : MeasurableSet[ℱ sIn] A) {B Bv v : ℝ → ℝ} {K V x : ℝ} (hK0 : 0 ≤ K) (hV0 : 0 < V)
    (hx0 : 0 < x) (hx : 16 * V ≤ x ^ 2) (Q : ℝ≥0 → Prop) :
    let S := walkMatrix c Λ
    let z : ℂ := ⟨E, η⟩
    let hf : ℝ → ℝ := fun t => heightLength (1 - t) η
    let htf : ℝ → ℝ := fun u => if cont then hf u else heightLength (1 - u) 0
    let G₀ : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ω => shiftedResolvent (H₀ ω) S s₀ z (g₀ ω)
    let G : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => shiftedResolvent (H' t ω) S t z (g t ω)
    let Gpre : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => shiftedResolvent (Hpre t ω) S t z (gpre t ω)
    let ok : Ω → ℝ → Prop := fun ω t => okAt cont n L R ε₂ η (if 0 < η then scStieltjes z else mscBoundary E) z S J
      sIn sFin qpol qstar Cd further qmax (g₀ ω) (G₀ ω) (fun t => H' t ω) (fun t => g t ω) t
    let γ : ℝ → ℕ → ℝ := fun u => famGamma cont L J Cd η qstar F u
    let ξ : ℝ → ℝ := fun u => γ u (multiIndexAbs k) ^ 2 * hf u ^ 2
    let Y : Bool → Λ → (Fin M → ℂ) → ℝ≥0 → Ω → ℝ := fun adj x₀ ψ t ω =>
      (∑ y, M4.weightField S (g₀ ω) y * M3.columnWeight (orbDisplace k (Matrix.of (oriL adj (G t ω)))) x₀ ψ y) /
        (posFactor (M4.testU (G₀ ω) x₀ ψ) * ξ t)
    let Ypre : Bool → Λ → (Fin M → ℂ) → ℝ≥0 → Ω → ℝ := fun adj x₀ ψ t ω =>
      (∑ y, M4.weightField S (g₀ ω) y * M3.columnWeight (orbDisplace k (Matrix.of (oriL adj (Gpre t ω)))) x₀ ψ y) /
        (posFactor (M4.testU (G₀ ω) x₀ ψ) * ξ t)
    let Tw := T.filter fun u => sIn < u ∧ u ≤ w
    (∀ x₀ : Λ, ∀ ψ ∈ N, Measurable[ℱ sIn] fun ω => M4.testU (G₀ ω) x₀ ψ.ofLp) →
    (∀ u : ℝ≥0, sIn ≤ u → u ≤ w → 0 < ξ u) → (∀ u u' : ℝ≥0, sIn ≤ u → u ≤ u' → u' ≤ w → ξ u ≤ ξ u') →
    -- Lemma 8.19 where the bounds hold (`QD.Persist.column_ok`), at the net points
    (∀ (adj : Bool) (x₀ : Λ), ∀ ψ ∈ N, ∀ ω (t : ℝ≥0), sIn ≤ t → t < w → ok ω t →
      let Ξ : ℝ → ℝ := fun u => ξ u * M4.testU (G₀ ω) x₀ ψ.ofLp
      let φ : ((Λ × Fin M) → (Λ × Fin M) → ℂ) × ((Λ → ℝ) × (Fin M → ℂ)) → ℝ := fun q =>
        ∑ y, q.2.1 y * M3.columnWeight (orbDisplace k (Matrix.of q.1)) x₀ q.2.2 y
      let p : (Λ → ℝ) × (Fin M → ℂ) := (M4.weightField S (g₀ ω), ψ.ofLp)
      (∀ u, (sIn : ℝ) ≤ u → u ≤ w → 0 < Ξ u) ∧
      (∀ t₁ t₂, (sIn : ℝ) ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ w →
        IntervalIntegrable (fun u => 3 / 4 * (multiIndexAbs k : ℝ) * htf u ^ 2 + hf u ^ 2) volume t₁ t₂ ∧
        ∫ u in t₁..t₂, 3 / 4 * (multiIndexAbs k : ℝ) * htf u ^ 2 + hf u ^ 2 ≤ Real.log (Ξ t₂) - Real.log (Ξ t₁)) ∧
      fderiv ℝ (fun Z => φ (Z, p)) (oriL adj (G t ω)) (oriL adj (resolventDrift S t (G t ω))) +
          (1 / 2 : ℝ) * ∑ ι, fderiv ℝ (fderiv ℝ fun Z => φ (Z, p)) (oriL adj (G t ω))
            (oriL adj (resolventNoise S t (G t ω) ι)) (oriL adj (resolventNoise S t (G t ω) ι)) ≤ B t * Ξ t ∧
      ∑ ι, fderiv ℝ (fun Z => φ (Z, p)) (oriL adj (G t ω)) (oriL adj (resolventNoise S t (G t ω) ι)) ^ 2 ≤
        Bv t * Ξ t ^ 2) →
    (∀ u, (sIn : ℝ) ≤ u → u ≤ w →
      B u ≤ 1 / 16 * (3 / 4 * (multiIndexAbs k : ℝ) * htf u ^ 2 + hf u ^ 2) + K * hf u ^ 2) →
    (∀ u, (sIn : ℝ) ≤ u → u ≤ w → hf u ≤ n → Bv u ≤ v u) →
    IntervalIntegrable v volume sIn w → (∀ s ∈ Icc (sIn : ℝ) w, 0 ≤ v s) → ∫ s in (sIn : ℝ)..w, v s ≤ V →
    -- the start, the jumps ((P3)) and the error terms
    (∀ ω, ok ω sIn → ColumnK (1 / 8) (hf sIn) S (g₀ ω) (γ sIn) k (G₀ ω) (G sIn ω)) →
    (∀ ω (t : ℝ≥0), sIn < t → (t : ℝ) ≤ M4.exitTime sIn sFin (ok ω) → t ≤ w → Q t → ∀ (adj : Bool) (x₀ : Λ),
      ∀ ψ ∈ N, ∑ u ∈ Tw with u ≤ t, |Y adj x₀ ψ.ofLp u ω - Ypre adj x₀ ψ.ofLp u ω| ≤ 1 / 8) →
    (∀ ω (t : ℝ≥0), sIn < t → (t : ℝ) ≤ M4.exitTime sIn sFin (ok ω) → t ≤ w → Q t →
      K * (∫ s in (sIn : ℝ)..t, hf s ^ 2) + 2 * x * (Tw.card + 1) ≤ 1 / 8) →
    P (A ∩ {ω | ∃ t : ℝ≥0, sIn < t ∧ (t : ℝ) ≤ M4.exitTime sIn sFin (ok ω) ∧ t ≤ w ∧ Q t ∧
        ¬ ColumnK (3 / 4) (hf t) S (g₀ ω) (γ t) k (G₀ ω) (G t ω)}) ≤
      ((2 * Fintype.card Λ * N.card : ℕ) : ℝ≥0∞) *
        (((Tw.card + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (2 * Real.exp (-(x ^ 2 / (16 * V)))) * P A) := by
  intro S z hf htf G₀ G Gpre ok γ ξ Y Ypre Tw hU hξ0 hξ hF hK hBv hvi hv0 hV hstart hjump hint
  classical
  let I : Finset (Bool × Λ × EuclideanSpace ℂ (Fin M)) := Finset.univ ×ˢ (Finset.univ ×ˢ N)
  let Eb : Bool × Λ × EuclideanSpace ℂ (Fin M) → Set Ω := fun i => {ω | ∃ t : ℝ≥0, sIn ≤ t ∧ t ≤ w ∧
      (t : ℝ) ≤ M4.exitTime sIn sFin (ok ω) ∧
      ξ sIn / ξ t * Y i.1 i.2.1 i.2.2.ofLp sIn ω + 1 / 16 * (1 - ξ sIn / ξ t) +
        (K * (∫ s in (sIn : ℝ)..t, hf s ^ 2) + 2 * x * (Tw.card + 1) +
          ∑ u ∈ Tw with u ≤ t, |Y i.1 i.2.1 i.2.2.ofLp u ω - Ypre i.1 i.2.1 i.2.2.ofLp u ω|) <
        Y i.1 i.2.1 i.2.2.ofLp t ω}
  have hE : ∀ i ∈ I, P (A ∩ Eb i) ≤
      ((Tw.card + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (2 * Real.exp (-(x ^ 2 / (16 * V)))) * P A := by
    rintro ⟨adj, x₀, ψ⟩ hi
    have hψ : ψ ∈ N := (Finset.mem_product.1 (Finset.mem_product.1 hi).2).2
    exact hS.column_chain hw hwF adj x₀ F k ψ.ofLp hWm hA hK0 hV0 hx0 hx (hU x₀ ψ hψ) hξ0 hξ (hF adj x₀ ψ hψ) hK hBv
      hvi hv0 hV
  have hsub : A ∩ {ω | ∃ t : ℝ≥0, sIn < t ∧ (t : ℝ) ≤ M4.exitTime sIn sFin (ok ω) ∧ t ≤ w ∧ Q t ∧
      ¬ ColumnK (3 / 4) (hf t) S (g₀ ω) (γ t) k (G₀ ω) (G t ω)} ⊆ ⋃ i ∈ I, A ∩ Eb i := by
    rintro ω ⟨hωA, t, ht1, ht2, htw, hQ, hbad⟩
    by_contra hnot
    simp only [Set.mem_iUnion, not_exists] at hnot
    have hgood : ∀ i ∈ I, ω ∉ Eb i := fun i hi hω => hnot i hi ⟨hωA, hω⟩
    apply hbad
    have hok : ok ω sIn := QD.Lib.RegularStop.ok_of_lt_exitTime le_rfl (lt_of_lt_of_le (NNReal.coe_lt_coe.2 ht1) ht2)
    have hbasic := hok.2.1.2.2
    have hξs : 0 < ξ sIn := hξ0 sIn le_rfl hw.le
    have hξt : 0 < ξ t := hξ0 t ht1.le htw
    have hρ1 : ξ sIn / ξ t ≤ 1 := (div_le_one hξt).2 (hξ sIn t le_rfl ht1.le htw)
    have hρ0 : 0 ≤ ξ sIn / ξ t := (div_pos hξs hξt).le
    have hR0 : 0 < R := by linarith
    have hWnn : ∀ y, 0 ≤ M4.weightField S (g₀ ω) y :=
      weightField_nonneg_of_branch (QD.Lib.Walk.walkMatrix_nonneg (fun x j => hS.hc0.le.trans (hS.hc x j)) hS.hdeg)
        (hS.hg₀ ω)
    have hγ : ∀ u : ℝ≥0, sIn ≤ u → u ≤ w → γ u (multiIndexAbs k) ^ 2 * hf u ^ 2 = ξ u := fun _ _ _ => rfl
    have key : ∀ (adj : Bool) (x₀ : Λ), ∀ ψ : Fin M → ℂ, M3.IsUnitVec ψ →
        M4.ColumnTest (3 / 4) (hf t) S (g₀ ω) (G₀ ω) (orbDisplaceNorm (γ t) k (if adj then (G t ω)ᴴ else G t ω))
          x₀ ψ := by
      intro adj x₀
      obtain ⟨hlo, hhi, -⟩ := hbasic x₀
      have hUpos : ∀ w' : EuclideanSpace ℂ (Fin M), ‖w'‖ = 1 → 0 < M4.testU (G₀ ω) x₀ w'.ofLp := fun w' hw' => by
        rw [testU_eq_quadRe]
        exact lt_of_lt_of_le (inv_pos.2 hR0) ((quad_net_hyps hR0 hlo hhi).1 w' hw')
      have hnet := column_net_step hnets hR1 hε0 hε hN hWnn x₀ hlo hhi (c := ξ t) hξt.le
        (Gk := orbDisplace k (if adj then (G t ω)ᴴ else G t ω)) fun w' hw' => by
        have hU0 := hUpos w' (hN.1 w' hw')
        have hi : (adj, x₀, w') ∈ I :=
          Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_product.2 ⟨Finset.mem_univ _, hw'⟩⟩
        have hng := hgood _ hi
        simp only [Eb, Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hng
        have hYt := hng t ht1.le htw ht2
        have hY0 : Y adj x₀ w'.ofLp sIn ω ≤ 1 / 8 := by
          have h0 := hstart ω hok (if adj then (G sIn ω)ᴴ else G sIn ω) (by cases adj <;> simp) x₀ w'.ofLp
            ((isUnitVec_iff_norm _).2 (by simpa using hN.1 w' hw'))
          unfold M4.ColumnTest at h0
          rw [columnSum_norm] at h0
          have hγ0 : 0 < γ sIn (multiIndexAbs k) ^ 2 := by
            have := hξs
            simp only [ξ] at this
            exact pos_of_mul_pos_left this (sq_nonneg _)
          simp only [Y, oriL_apply, Equiv.apply_symm_apply, posFactor_of_pos hU0]
          rw [div_le_iff₀ (mul_pos hU0 hξs)]
          rw [inv_mul_le_iff₀ hγ0] at h0
          simp only [ξ]
          linarith
        have hJ := hjump ω t ht1 ht2 htw hQ adj x₀ w' hw'
        have hI := hint ω t ht1 ht2 htw hQ
        have hYt' : Y adj x₀ w'.ofLp t ω ≤ 3 / 8 := by
          have h1 : ξ sIn / ξ t * Y adj x₀ w'.ofLp sIn ω ≤ ξ sIn / ξ t * (1 / 8) :=
            mul_le_mul_of_nonneg_left hY0 hρ0
          nlinarith
        simp only [Y, oriL_apply, Equiv.apply_symm_apply, posFactor_of_pos hU0] at hYt'
        rw [div_le_iff₀ (mul_pos hU0 hξt)] at hYt'
        linarith
      intro ψ hψ
      have h1 := hnet ψ hψ
      unfold M4.ColumnTest
      rw [columnSum_norm]
      have hγ0 : 0 < γ t (multiIndexAbs k) ^ 2 := by
        have := hξt
        simp only [ξ] at this
        exact pos_of_mul_pos_left this (sq_nonneg _)
      rw [inv_mul_le_iff₀ hγ0]
      simp only [ξ] at h1
      linarith
    intro G' hG' x₀ ψ hψ
    rcases hG' with rfl | hG'
    · exact key false x₀ ψ hψ
    · rw [Set.mem_singleton_iff] at hG'
      subst hG'
      exact key true x₀ ψ hψ
  have hcard : I.card = 2 * Fintype.card Λ * N.card := by
    simp only [I, Finset.card_product, Finset.card_univ, Fintype.card_bool]
    ring
  calc P (A ∩ _) ≤ P (⋃ i ∈ I, A ∩ Eb i) := measure_mono hsub
    _ ≤ ∑ i ∈ I, P (A ∩ Eb i) := measure_biUnion_finset_le I _
    _ ≤ ∑ _i ∈ I, ((Tw.card + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (2 * Real.exp (-(x ^ 2 / (16 * V)))) * P A :=
      Finset.sum_le_sum hE
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hcard]

end QD.Persist
