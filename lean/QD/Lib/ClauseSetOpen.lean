module

public import QD.Defs.M8.Stopping
public import QD.Statements.M1.Stability
public import QD.Lib.BranchMeasurable
public import QD.Lib.DistOppLimit
public import QD.Lib.CellAverage
public import QD.Lib.PropagationShared
public import QD.Lib.RelNormForms
public import QD.Lib.OrbSiteFacts
public import QD.Lib.Walk
public import QD.Lib.Resolvent
public import QD.Lib.BlockDecay
public import QD.Lib.SiteBounds
public import Mathlib.Topology.Maps.Proper.Basic

/-!
# Library: the clauses of the stopping rule of §13 form an open set

The clauses (i)-(iii) of the stopping rule at one parameter (§13.2) are strict inequalities of
quantities continuous in the time, the trace field and the resolvents (Definition 8.10). Hence the set of states at which they
hold is open (`isOpen_body`). The upper solution is continuous in the Hermitian input and the time (`exists_continuous_upper`,
from Proposition 5.1), and along continuous paths "the clauses hold at every time of a compact interval" is a measurable event
(`measurableSet_forall_stopClauses`). (Moved from the proof of `M8CorrectionRuleClaim`.)
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Matrix ComplexConjugate ENNReal NNReal ComplexOrder

namespace QD.Lib.ClauseSetOpen

open QD.Lib.BranchRegularity QD.Lib.DistOppLimit QD.Lib.RelNormForms

section Open

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {P : Type*} [TopologicalSpace P]

/-- The clauses of the stopping rule at one parameter `z`, for the trace field `g` and the resolvents `G`, `G₀`. -/
def Body (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (ℓin μ : ℝ) (qpol qstar qmax : ℕ) (z : ℂ) (t : ℝ) (g : Λ → ℂ)
    (G G₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g₀ : Λ → ℂ) : Prop :=
  distFromWalk S 𝒬 t z (conj z) (scStieltjes z) (scStieltjes (conj z)) g (fun x => conj (g x)) (twoRes G Gᴴ) <
      ENNReal.ofReal μ ∧
    distSame (1 - t) z.im (twoRes G G) (walkKernel S t (scStieltjes z) (scStieltjes z)) < μ ∧
    (∀ x y : Λ, matOpNorm (block (G - G₀) x y) < ℓin ^ (-0.01 : ℝ)) ∧
    (heightLength (1 - t) 0 ≤ 2 * heightLength (1 - t) z.im →
      ∀ i : Fin 3, displacementError (1 - t) z.im i (twoRes G Gᴴ)
        (walkKernel S t (scStieltjes z) (scStieltjes (conj z))) < 1) ∧
    M8.JumpTestsStrict S g₀ G₀ G ℓin z.im t qpol qstar qmax ∧
    M8.JumpWeightedStrict S ℓin t z.im qstar g₀ G ∧ M8.JumpWeightedStrict S ℓin t z.im qstar g₀ Gᴴ

/-- The orbital tests with jumps hold strictly on an open set. -/
lemma isOpen_jumpTestsStrict (S : Matrix Λ Λ ℝ) {ℓin : ℝ} (hL : 0 < ℓin) (η : ℝ) (hη : 0 ≤ η) (qpol qstar qmax : ℕ)
    {t : P → ℝ} {g₀ : P → Λ → ℂ} {G₀ G : P → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (ht : Continuous t)
    (ht1 : ∀ x, t x < 1) (hg₀ : Continuous g₀) (hG₀ : Continuous G₀) (hG : Continuous G) :
    IsOpen {x | M8.JumpTestsStrict S (g₀ x) (G₀ x) (G x) ℓin η (t x) qpol qstar qmax} := by
  set K := (M8.ordersUpTo qmax).filter fun k => qstar ≤ multiIndexAbs k with hK
  set γ : P → ℕ → ℝ := fun x => M3.jumpDenominators ℓin (heightLength (1 - t x) 0) qstar with hγ
  set h : P → ℝ := fun x => heightLength (1 - t x) η with hh
  have hh0 : ∀ x, 0 < 1 - t x + 0 := fun x => by linarith [ht1 x]
  have hhc : Continuous h := continuous_iff_continuousAt.2 fun x =>
    (continuousAt_heightLength (by linarith [ht1 x])).comp (f := t) ht.continuousAt
  have hhtc : Continuous fun x => heightLength (1 - t x) 0 := continuous_iff_continuousAt.2 fun x =>
    (continuousAt_heightLength (hh0 x)).comp (f := t) ht.continuousAt
  have hγc : ∀ j, Continuous fun x => γ x j := fun j => continuous_iff_continuousAt.2 fun x =>
    (continuousAt_jumpDenominators qstar j).comp (f := fun x => heightLength (1 - t x) 0) hhtc.continuousAt
  have hγ0 : ∀ x j, γ x j ≠ 0 := fun x j => (jumpDenominators_pos hL (heightLength_pos (hh0 x)) qstar j).ne'
  have hmem : ∀ (x : P) (Q : (ℕ → ℝ) × (Fin 3 → ℕ) → Prop),
      (∀ p ∈ M4.jumpTested ℓin (heightLength (1 - t x) 0) qstar qmax, Q p) ↔ ∀ k ∈ K, Q (γ x, k) := by
    intro x Q
    have hk : ∀ k, k ∈ K ↔ qstar ≤ multiIndexAbs k ∧ multiIndexAbs k ≤ qmax := by
      intro k
      simp only [hK, M8.ordersUpTo, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
      constructor
      · rintro ⟨⟨-, h2⟩, h1⟩
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨⟨fun i => Nat.lt_succ_of_le (le_trans ?_ h2), h2⟩, h1⟩
        exact Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    constructor
    · intro H k hkK
      exact H _ ⟨rfl, (hk k).1 hkK⟩
    · rintro H ⟨γ', k⟩ ⟨rfl, h1⟩
      exact H k ((hk k).2 h1)
  -- one orientation
  have key : ∀ G' : P → Matrix (Λ × Fin M) (Λ × Fin M) ℂ, Continuous G' → IsOpen {x |
      (∀ x₀ : Λ, ∀ ψ : Fin M → ℂ, M3.IsUnitVec ψ →
        ∑ a, M3.columnWeight (G' x) x₀ ψ a ^ 2 < M4.wJump ℓin (h x) ∧
          ∀ k ∈ K, ∑ a, M4.weightField S (g₀ x) a * M3.columnWeight (orbDisplaceNorm (γ x) k (G' x)) x₀ ψ a <
            h x ^ 2 * M4.testU (G₀ x) x₀ ψ) ∧
      ∀ k ∈ K, (∀ a b, matOpNorm (block (orbDisplaceNorm (γ x) k (G' x)) a b) < M4.bJump ℓin) ∧
        max (schattenNorm (2 * qpol) (orbProjSet M Λ * M4.weightedDisplaced S (g₀ x) (γ x) k (G' x)))
            (schattenNorm (2 * qpol) (M4.weightedDisplaced S (g₀ x) (γ x) k (G' x) * orbProjSet M Λ)) <
          M4.fJump ℓin * h x ^ 2} := by
    intro G' hG'
    have hD : ∀ k : Fin 3 → ℕ, Continuous fun x => orbDisplaceNorm (γ x) k (G' x) := by
      intro k
      unfold orbDisplaceNorm
      refine Continuous.smul (Continuous.inv₀ (Complex.continuous_ofReal.comp (hγc _)) fun x => ?_)
        ((continuous_orbDisplace k).comp hG')
      exact Complex.ofReal_ne_zero.2 (hγ0 x _)
    have hU : IsCompact {ψ : Fin M → ℂ | M3.IsUnitVec ψ} := by
      refine Metric.isCompact_of_isClosed_isBounded (isClosed_eq ?_ continuous_const) ?_
      · unfold M3.euclidNormSq
        fun_prop
      · refine (Metric.isBounded_closedBall (x := (0 : Fin M → ℂ)) (r := 1)).subset fun ψ hψ => ?_
        rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
        intro i
        have h1 : ‖ψ i‖ ^ 2 ≤ 1 :=
          (Finset.single_le_sum (f := fun i => ‖ψ i‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans_eq hψ
        nlinarith [norm_nonneg (ψ i)]
    have hcw : ∀ (A : P → Matrix (Λ × Fin M) (Λ × Fin M) ℂ), Continuous A → ∀ (x₀ a : Λ),
        Continuous fun q : P × (Fin M → ℂ) => M3.columnWeight (A q.1) x₀ q.2 a := by
      intro A hA x₀ a
      unfold M3.columnWeight M3.euclidNormSq
      refine continuous_finsetSum _ fun i _ => (Continuous.norm ?_).pow 2
      exact (continuous_apply i).comp
        (((continuous_block a x₀).comp (hA.comp continuous_fst)).matrix_mulVec continuous_snd)
    have hTU : ∀ x₀ : Λ, Continuous fun q : P × (Fin M → ℂ) => M4.testU (G₀ q.1) x₀ q.2 := by
      intro x₀
      unfold M4.testU matImPart
      refine Complex.continuous_re.comp (continuous_snd.star.dotProduct (Continuous.matrix_mulVec ?_ continuous_snd))
      have hb := (continuous_block x₀ x₀).comp (hG₀.comp (continuous_fst (Y := Fin M → ℂ)))
      exact (continuous_const_smul ((2 * Complex.I)⁻¹)).comp (hb.sub hb.matrix_conjTranspose)
    have hwf : ∀ a : Λ, Continuous fun x => M4.weightField S (g₀ x) a := fun a =>
      (continuous_weightField S a).comp hg₀
    have h1 : IsOpen {x | ∀ x₀ : Λ, ∀ ψ ∈ {ψ : Fin M → ℂ | M3.IsUnitVec ψ},
        ∑ a, M3.columnWeight (G' x) x₀ ψ a ^ 2 < M4.wJump ℓin (h x) ∧
          ∀ k ∈ K, ∑ a, M4.weightField S (g₀ x) a * M3.columnWeight (orbDisplaceNorm (γ x) k (G' x)) x₀ ψ a <
            h x ^ 2 * M4.testU (G₀ x) x₀ ψ} := by
      refine isOpen_iff_mem_nhds.2 fun x hx => ?_
      refine eventually_all.2 fun x₀ => hU.eventually_forall_of_forall_eventually fun ψ hψ => ?_
      have hopen : IsOpen {q : P × (Fin M → ℂ) |
          ∑ a, M3.columnWeight (G' q.1) x₀ q.2 a ^ 2 < M4.wJump ℓin (h q.1) ∧
            ∀ k ∈ K, ∑ a, M4.weightField S (g₀ q.1) a *
                M3.columnWeight (orbDisplaceNorm (γ q.1) k (G' q.1)) x₀ q.2 a <
              h q.1 ^ 2 * M4.testU (G₀ q.1) x₀ q.2} := by
        have hhq : Continuous fun q : P × (Fin M → ℂ) => h q.1 := hhc.comp continuous_fst
        refine IsOpen.and (isOpen_lt (continuous_finsetSum _ fun a _ => (hcw G' hG' x₀ a).pow 2) ?_) ?_
        · unfold M4.wJump
          exact continuous_const.mul (hhq.pow 2)
        · simp only [ofPred_forall]
          refine isOpen_biInter_finset fun k _ => isOpen_lt ?_ ((hhq.pow 2).mul (hTU x₀))
          exact continuous_finsetSum _ fun a _ => ((hwf a).comp continuous_fst).mul (hcw _ (hD k) x₀ a)
      exact hopen.mem_nhds (hx x₀ ψ hψ)
    refine IsOpen.and h1 ?_
    simp only [ofPred_forall]
    refine isOpen_biInter_finset fun k _ => IsOpen.and ?_ ?_
    · simp only [ofPred_forall]
      exact isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b =>
        isOpen_lt (continuous_matOpNorm.comp ((continuous_block a b).comp (hD k))) continuous_const
    · have hW : Continuous fun x => M4.weightedDisplaced S (g₀ x) (γ x) k (G' x) := by
        have hdg : Continuous fun x => (orbDiag (fun a => ((√(M4.weightField S (g₀ x) a) : ℝ) : ℂ)) :
            Matrix (Λ × Fin M) (Λ × Fin M) ℂ) := by
          unfold orbDiag
          refine Continuous.matrix_diagonal (continuous_pi fun a => ?_)
          exact Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (hwf a.1))
        exact (hdg.matrix_mul (hD k)).matrix_mul hdg
      have hS : ∀ A : P → Matrix (Λ × Fin M) (Λ × Fin M) ℂ, Continuous A →
          Continuous fun x => schattenNorm (2 * qpol) (A x) := by
        intro A hA
        rcases Nat.eq_zero_or_pos qpol with h0 | h0
        · have e : (fun x => schattenNorm (2 * qpol) (A x)) = fun _ => 1 := by
            funext x
            simp [schattenNorm, h0]
          rw [e]
          exact continuous_const
        · exact (continuous_schattenNorm (by positivity)).comp hA
      refine isOpen_lt (Continuous.max (hS _ (continuous_const.matrix_mul hW))
        (hS _ (hW.matrix_mul continuous_const))) (continuous_const.mul (hhc.pow 2))
  have e : {x | M8.JumpTestsStrict S (g₀ x) (G₀ x) (G x) ℓin η (t x) qpol qstar qmax} =
      {x | ∀ G' ∈ ({G x, (G x)ᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)),
        (∀ x₀ : Λ, ∀ ψ : Fin M → ℂ, M3.IsUnitVec ψ →
          ∑ a, M3.columnWeight G' x₀ ψ a ^ 2 < M4.wJump ℓin (h x) ∧
            ∀ k ∈ K, ∑ a, M4.weightField S (g₀ x) a * M3.columnWeight (orbDisplaceNorm (γ x) k G') x₀ ψ a <
              h x ^ 2 * M4.testU (G₀ x) x₀ ψ) ∧
        ∀ k ∈ K, (∀ a b, matOpNorm (block (orbDisplaceNorm (γ x) k G') a b) < M4.bJump ℓin) ∧
          max (schattenNorm (2 * qpol) (orbProjSet M Λ * M4.weightedDisplaced S (g₀ x) (γ x) k G'))
              (schattenNorm (2 * qpol) (M4.weightedDisplaced S (g₀ x) (γ x) k G' * orbProjSet M Λ)) <
            M4.fJump ℓin * h x ^ 2} := by
    ext x
    unfold M8.JumpTestsStrict M8.OrbitalTestsStrictAt
    refine forall₂_congr fun G' _ => and_congr ?_ ?_
    · refine forall_congr' fun x₀ => forall₂_congr fun ψ _ => and_congr Iff.rfl ?_
      exact hmem x (fun p => ∑ a, M4.weightField S (g₀ x) a *
        M3.columnWeight (orbDisplaceNorm p.1 p.2 G') x₀ ψ a < h x ^ 2 * M4.testU (G₀ x) x₀ ψ)
    · refine (hmem x (fun p => (∀ a b, matOpNorm (block (orbDisplaceNorm p.1 p.2 G') a b) < M4.bJump ℓin) ∧
        ∀ Λ' ∈ ({Λ} : Set (Finset (Fin 3 → ℤ))),
          max (schattenNorm (2 * qpol) (orbProjSet M Λ' * M4.weightedDisplaced S (g₀ x) p.1 p.2 G'))
              (schattenNorm (2 * qpol) (M4.weightedDisplaced S (g₀ x) p.1 p.2 G' * orbProjSet M Λ')) <
            M4.fJump ℓin * h x ^ 2)).trans ?_
      simp only [mem_singleton_iff, forall_eq]
  rw [e]
  simp only [mem_insert_iff, mem_singleton_iff, forall_eq_or_imp, forall_eq]
  exact IsOpen.and (key G hG) (key _ hG.matrix_conjTranspose)

/-- (8.11) holds strictly in its range on an open set. -/
lemma isOpen_jumpWeightedStrict (S : Matrix Λ Λ ℝ) {ℓin : ℝ} (hL : 0 < ℓin) {η : ℝ} (hη : 0 ≤ η) (qstar : ℕ)
    {t : P → ℝ} {g₀ : P → Λ → ℂ} {G : P → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (ht : Continuous t)
    (ht1 : ∀ x, t x < 1) (hg₀ : Continuous g₀) (hG : Continuous G) :
    IsOpen {x | M8.JumpWeightedStrict S ℓin (t x) η qstar (g₀ x) (G x)} := by
  have hh0 : ∀ x, 0 < 1 - t x + 0 := fun x => by linarith [ht1 x]
  have hhc : Continuous fun x => heightLength (1 - t x) η := continuous_iff_continuousAt.2 fun x =>
    (continuousAt_heightLength (by linarith [ht1 x])).comp (f := t) ht.continuousAt
  have hhtc : Continuous fun x => heightLength (1 - t x) 0 := continuous_iff_continuousAt.2 fun x =>
    (continuousAt_heightLength (hh0 x)).comp (f := t) ht.continuousAt
  have e : {x | M8.JumpWeightedStrict S ℓin (t x) η qstar (g₀ x) (G x)} =
      {x | heightLength (1 - t x) 0 ≤ heightLength (1 - t x) η * ℓin ^ (1 / 10 ^ 8 : ℝ)}ᶜ ∪
      ⋂ k ∈ (M8.ordersUpTo qstar).filter (fun k => 0 < multiIndexAbs k ∧ multiIndexAbs k < qstar), ⋂ y : Λ,
        {x | ∑ a, M4.weightField S (g₀ x) a * ((displacementMonomial k (a.1 - y.1) : ℝ) ^ 2 /
            M3.jumpDenominators ℓin (heightLength (1 - t x) 0) qstar (multiIndexAbs k) ^ 2) *
              (twoRes (G x) (G x)ᴴ a y + twoRes (G x) (G x)ᴴ y a).re <
          (3 : ℝ) ^ (-(2 * (qstar : ℝ))) / 100 *
            ((heightLength (1 - t x) 0 ^ 2) ^ (1 - (multiIndexAbs k : ℝ) / qstar) *
              (heightLength (1 - t x) η ^ 2) ^ ((multiIndexAbs k : ℝ) / qstar)) * (g₀ x y).im} := by
    ext x
    have hk : ∀ k, k ∈ (M8.ordersUpTo qstar).filter (fun k => 0 < multiIndexAbs k ∧ multiIndexAbs k < qstar) ↔
        0 < multiIndexAbs k ∧ multiIndexAbs k < qstar := by
      intro k
      simp only [M8.ordersUpTo, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
      refine ⟨fun h => h.2, fun h => ⟨⟨fun i => Nat.lt_succ_of_le (le_trans ?_ h.2.le), h.2.le⟩, h⟩⟩
      exact Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    simp only [M8.JumpWeightedStrict, mem_union, mem_compl_iff, mem_iInter, mem_ofPred_eq, hk, and_imp]
    exact imp_iff_not_or
  rw [e]
  refine IsOpen.union (isClosed_le hhtc (hhc.mul continuous_const)).isOpen_compl
    (isOpen_biInter_finset fun k _ => isOpen_iInter_of_finite fun y => ?_)
  have hγ : Continuous fun x => M3.jumpDenominators ℓin (heightLength (1 - t x) 0) qstar (multiIndexAbs k) :=
    continuous_iff_continuousAt.2 fun x => (continuousAt_jumpDenominators qstar _).comp
      (f := fun x => heightLength (1 - t x) 0) hhtc.continuousAt
  have hγ0 : ∀ x, M3.jumpDenominators ℓin (heightLength (1 - t x) 0) qstar (multiIndexAbs k) ^ 2 ≠ 0 := fun x =>
    pow_ne_zero _ (jumpDenominators_pos hL (heightLength_pos (hh0 x)) qstar _).ne'
  have hX : Continuous fun x => twoRes (G x) (G x)ᴴ := continuous_twoRes_adj.comp hG
  refine isOpen_lt (continuous_finsetSum _ fun a _ => ?_) ?_
  · refine (((continuous_weightField S a).comp hg₀).mul (continuous_const.div (hγ.pow 2) hγ0)).mul ?_
    exact Complex.continuous_re.comp ((hX.matrix_elem a y).add (hX.matrix_elem y a))
  · refine (continuous_const.mul (Continuous.mul ?_ ?_)).mul
      (Complex.continuous_im.comp ((continuous_apply y).comp hg₀))
    · exact (hhtc.pow 2).rpow_const fun x => Or.inl (pow_pos (heightLength_pos (hh0 x)) 2).ne'
    · exact (hhc.pow 2).rpow_const fun x => Or.inl
        (pow_pos (heightLength_pos (by linarith [ht1 x])) 2).ne'

section L2

open scoped Matrix.Norms.L2Operator

/-- The relative norm is upper semicontinuous along continuous forms bounded below and continuous matrices. -/
lemma upperSemicontinuous_relNorm {n : Type*} [Fintype n] [DecidableEq n] {Φ Y : P → Matrix n n ℂ}
    (hΦ : Continuous Φ) (hY : Continuous Y)
    (hpos : ∀ x, ∀ f : n → ℂ, f ≠ 0 → 0 < (star f ⬝ᵥ (Φ x *ᵥ f)).re) :
    UpperSemicontinuous fun x => relNorm (Φ x) (Y x) := by
  intro x₀ e he
  obtain ⟨r, hr0, hr, hre⟩ := ENNReal.lt_iff_exists_real_btwn.1 he
  obtain ⟨r', -, hr', hr'e⟩ := ENNReal.lt_iff_exists_real_btwn.1 hre
  have hrr : r < r' := (ENNReal.ofReal_lt_ofReal_iff'.1 hr').1
  have hlen : ∀ x, ∀ f : n → ℂ, f ≠ 0 → 0 < formLen (Φ x) f := fun x f hf => Real.sqrt_pos.2 (hpos x f hf)
  have hcl : ∀ v : P × (n → ℂ) × (n → ℂ) → (n → ℂ), Continuous v → Continuous fun p => formLen (Φ p.1) (v p) := by
    intro v hv
    exact Real.continuous_sqrt.comp (Complex.continuous_re.comp
      (hv.star.dotProduct ((hΦ.comp continuous_fst).matrix_mulVec hv)))
  set K : Set ((n → ℂ) × (n → ℂ)) := Metric.sphere 0 1 ×ˢ Metric.sphere 0 1 with hK
  have hKc : IsCompact K := (isCompact_sphere _ _).prod (isCompact_sphere _ _)
  have hne : ∀ f : n → ℂ, f ∈ Metric.sphere (0 : n → ℂ) 1 → f ≠ 0 := by
    intro f hf h
    simp [h] at hf
  have hev : ∀ᶠ x in 𝓝 x₀, ∀ p ∈ K, ‖star p.1 ⬝ᵥ (Y x *ᵥ p.2)‖ < r' * formLen (Φ x) p.1 * formLen (Φ x) p.2 := by
    refine hKc.eventually_forall_of_forall_eventually fun p hp => ?_
    have hopen : IsOpen {q : P × (n → ℂ) × (n → ℂ) |
        ‖star q.2.1 ⬝ᵥ (Y q.1 *ᵥ q.2.2)‖ < r' * formLen (Φ q.1) q.2.1 * formLen (Φ q.1) q.2.2} := by
      have h1 : Continuous fun q : P × (n → ℂ) × (n → ℂ) => q.2.1 := continuous_fst.comp continuous_snd
      have h2 : Continuous fun q : P × (n → ℂ) × (n → ℂ) => q.2.2 := continuous_snd.comp continuous_snd
      exact isOpen_lt (continuous_norm.comp (h1.star.dotProduct ((hY.comp continuous_fst).matrix_mulVec h2)))
        ((continuous_const.mul (hcl _ h1)).mul (hcl _ h2))
    refine hopen.mem_nhds ?_
    have hb := norm_form_le_of_relNorm_le hr0 hr.le p.1 p.2
    refine hb.trans_lt ?_
    exact mul_lt_mul (mul_lt_mul_of_pos_right hrr (hlen x₀ _ (hne _ hp.1))) le_rfl (hlen x₀ _ (hne _ hp.2))
      (mul_nonneg (hr0.trans hrr.le) (formLen_nonneg _ _))
  filter_upwards [hev] with x hx
  refine lt_of_le_of_lt (relNorm_le_of_norm_form_le (hr0.trans hrr.le) fun f w => ?_) hr'e
  by_cases hf : f = 0
  · simp [hf, formLen]
  by_cases hw : w = 0
  · simp [hw, formLen]
  have hf' : (0 : ℝ) < ‖f‖ := norm_pos_iff.2 hf
  have hw' : (0 : ℝ) < ‖w‖ := norm_pos_iff.2 hw
  have hunit : ∀ v : n → ℂ, v ≠ 0 → ((‖v‖⁻¹ : ℝ) : ℂ) • v ∈ Metric.sphere (0 : n → ℂ) 1 := by
    intro v hv
    have h : (0 : ℝ) < ‖v‖ := norm_pos_iff.2 hv
    rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 h),
      inv_mul_cancel₀ h.ne']
  have hsc : ∀ (c : ℝ), 0 ≤ c → ∀ v : n → ℂ, formLen (Φ x) ((c : ℂ) • v) = c * formLen (Φ x) v := by
    intro c hc v
    have e : (star ((c : ℂ) • v) ⬝ᵥ (Φ x *ᵥ ((c : ℂ) • v))).re = c ^ 2 * (star v ⬝ᵥ (Φ x *ᵥ v)).re := by
      rw [star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul,
        Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.re_ofReal_mul, sq]
    unfold formLen
    rw [e, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
  have h := hx (((‖f‖⁻¹ : ℝ) : ℂ) • f, ((‖w‖⁻¹ : ℝ) : ℂ) • w) ⟨hunit f hf, hunit w hw⟩
  simp only at h
  rw [hsc _ (inv_nonneg.2 hf'.le), hsc _ (inv_nonneg.2 hw'.le), star_smul, Matrix.mulVec_smul, smul_dotProduct,
    dotProduct_smul, smul_smul, norm_smul, norm_mul, norm_star, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hf'), abs_of_pos (inv_pos.2 hw')] at h
  have h' : (‖f‖⁻¹ * ‖w‖⁻¹) * ‖star f ⬝ᵥ (Y x *ᵥ w)‖ <
      (‖f‖⁻¹ * ‖w‖⁻¹) * (r' * formLen (Φ x) f * formLen (Φ x) w) := by
    refine h.trans_eq ?_
    ring
  exact (lt_of_mul_lt_mul_left h' (mul_nonneg (inv_nonneg.2 hf'.le) (inv_nonneg.2 hw'.le))).le

/-- The distance from the walk is strictly below `μ` on an open set. -/
lemma isOpen_distFromWalk_lt {S : Matrix Λ Λ ℝ} {B : Matrix Λ Λ ℂ} (hSB : cplx S = (2⁻¹ : ℂ) • (1 + B)) (hB : ‖B‖ ≤ 1)
    (hL : (1 - cplx S).PosSemidef) (𝒬 : Matrix Λ Λ ℂ) (μ : ℝ) {z : ℂ} (hz : 0 < z.im) {t : P → ℝ} {g : P → Λ → ℂ}
    {G : P → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (ht : Continuous t) (ht1 : ∀ x, t x < 1) (hg : Continuous g)
    (hG : Continuous G) (hK : Continuous fun x => walkKernel S (t x) (scStieltjes z) (scStieltjes (conj z))) :
    IsOpen {x | distFromWalk S 𝒬 (t x) z (conj z) (scStieltjes z) (scStieltjes (conj z)) (g x)
      (fun a => conj (g x a)) (twoRes (G x) (G x)ᴴ) < ENNReal.ofReal μ} := by
  have hΔ : specGap z (conj z) = (z.im : ℂ) := QD.Lib.OrbSiteFacts.specGap_conj_self z
  have hvS : vStarPair (scStieltjes z) (scStieltjes (conj z)) = ((scStieltjes z).im : ℂ) := by
    rw [QD.Lib.Semicircle.scStieltjes_conj, vStarPair, Complex.sub_conj]
    push_cast
    field_simp
  have him := QD.Lib.PropagationShared.im_scStieltjes_pos' hz
  have hden : ∀ x, specGap z (conj z) + ((1 - t x : ℝ) : ℂ) * vStarPair (scStieltjes z) (scStieltjes (conj z)) ≠ 0 := by
    intro x
    rw [hΔ, hvS, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_ne_zero]
    exact (add_pos_of_pos_of_nonneg hz (mul_nonneg (by linarith [ht1 x]) him.le)).ne'
  have hnorm : ‖specGap z (conj z)‖ = z.im := by
    rw [hΔ, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz]
  have hτ : Continuous fun x => 1 - t x := continuous_const.sub ht
  have hX : Continuous fun x => twoRes (G x) (G x)ᴴ := continuous_twoRes_adj.comp hG
  have hv : Continuous fun x => traceGap (g x) (fun a => conj (g x a)) := by
    have : Continuous fun f : Λ → ℂ => traceGap f (fun a => conj (f a)) := by
      unfold traceGap
      fun_prop
    exact this.comp hg
  have hT : ∀ v : P → Λ → ℂ, Continuous v → Continuous fun x => transformT 𝒬 (1 - t x) (specGap z (conj z))
      (vStarPair (scStieltjes z) (scStieltjes (conj z))) (v x) := by
    intro v hvc
    refine continuous_iff_continuousAt.2 fun x => ?_
    exact tendsto_transformT 𝒬 (hτ.tendsto x) (hden x) (hvc.tendsto x)
  have hC : ∀ X T : P → Matrix Λ Λ ℂ, Continuous X → Continuous T →
      Continuous fun x => centredC S (1 - t x) (X x) (T x) := by
    intro X T hXc hTc
    exact continuous_iff_continuousAt.2 fun x => tendsto_centredC S (hτ.tendsto x) (hXc.tendsto x) (hTc.tendsto x)
  have hY := (hC _ _ hX (hT _ hv)).sub (hC _ _ hK (hT (fun _ _ => vStarPair (scStieltjes z) (scStieltjes (conj z)))
    continuous_const))
  have hΦ : Continuous fun x => energyForm S (1 - t x) ‖specGap z (conj z)‖ := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    refine tendsto_energyForm hSB hB (hτ.tendsto x) ?_
    rw [hnorm]
    linarith [ht1 x]
  have hpos : ∀ x, ∀ f : Λ → ℂ, f ≠ 0 →
      0 < (star f ⬝ᵥ (energyForm S (1 - t x) ‖specGap z (conj z)‖ *ᵥ f)).re := by
    intro x f hf
    rw [hnorm]
    have hτ0 : 0 ≤ 1 - t x := by linarith [ht1 x]
    refine lt_of_lt_of_le (mul_pos (div_pos hz (by linarith)) ?_) (QD.Lib.energyForm_lower hL hz hτ0 f)
    obtain ⟨a, ha⟩ := Function.ne_iff.1 hf
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨a, Finset.mem_univ _, pow_pos (norm_pos_iff.2 ha) 2⟩
  have hrel := upperSemicontinuous_relNorm hΦ hY hpos
  have hsum : UpperSemicontinuous fun x => distFromWalk S 𝒬 (t x) z (conj z) (scStieltjes z) (scStieltjes (conj z))
      (g x) (fun a => conj (g x a)) (twoRes (G x) (G x)ᴴ) := by
    unfold distFromWalk distOpp
    have h1 : Continuous fun x => matOpNorm (Matrix.diagonal (fun a => traceGap (g x) (fun b => conj (g x b)) a -
        vStarPair (scStieltjes z) (scStieltjes (conj z))) * 𝒬) :=
      continuous_matOpNorm.comp (Continuous.matrix_mul (hv.sub continuous_const).matrix_diagonal continuous_const)
    have h2 : Continuous fun x => (1 - t x + ‖specGap z (conj z)‖) *
        matOpNorm (twoRes (G x) (G x)ᴴ - walkKernel S (t x) (scStieltjes z) (scStieltjes (conj z))) :=
      (hτ.add continuous_const).mul (continuous_matOpNorm.comp (hX.sub hK))
    exact ((ENNReal.continuous_ofReal.comp h1).add (ENNReal.continuous_ofReal.comp h2)).upperSemicontinuous.add hrel
  exact hsum.isOpen_preimage _

/-- **The clauses of the stopping rule at one parameter hold on an open set** of continuous states. -/
lemma isOpen_body {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (𝒬 : Matrix Λ Λ ℂ)
    {ℓin : ℝ} (hL : 0 < ℓin) (μ : ℝ) (qpol qstar qmax : ℕ) {z : ℂ} (hz : 0 < z.im) {t : P → ℝ} {g g₀ : P → Λ → ℂ}
    {G G₀ : P → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (ht : Continuous t) (ht0 : ∀ x, 0 ≤ t x) (ht1 : ∀ x, t x < 1)
    (hg : Continuous g) (hG : Continuous G) (hG₀ : Continuous G₀) (hg₀ : Continuous g₀) :
    IsOpen {x | Body (walkMatrix c Λ) 𝒬 ℓin μ qpol qstar qmax z (t x) (g x) (G x) (G₀ x) (g₀ x)} := by
  obtain ⟨B, hSB, hB, -, -, hpsd, -⟩ := QD.Lib.Walk.walkMatrix_facts (Λ := Λ) hc hdeg
  have hm := scStieltjes_mem hz
  have hm' : scStieltjes (conj z) ≠ 0 ∧ ‖scStieltjes (conj z)‖ < 1 := by
    rw [QD.Lib.Semicircle.scStieltjes_conj, Complex.norm_conj]
    exact ⟨(map_ne_zero _).2 hm.1, hm.2⟩
  have hker : ∀ m₂ : ℂ, m₂ ≠ 0 → ‖m₂‖ < 1 →
      Continuous fun x => walkKernel (walkMatrix c Λ) (t x) (scStieltjes z) m₂ := by
    intro m₂ h0 h1
    refine continuous_iff_continuousAt.2 fun x => ?_
    have hu : IsUnit (walkLambda (scStieltjes z) m₂ • (1 : Matrix Λ Λ ℂ) - (t x : ℂ) • cplx (walkMatrix c Λ)) := by
      refine isUnit_lam_sub hSB hB (ht0 x) (ht1 x).le (half_lt_norm_inv_sub (mul_ne_zero hm.1 h0) ?_)
      rw [norm_mul]
      nlinarith [norm_nonneg (scStieltjes z), hm.2, norm_nonneg m₂]
    exact (continuousAt_walkKernel hu).comp (f := t) ht.continuousAt
  have hτ : Continuous fun x => 1 - t x := continuous_const.sub ht
  unfold Body
  refine IsOpen.and (isOpen_distFromWalk_lt hSB hB hpsd 𝒬 μ hz ht ht1 hg hG (hker _ hm'.1 hm'.2))
    (IsOpen.and ?_ (IsOpen.and ?_ (IsOpen.and ?_ (IsOpen.and
      (isOpen_jumpTestsStrict _ hL _ hz.le qpol qstar qmax ht ht1 hg₀ hG₀ hG)
      (IsOpen.and (isOpen_jumpWeightedStrict _ hL hz.le qstar ht ht1 hg₀ hG)
        (isOpen_jumpWeightedStrict _ hL hz.le qstar ht ht1 hg₀ hG.matrix_conjTranspose))))))
  · unfold distSame
    exact isOpen_lt ((hτ.add continuous_const).mul (continuous_matOpNorm.comp
      ((continuous_twoRes.comp hG).sub (hker _ hm.1 hm.2)))) continuous_const
  · simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b =>
      isOpen_lt (continuous_matOpNorm.comp ((continuous_block a b).comp (hG.sub hG₀))) continuous_const
  · have hh : ∀ η : ℝ, 0 ≤ η → Continuous fun x => heightLength (1 - t x) η := fun η hη =>
      continuous_iff_continuousAt.2 fun x =>
        (continuousAt_heightLength (by linarith [ht1 x])).comp (f := t) ht.continuousAt
    have himp : IsOpen ({x | heightLength (1 - t x) 0 ≤ 2 * heightLength (1 - t x) z.im}ᶜ ∪
        ⋂ i : Fin 3, {x | displacementError (1 - t x) z.im i (twoRes (G x) (G x)ᴴ)
          (walkKernel (walkMatrix c Λ) (t x) (scStieltjes z) (scStieltjes (conj z))) < 1}) := by
      refine IsOpen.union (isClosed_le (hh 0 le_rfl) (continuous_const.mul (hh _ hz.le))).isOpen_compl
        (isOpen_iInter_of_finite fun i => isOpen_lt ?_ continuous_const)
      have h0 : ∀ x, heightLength (1 - t x) z.im ≠ 0 := fun x =>
        (heightLength_pos (by linarith [ht1 x])).ne'
      have hXK : Continuous fun x => twoRes (G x) (G x)ᴴ -
          walkKernel (walkMatrix c Λ) (t x) (scStieltjes z) (scStieltjes (conj z)) :=
        (continuous_twoRes_adj.comp hG).sub (hker _ hm'.1 hm'.2)
      unfold displacementError
      refine ((hh _ hz.le).rpow_const fun x => Or.inl (h0 x)).mul
        (continuous_matOpNorm.comp (continuous_matrix fun a b => ?_))
      refine Continuous.mul (Continuous.pow ?_ _) (hXK.matrix_elem a b)
      exact continuous_const.div (Complex.continuous_ofReal.comp (hh _ hz.le)) fun x =>
        Complex.ofReal_ne_zero.2 (h0 x)
    have e : {x | heightLength (1 - t x) 0 ≤ 2 * heightLength (1 - t x) z.im →
          ∀ i : Fin 3, displacementError (1 - t x) z.im i (twoRes (G x) (G x)ᴴ)
            (walkKernel (walkMatrix c Λ) (t x) (scStieltjes z) (scStieltjes (conj z))) < 1} =
        {x | heightLength (1 - t x) 0 ≤ 2 * heightLength (1 - t x) z.im}ᶜ ∪
          ⋂ i : Fin 3, {x | displacementError (1 - t x) z.im i (twoRes (G x) (G x)ᴴ)
            (walkKernel (walkMatrix c Λ) (t x) (scStieltjes z) (scStieltjes (conj z))) < 1} := by
      ext x
      simp only [mem_union, mem_compl_iff, mem_iInter, mem_ofPred_eq]
      exact imp_iff_not_or
    exact e ▸ himp

end L2

end Open

section Measure

open scoped Matrix.Norms.L2Operator

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **Along continuous paths, "always in an open set" is measurable** on a compact set of times. -/
lemma measurableSet_forall_mem_isOpen {K D Ω : Type*} [TopologicalSpace K] [CompactSpace K]
    [SecondCountableTopology K] [PseudoMetricSpace D] [MeasurableSpace D] [OpensMeasurableSpace D]
    [MeasurableSpace Ω] (p : K → Ω → D) (hc : ∀ ω, Continuous fun u => p u ω) (hm : ∀ u, Measurable (p u))
    {U : Set D} (hU : IsOpen U) : MeasurableSet {ω | ∀ u, p u ω ∈ U} := by
  rcases Uᶜ.eq_empty_or_nonempty with h0 | hne
  · rw [compl_empty_iff] at h0
    simp [h0]
  obtain ⟨d, hd, hdense⟩ := TopologicalSpace.exists_countable_dense K
  have hf : ∀ ω, Continuous fun u => Metric.infDist (p u ω) Uᶜ := fun ω =>
    (Metric.continuous_infDist_pt _).comp (hc ω)
  have e : {ω | ∀ u, p u ω ∈ U} = ⋃ n : ℕ, ⋂ q ∈ d, {ω | 1 / ((n : ℝ) + 1) ≤ Metric.infDist (p q ω) Uᶜ} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter]
    constructor
    · intro h
      rcases isEmpty_or_nonempty K with hK | hK
      · exact ⟨0, fun q _ => (hK.false q).elim⟩
      obtain ⟨u₀, -, hu₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty (hf ω).continuousOn
      have hpos : 0 < Metric.infDist (p u₀ ω) Uᶜ :=
        (hU.isClosed_compl.notMem_iff_infDist_pos hne).1 (notMem_compl_iff.2 (h u₀))
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      exact ⟨n, fun q _ => hn.le.trans (isMinOn_iff.1 hu₀ q (mem_univ _))⟩
    · rintro ⟨n, hn⟩ u
      have hcl : IsClosed {u : K | 1 / ((n : ℝ) + 1) ≤ Metric.infDist (p u ω) Uᶜ} :=
        isClosed_le continuous_const (hf ω)
      have hu : u ∈ closure d := hdense u
      have h1 := closure_minimal (fun q hq => hn q hq) hcl hu
      have hpos : 0 < Metric.infDist (p u ω) Uᶜ := lt_of_lt_of_le (by positivity) h1
      exact notMem_compl_iff.1 ((hU.isClosed_compl.notMem_iff_infDist_pos hne).2 hpos)
  rw [e]
  refine MeasurableSet.iUnion fun n => MeasurableSet.biInter hd fun q _ => ?_
  exact measurableSet_le measurable_const (Metric.continuous_infDist_pt _ |>.measurable.comp (hm q))

/-- **The upper solution is continuous** in the Hermitian input and the time. -/
lemma exists_continuous_upper (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M) {z : ℂ}
    (hz : 0 < z.im) {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {H : X → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {u : X → ℝ} (hH : Continuous H) (hu : Continuous u)
    (hHerm : ∀ x, (H x).IsHermitian) (hu0 : ∀ x, 0 ≤ u x) (hu1 : ∀ x, u x ≤ 1) :
    ∃ g : X → Λ → ℂ, Continuous g ∧ (∀ x, IsUpperSolution (H x) (walkMatrix c Λ) (u x) z (g x)) ∧
      ∀ x g', IsUpperSolution (H x) (walkMatrix c Λ) (u x) z g' → g' = g x := by
  set S := walkMatrix c Λ with hS
  have hex : ∀ x, ∃! g, IsUpperSolution (H x) S (u x) z g := fun x =>
    (hstab cstar hc0 hc1 Λ hbox c hc hdeg M hM (H x) (hHerm x) (u x) (hu0 x) (hu1 x)).1 z hz
  choose g hg huniq using hex
  have hS0 : ∀ x y, 0 ≤ S x y := QD.Lib.Walk.walkMatrix_nonneg (fun x j => hc0.le.trans (hc x j)) hdeg
  have hw : ∀ (x : X) (f : Λ → ℂ), (∀ a, 0 ≤ (f a).im) → ∀ a,
      z.im ≤ z.im + (1 - u x) * (S *ᵥ fun y => (f y).im) a := by
    intro x f hf a
    refine le_add_of_nonneg_right (mul_nonneg (by linarith [hu1 x]) ?_)
    exact Finset.sum_nonneg fun y _ => mul_nonneg (hS0 a y) (hf y)
  have hb : ∀ x, g x ∈ Metric.closedBall (0 : Λ → ℂ) z.im⁻¹ := by
    intro x
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (inv_nonneg.2 hz.le)]
    intro a
    rw [(hg x).2.1.2 a]
    exact (QD.Lib.SiteBounds.norm_siteTrace_le _ a).trans
      (QD.Lib.BlockDecay.norm_shifted_le (hHerm x) S (u x) z (g x) (hg x).2.1.1 hz (hw x _ (hg x).2.2))
  refine ⟨g, ?_, hg, fun x g' h => huniq x g' h⟩
  have : CompactSpace (Metric.closedBall (0 : Λ → ℂ) z.im⁻¹) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  let g' : X → Metric.closedBall (0 : Λ → ℂ) z.im⁻¹ := fun x => ⟨g x, hb x⟩
  suffices h : Continuous g' from continuous_subtype_val.comp h
  refine continuous_of_isClosed_graph (IsSeqClosed.isClosed fun q p hq hqp => ?_)
  have h1 : Tendsto (fun k => (q k).1) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hqp
  have h2 : Tendsto (fun k => ((q k).2 : Λ → ℂ)) atTop (𝓝 p.2.1) :=
    ((continuous_subtype_val.comp continuous_snd).tendsto p).comp hqp
  have hsol : ∀ k, IsUpperSolution (H (q k).1) S (u (q k).1) z (q k).2.1 := by
    intro k
    have e : g' (q k).1 = (q k).2 := hq k
    rw [← e]
    exact hg _
  have him : ∀ a, 0 ≤ (p.2.1 a).im := fun a =>
    ge_of_tendsto' ((Complex.continuous_im.tendsto _).comp (((continuous_apply a).tendsto _).comp h2))
      fun k => (hsol k).2.2 a
  have hunit : IsUnit (shiftedArg (H p.1) S (u p.1) z p.2.1) :=
    QD.Lib.Resolvent.isUnit_arg (hHerm p.1) _ _ _ fun a => lt_of_lt_of_le hz (hw p.1 _ him a)
  have hlim := solvesShifted_of_tendsto (u := fun k => u (q k).1) ((hH.tendsto p.1).comp h1)
    ((hu.tendsto p.1).comp h1) h2 (fun k => (hsol k).2.1) hunit
  have : p.2.1 = g p.1 := huniq p.1 _ ⟨hz, hlim.1, him⟩
  exact (Subtype.ext this.symm : g' p.1 = p.2)

/-- **The clauses of the stopping rule at every time of a compact interval are an event of the paths.** -/
lemma measurableSet_forall_stopClauses (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar)
    (hc1 : cstar ≤ 1 / 12) (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    (hM : 0 < M) (𝒬 : Matrix Λ Λ ℂ) (E μ : ℝ) {ℓ ℓin : ℝ} (hℓ : 0 < ℓ) (hL : 0 < ℓin) (qpol qstar qmax : ℕ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b < 1) {Ω : Type*} [MeasurableSpace Ω]
    {H₀ : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₀ : Ω → ℕ → Λ → ℂ}
    {H : ℝ → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH₀m : Measurable H₀) (hg₀m : ∀ j, Measurable fun ω => g₀ ω j)
    (hHm : ∀ u ∈ Icc a b, Measurable (H u)) (hHc : ∀ ω, ContinuousOn (fun u => H u ω) (Icc a b))
    (hHH : ∀ u ω, (H u ω).IsHermitian) :
    MeasurableSet {ω | ∀ u ∈ Icc a b, M8.StopClausesAt (walkMatrix c Λ) 𝒬 E ℓ ℓin μ qpol qstar (H₀ ω) (g₀ ω) u
      (H u ω) qmax} := by
  set S := walkMatrix c Λ with hS
  have key : ∀ j : ℕ, MeasurableSet {ω | ∀ u ∈ Icc a b, ∃ g : Λ → ℂ,
      IsUpperSolution (H u ω) S u (M8.param E ℓ j) g ∧
        Body S 𝒬 ℓin μ qpol qstar qmax (M8.param E ℓ j) u g
          (shiftedResolvent (H u ω) S u (M8.param E ℓ j) g)
          (shiftedResolvent (H₀ ω) S (M8.startTime ℓin) (M8.param E ℓ j) (g₀ ω j)) (g₀ ω j)} := by
    intro j
    set z := M8.param E ℓ j with hzdef
    have hz : 0 < z.im := by
      have : z.im = M8.eta ℓ j := by simp [hzdef, M8.param]
      rw [this]
      exact mul_pos (pow_pos two_pos _) (Real.rpow_pos_of_pos hℓ _)
    let D : Set (ℝ × (Λ × Fin M → Λ × Fin M → ℂ) × (Λ × Fin M → Λ × Fin M → ℂ) × (Λ → ℂ)) :=
      {x | x.1 ∈ Icc a b ∧ (Matrix.of x.2.1).IsHermitian}
    have htc : Continuous fun x : D => x.1.1 := continuous_fst.comp continuous_subtype_val
    have hHcD : Continuous fun x : D => (Matrix.of x.1.2.1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :=
      continuous_fst.comp (continuous_snd.comp continuous_subtype_val)
    have hG₀c : Continuous fun x : D => (Matrix.of x.1.2.2.1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :=
      continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))
    have hg₀c : Continuous fun x : D => x.1.2.2.2 :=
      continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))
    have ht0 : ∀ x : D, 0 ≤ x.1.1 := fun x => ha.trans x.2.1.1
    have ht1 : ∀ x : D, x.1.1 < 1 := fun x => x.2.1.2.trans_lt hb
    obtain ⟨g, hgc, hg, huniq⟩ := exists_continuous_upper hstab hc0 hc1 hbox hc hdeg hM hz hHcD htc
      (fun x => x.2.2) ht0 (fun x => (ht1 x).le)
    have hGc : Continuous fun x : D => shiftedResolvent (Matrix.of x.1.2.1) S x.1.1 z (g x) := by
      refine continuous_iff_continuousAt.2 fun x => ?_
      have h := continuousAt_shiftedResolvent (S := S) (z := z) (q := (Matrix.of x.1.2.1, x.1.1, g x))
        (hg x).2.1.1
      exact h.comp (f := fun x : D => ((Matrix.of x.1.2.1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ), x.1.1, g x))
        (hHcD.prodMk (htc.prodMk hgc)).continuousAt
    set U : Set D := {x | Body S 𝒬 ℓin μ qpol qstar qmax z x.1.1 (g x)
      (shiftedResolvent (Matrix.of x.1.2.1) S x.1.1 z (g x)) (Matrix.of x.1.2.2.1) x.1.2.2.2} with hUdef
    have hU : IsOpen U := isOpen_body (fun x j => hc0.le.trans (hc x j)) hdeg 𝒬 hL μ qpol qstar qmax hz htc ht0
      ht1 hgc hGc hG₀c hg₀c
    have hG₀m : Measurable fun ω => shiftedResolvent (H₀ ω) S (M8.startTime ℓin) z (g₀ ω j) :=
      QD.Lib.BranchMeasurable.measurable_shiftedResolvent hH₀m (hg₀m j)
    let p : Icc a b → Ω → D := fun u ω => ⟨(u.1, Matrix.of.symm (H u.1 ω),
      Matrix.of.symm (shiftedResolvent (H₀ ω) S (M8.startTime ℓin) z (g₀ ω j)), g₀ ω j), u.2, hHH _ _⟩
    have hpc : ∀ ω, Continuous fun u => p u ω := by
      intro ω
      refine Continuous.subtype_mk (continuous_subtype_val.prodMk ?_) _
      exact Continuous.prodMk (continuousOn_iff_continuous_domRestrict.1 (hHc ω)) continuous_const
    have hpm : ∀ u, Measurable (p u) := by
      intro u
      refine Measurable.subtype_mk (measurable_const.prodMk (Measurable.prodMk ?_ (Measurable.prodMk ?_ (hg₀m j))))
      · exact hHm u.1 u.2
      · exact hG₀m
    have e : {ω | ∀ u ∈ Icc a b, ∃ g : Λ → ℂ, IsUpperSolution (H u ω) S u z g ∧
        Body S 𝒬 ℓin μ qpol qstar qmax z u g (shiftedResolvent (H u ω) S u z g)
          (shiftedResolvent (H₀ ω) S (M8.startTime ℓin) z (g₀ ω j)) (g₀ ω j)} = {ω | ∀ u, p u ω ∈ U} := by
      ext ω
      refine ⟨fun h u => ?_, fun h u hu => ?_⟩
      · obtain ⟨g', hg', hbody⟩ := h u.1 u.2
        have : g' = g (p u ω) := huniq (p u ω) g' hg'
        rw [this] at hbody
        exact hbody
      · exact ⟨g (p ⟨u, hu⟩ ω), hg (p ⟨u, hu⟩ ω), h ⟨u, hu⟩⟩
    rw [e]
    have h1 : BorelSpace (Λ → ℂ) := Pi.borelSpace
    have h2 : BorelSpace (Λ × Fin M → Λ × Fin M → ℂ) := Pi.borelSpace
    have h3 : BorelSpace ((Λ × Fin M → Λ × Fin M → ℂ) × (Λ → ℂ)) := Prod.borelSpace
    have h4 : BorelSpace ((Λ × Fin M → Λ × Fin M → ℂ) × (Λ × Fin M → Λ × Fin M → ℂ) × (Λ → ℂ)) := Prod.borelSpace
    have h5 : BorelSpace (ℝ × (Λ × Fin M → Λ × Fin M → ℂ) × (Λ × Fin M → Λ × Fin M → ℂ) × (Λ → ℂ)) :=
      Prod.borelSpace
    have h6 : OpensMeasurableSpace D := Subtype.opensMeasurableSpace D
    exact measurableSet_forall_mem_isOpen p hpc hpm hU
  have e : {ω | ∀ u ∈ Icc a b, M8.StopClausesAt S 𝒬 E ℓ ℓin μ qpol qstar (H₀ ω) (g₀ ω) u (H u ω) qmax} =
      ⋂ j ∈ Iic (M8.jFin ℓ ℓin), {ω | ∀ u ∈ Icc a b, ∃ g : Λ → ℂ,
        IsUpperSolution (H u ω) S u (M8.param E ℓ j) g ∧
          Body S 𝒬 ℓin μ qpol qstar qmax (M8.param E ℓ j) u g
            (shiftedResolvent (H u ω) S u (M8.param E ℓ j) g)
            (shiftedResolvent (H₀ ω) S (M8.startTime ℓin) (M8.param E ℓ j) (g₀ ω j)) (g₀ ω j)} := by
    ext ω
    simp only [mem_iInter, mem_Iic, mem_ofPred_eq]
    exact ⟨fun h j hj u hu => h u hu j hj, fun h u hu j hj => h j hj u hu⟩
  rw [e]
  exact MeasurableSet.biInter (to_countable _) fun j _ => key j

end Measure

end QD.Lib.ClauseSetOpen
