module

public import QD.Statements.M6.Initial
public import QD.Statements.M5.M5Directions
public import QD.Lib.DiagonalEvent
public import QD.Lib.RangeOne
public import QD.Lib.Semicircle
public import QD.Proofs.Initial.SecondDet

/-!
# Proposition 10.3: the second conjunct, given the first (§10

It uses
the Lib modules QD.Lib.DiagonalForms/DiagonalCount/DiagonalBound/DiagonalEvent . Helper file: `QD.Proofs.Initial.SecondDet` (deterministic steps, arithmetic).

`QD.Initial.First` is the first conjunct of `QD.Initial.Stmt`, word for word (`first_of_stmt` checks this: it is `And.left`).
`QD.Initial.stmt_of_first` proves the whole statement from it and Proposition 9.2.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexConjugate NNReal ENNReal

namespace QD.Initial

/-- The first conjunct of `QD.Initial.Stmt` (the first paragraph of Proposition 10.3 ), word for word. -/
def First : Prop :=
  ∀ a b' : ℝ, -2 < a → a ≤ b' → b' < 2 → ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 → ∀ A : ℝ, 0 < A →
  ∃ Cpr₀ : ℝ, 1 ≤ Cpr₀ ∧ ∀ Cpr : ℝ, Cpr₀ ≤ Cpr →
  ∃ C₂ : ℝ, 0 < C₂ ∧
  ∀ b : ℝ, 0 < b → ∀ q : ℝ, 1 ≤ q → ∃ Cq : ℝ, 0 < Cq ∧ ∀ D : ℝ, 0 < D → ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
  ∀ n : ℕ, Real.log ((n : ℝ) + 1) ≤ (M : ℝ) ^ (0.95 : ℝ) →
  ∀ Λ : Finset (Fin 3 → ℤ), IsCubeOfSide Λ n →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ E : ℝ, a ≤ E → E ≤ b' → ∀ η : ℝ, (η = 0 ∨ ((n : ℝ) ^ (-2 : ℝ) ≤ η ∧ η ≤ 1)) →
  ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
    let S := walkMatrix c Λ
    let z : ℂ := ⟨E, η⟩
    let m : ℂ := if 0 < η then scStieltjes z else mscBoundary E
    let H : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun s ω => hermitianBM S W s ω
    let Branch : ℝ≥0 → Ω → (Λ → ℂ) → Prop := fun s ω g =>
      if 0 < η then IsUpperSolution (H s ω) S s z g else IsPositiveBranch (H s ω) S s E g
    let InRange : ℝ≥0 → Prop := fun s =>
      (s : ℝ) ≤ 1 ∧ (η = 0 → (s : ℝ) < 1) ∧ heightLength (1 - s) η ≤ min ((M : ℝ) ^ b) (A * n)
    let Bounds : ℝ≥0 → Ω → (Λ → ℂ) → Prop := fun s ω g =>
      let G := shiftedResolvent (H s ω) S s z g
      let h := heightLength (1 - s) η
      (∀ x y, matOpNorm (block G x y) ≤ Cq * profile Cpr q h x.1 y.1) ∧
      (∀ x, ‖g x - m‖ ≤ Cq * (M : ℝ) ^ (-0.5 : ℝ)) ∧
      distFromWalk S (cellAverage (M6.singletonGrid Λ)) s z (conj z) m (conj m) g (fun x => conj (g x)) (twoRes G Gᴴ) ≤
        ENNReal.ofReal ((M : ℝ) ^ (-0.49 : ℝ)) ∧
      matOpNorm (H s ω) ≤ C₂ ∧
      (∀ x y, (twoRes G Gᴴ x y).re ≤ C₂ * M6.sqProfile Cpr q h x.1 y.1) ∧
      (∀ x y, ‖(twoRes G G - walkKernel S s m m) x y‖ ≤ Cq * (M : ℝ) ^ (-0.5 : ℝ) * M6.sqProfile Cpr q h x.1 y.1) ∧
      (∀ i : Fin 3, displacementError (1 - s) η i (twoRes G Gᴴ) (walkKernel S s m (conj m)) ≤ (M : ℝ) ^ (-0.47 : ℝ)) ∧
      (η = 0 → IsUnit (1 + ((1 - s : ℝ) : ℂ) • (twoRes G Gᴴ * (1 - cplx S))) ∧
        relError S (1 - s) (realT (cellAverage (M6.singletonGrid Λ)) s E g) (twoRes G Gᴴ) ≤
          ENNReal.ofReal ((M : ℝ) ^ (-0.49 : ℝ)))
    P {ω | ¬ ∀ s : ℝ≥0, InRange s → (∃ g, Branch s ω g) ∧ ∀ g, Branch s ω g → Bounds s ω g} ≤
      ENNReal.ofReal (((n : ℝ) + M) ^ (-D))

/-- **Proposition 10.3, second paragraph**: the whole statement from its first conjunct and Proposition 9.2
(the diagonal argument, proof of Lemma 10.11, at `s_J`). -/
theorem stmt_of_first (h5 : QD.M5Directions.Stmt) (h1 : First) : QD.Initial.Stmt := by
  refine ⟨h1, ?_⟩
  intro a b' ha hab hb cstar hcs hcs'
  obtain ⟨Cpr₀, hCpr₀, hF⟩ := h1 a b' ha hab hb cstar hcs hcs' 1 one_pos
  refine ⟨Cpr₀, hCpr₀, fun Cpr hCpr => ?_⟩
  obtain ⟨C₂, hC₂, hF2⟩ := hF Cpr hCpr
  obtain ⟨c₁, C₁, ε₀, hc₁, hC₁, hε₀, l, Md, hDg⟩ :=
    QD.Lib.DiagonalEvent.diagonal_event h5 ha hab hb hcs hcs' hC₂.le
  intro ν₀ hν₀ hν₀' b hbν
  refine ⟨max C₁ c₁⁻¹, fun Cemp hCemp q₀ hq₀ => ?_⟩
  have hb0 : 0 < b := lt_trans (by positivity) hbν
  obtain ⟨Cq, hCq, hF3⟩ := hF2 b hb0 q₀ (by linarith)
  clear hF2 hF h1
  set X : ℝ := max (max C₂ c₁⁻¹) (max C₁ Cq) with hXdef
  set Cerr : ℝ := 54 * (Cpr * q₀) ^ 2 * Cq + Cq + 1 with hCerr
  have hX0 : 0 < X := lt_of_lt_of_le hC₂ ((le_max_left _ _).trans (le_max_left _ _))
  have hCpr1 : 1 ≤ Cpr := hCpr₀.trans hCpr
  have hC0 : 0 ≤ 54 * (Cpr * q₀) ^ 2 * Cq := by positivity
  have hCerr1 : 1 ≤ Cerr := by rw [hCerr]; linarith
  refine ⟨Cerr, X, by linarith, hX0, fun D hD => ?_⟩
  obtain ⟨M₁, hM₁⟩ := hF3 (D + 1) (by linarith)
  clear hF3
  set δ : ℝ := ε₀ / (1 + Cq) ^ 2 with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨M₂, hM₂⟩ := Filter.eventually_atTop.1 (SecondDet.eventually_large (max (max X (l : ℝ)) 2) δ D hδ0)
  refine ⟨max (max M₁ M₂) Md, fun M hM n hn hlog Λ hΛ c hc hdeg Ω mΩ P ℱ W hW sJ hsJ => ?_⟩
  dsimp only
  obtain ⟨hXM, hM05, hM047, hM005⟩ := hM₂ M ((le_max_right _ _).trans ((le_max_left _ _).trans hM))
  have hM1 : M₁ ≤ M := (le_max_left _ _).trans ((le_max_left _ _).trans hM)
  have hMd : Md ≤ M := (le_max_right _ _).trans hM
  have hMr2 : (2 : ℝ) ≤ M := (le_max_right _ _).trans hXM
  have hMr1 : (1 : ℝ) ≤ M := by linarith
  have hMr0 : (0 : ℝ) < M := by linarith
  have hM0 : 0 < M := by exact_mod_cast hMr0
  have hXle : X ≤ M := ((le_max_left _ _).trans (le_max_left _ _)).trans hXM
  have hlM : (l : ℝ) ≤ M := ((le_max_right _ _).trans (le_max_left _ _)).trans hXM
  -- the length `L₀ = M^b` and the setup
  obtain ⟨hsetup, hMR, hL₀M, hnL⟩ := SecondDet.setup_of hMr2 hν₀ hν₀' hbν hn hlog
  have hL₀2 : (2 : ℝ) ≤ (M : ℝ) ^ b := hMr2.trans hL₀M
  have hL₀0 : 0 < (M : ℝ) ^ b := by linarith
  have hXR : X ≤ ((M : ℝ) ^ b) ^ ν₀ := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hln : l ≤ n := by exact_mod_cast hlM.trans (hL₀M.trans hnL)
  -- the time `s_J`
  have hτ : tauOf ((M : ℝ) ^ b) ≤ 1 / 2 := by
    unfold tauOf
    exact SecondDet.rpow_neg_le_half hL₀2 (by norm_num)
  have hτ0 : 0 < tauOf ((M : ℝ) ^ b) := Real.rpow_pos_of_pos hL₀0 _
  have e1 : (1 : ℝ) - sJ = tauOf ((M : ℝ) ^ b) := by rw [hsJ, SecondDet.one_sub_timeOf]
  have hs1 : (sJ : ℝ) < 1 := by linarith
  have hs12 : 1 / 2 ≤ (sJ : ℝ) := by linarith
  have hIR : ∀ η : ℝ, 0 ≤ η → heightLength (1 - (sJ : ℝ)) η ≤ min ((M : ℝ) ^ b) (1 * n) := fun η hη => by
    have h := QD.Lib.heightLength_start_le hL₀0 hη
    rw [← hsJ] at h
    exact le_min h (h.trans (by linarith))
  have hh0 : ∀ η : ℝ, 0 ≤ η → 0 ≤ Cpr * q₀ * heightLength (1 - (sJ : ℝ)) η := fun η hη =>
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (Real.rpow_nonneg (by rw [e1]; linarith) _)
  -- the errors
  have hMp : (M : ℝ) ^ (-0.5 : ℝ) ≤ (M : ℝ) ^ (-0.49 : ℝ) := Real.rpow_le_rpow_of_exponent_le hMr1 (by norm_num)
  have hMp0 : 0 ≤ (M : ℝ) ^ (-0.5 : ℝ) := Real.rpow_nonneg hMr0.le _
  have hP49 : 0 ≤ (M : ℝ) ^ (-0.49 : ℝ) := Real.rpow_nonneg hMr0.le _
  have herr : 54 * (Cpr * q₀) ^ 2 * (Cq * (M : ℝ) ^ (-0.5 : ℝ)) ≤ Cerr * (M : ℝ) ^ (-0.49 : ℝ) := by
    calc 54 * (Cpr * q₀) ^ 2 * (Cq * (M : ℝ) ^ (-0.5 : ℝ)) = (54 * (Cpr * q₀) ^ 2 * Cq) * (M : ℝ) ^ (-0.5 : ℝ) := by
          ring
      _ ≤ (54 * (Cpr * q₀) ^ 2 * Cq) * (M : ℝ) ^ (-0.49 : ℝ) := mul_le_mul_of_nonneg_left hMp hC0
      _ ≤ Cerr * (M : ℝ) ^ (-0.49 : ℝ) := mul_le_mul_of_nonneg_right (by rw [hCerr]; linarith) hP49
  have h49 : (M : ℝ) ^ (-0.49 : ℝ) ≤ Cerr * (M : ℝ) ^ (-0.49 : ℝ) := le_mul_of_one_le_left hP49 hCerr1
  have hrms : Cq * (M : ℝ) ^ (-0.5 : ℝ) ≤ Cerr * (M : ℝ) ^ (-0.49 : ℝ) :=
    (mul_le_mul_of_nonneg_left hMp hCq.le).trans (mul_le_mul_of_nonneg_right (by rw [hCerr]; linarith) hP49)
  have herr0 : 0 ≤ Cerr * (M : ℝ) ^ (-0.49 : ℝ) := by positivity
  obtain ⟨hCqδ, hCq2δ⟩ := SecondDet.cq_delta hε₀ hCq
  have hε : Cq * (M : ℝ) ^ (-0.5 : ℝ) ≤ ε₀ := (mul_le_mul_of_nonneg_left hM05 hCq.le).trans hCqδ
  have hKε : Cq * (Cq * (M : ℝ) ^ (-0.5 : ℝ)) ≤ ε₀ :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM05 hCq.le) hCq.le).trans hCq2δ
  have hε0 : 0 ≤ Cq * (M : ℝ) ^ (-0.5 : ℝ) := mul_nonneg hCq.le hMp0
  have hprob := SecondDet.prob_arith hD.le hMr2 hM005 hlog
  have hherm : ∀ ω, (hermitianBM (walkMatrix c Λ) W sJ ω).IsHermitian := fun ω =>
    QD.Lib.M6Path.isHermitian_input _ _
  have hrange : ∀ ω, IsRangeOne (hermitianBM (walkMatrix c Λ) W sJ ω) := fun ω =>
    QD.Lib.RangeOne.isRangeOne_sum_direction _ _
  constructor
  · -- an upper parameter
    rintro ⟨E, η⟩ ⟨-, η', hη1, hη2, hzη, -⟩ ⟨hE1, hE2⟩
    have hηη : η = η' := hzη _ (List.mem_singleton_self _)
    subst hηη
    have hη0 : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hn0 _) hη1
    have hηL : η ≤ 1 / 2 := hη2.trans (SecondDet.rpow_neg_le_half hL₀2 (by norm_num))
    have hB := hM₁ M hM1 n hlog Λ hΛ c hc hdeg E hE1 hE2 η (Or.inr ⟨hη1, by linarith⟩) Ω mΩ P ℱ W hW
    dsimp only at hB
    obtain ⟨A₁, hA₁, hg₁⟩ := SecondDet.exists_good hB
    have hDD := hDg M hMd n hln Λ hΛ c hc hdeg E hE1 hE2 η hη0.le (by linarith) sJ hs12 hs1
      (Cq * (M : ℝ) ^ (-0.5 : ℝ)) Cq hε0 hε hKε Ω mΩ P ℱ W hW
    dsimp only at hDD
    obtain ⟨A₂, hA₂, hg₂⟩ := SecondDet.exists_good' hDD
    refine (measure_mono (show _ ⊆ A₁ ∪ A₂ from fun ω hω => ?_)).trans
      ((measure_union_le _ _).trans ((add_le_add hA₁ hA₂).trans hprob))
    by_contra hω'
    rw [Set.mem_union, not_or] at hω'
    rw [Set.mem_ofPred_eq] at hω
    obtain ⟨hex, hall⟩ := hg₁ ω hω'.1 sJ ⟨hs1.le, fun h => absurd h hη0.ne', hIR η hη0.le⟩
    have hdg := hg₂ ω hω'.2
    beta_reduce at hdg
    have per : ∀ g, (if 0 < η then IsUpperSolution (hermitianBM (walkMatrix c Λ) W sJ ω) (walkMatrix c Λ) sJ ⟨E, η⟩ g
        else IsPositiveBranch (hermitianBM (walkMatrix c Λ) W sJ ω) (walkMatrix c Λ) sJ E g) →
        CrudeBoundsCore Cpr q₀ ((M : ℝ) ^ b) (((M : ℝ) ^ b) ^ ν₀) (hermitianBM (walkMatrix c Λ) W sJ ω)
          (shiftedResolvent (hermitianBM (walkMatrix c Λ) W sJ ω) (walkMatrix c Λ) sJ ⟨E, η⟩ g) ∧
        CrudeBoundsCore Cpr q₀ ((M : ℝ) ^ b) X (hermitianBM (walkMatrix c Λ) W sJ ω)
          (shiftedResolvent (hermitianBM (walkMatrix c Λ) W sJ ω) (walkMatrix c Λ) sJ ⟨E, η⟩ g) ∧
        (∀ Q, ExcessesAtMost Cemp 0 Q
          (shiftedResolvent (hermitianBM (walkMatrix c Λ) W sJ ω) (walkMatrix c Λ) sJ ⟨E, η⟩ g) g) ∧
        distSame (tauOf ((M : ℝ) ^ b)) η
          (twoRes (shiftedResolvent (hermitianBM (walkMatrix c Λ) W sJ ω) (walkMatrix c Λ) sJ ⟨E, η⟩ g)
            (shiftedResolvent (hermitianBM (walkMatrix c Λ) W sJ ω) (walkMatrix c Λ) sJ ⟨E, η⟩ g))
          (walkKernel (walkMatrix c Λ) sJ (scStieltjes ⟨E, η⟩) (scStieltjes ⟨E, η⟩)) ≤ Cerr * (M : ℝ) ^ (-0.49 : ℝ) ∧
        distFromWalk (walkMatrix c Λ) (cellAverage (M6.singletonGrid Λ)) sJ ⟨E, η⟩ (conj ⟨E, η⟩)
            (scStieltjes ⟨E, η⟩) (conj (scStieltjes ⟨E, η⟩)) g (fun x => conj (g x))
            (twoRes (shiftedResolvent (hermitianBM (walkMatrix c Λ) W sJ ω) (walkMatrix c Λ) sJ ⟨E, η⟩ g)
              (shiftedResolvent (hermitianBM (walkMatrix c Λ) W sJ ω) (walkMatrix c Λ) sJ ⟨E, η⟩ g)ᴴ) ≤
          ENNReal.ofReal (Cerr * (M : ℝ) ^ (-0.49 : ℝ)) ∧
        ∀ i : Fin 3, displacementError (tauOf ((M : ℝ) ^ b)) η i
            (twoRes (shiftedResolvent (hermitianBM (walkMatrix c Λ) W sJ ω) (walkMatrix c Λ) sJ ⟨E, η⟩ g)
              (shiftedResolvent (hermitianBM (walkMatrix c Λ) W sJ ω) (walkMatrix c Λ) sJ ⟨E, η⟩ g)ᴴ)
            (walkKernel (walkMatrix c Λ) sJ (scStieltjes ⟨E, η⟩) (conj (scStieltjes ⟨E, η⟩))) ≤
          (M : ℝ) ^ (-0.47 : ℝ) := by
      intro g hg
      obtain ⟨hG, hgm, hdist, hHn, hX2, hXX, hdisp, -⟩ := hall g hg
      rw [ite_eq_left hη0] at hg hgm hdist hXX hdisp
      have hdiag := SecondDet.of_not_exists hdg hg.2.1
        (fun x => by rw [QD.Lib.Moment.mval_eq, ite_eq_left hη0]; exact hgm x)
        (fun x => by simpa only [QD.Lib.M9RemovalProfile.profile_self, mul_one] using hG x x)
        (fun x y => (hX2 x y).trans (mul_le_mul_of_nonneg_left
          (QD.Lib.DiagonalTail.sqProfile_le_inv (by linarith) (hh0 η hη0.le) _ _) hC₂.le))
      have hPG := SecondDet.per_g (z := ⟨E, η⟩) (Cfix := X) hM0 hCpr1 hq₀ hL₀2 hsJ hη0.le (by change _ + η ≤ 1; linarith)
        hc₁ hg.2.1.2 hG hHn hXX hdiag hXR le_rfl hCemp herr hCq.le
      refine ⟨hPG.1, hPG.2.1, hPG.2.2.1, hPG.2.2.2, hdist.trans (ENNReal.ofReal_le_ofReal h49), fun i => ?_⟩
      have h := hdisp i
      rwa [e1] at h
    obtain ⟨g, hg⟩ := hex
    have hgU := hg
    rw [ite_eq_left hη0] at hgU
    obtain ⟨hP1, -, hP3, hP4, hP5, hP6⟩ := per g hg
    refine hω ⟨hsetup, ⟨hherm ω, hrange ω, fun _ => g, ?_, ?_, ?_, ?_, ?_⟩, fun g' hg' => ?_⟩
    · simp only [List.mem_singleton, forall_eq]
      rw [← hsJ]
      exact hgU
    · simp only [List.mem_singleton, forall_eq]
      rw [← hsJ]
      exact hP1
    · simp only [List.mem_singleton, forall_eq]
      rw [← hsJ]
      exact fun Q _ _ => ⟨(hP3 Q).1.trans herr0, (hP3 Q).2.trans herr0⟩
    · simp only [List.mem_singleton, forall_eq]
      rw [← hsJ, QD.Lib.Semicircle.scStieltjes_conj]
      exact ⟨hP5, hP4⟩
    · simp only [List.mem_singleton, forall_eq]
      rw [← hsJ, QD.Lib.Semicircle.scStieltjes_conj]
      exact fun i => (hP6 i).trans hM047
    · obtain ⟨-, hQ2, hQ3, -, -, hQ6⟩ := per g' (by rw [ite_eq_left hη0]; exact hg')
      exact ⟨hQ2, fun Q _ _ => hQ3 Q, hQ6⟩
  · -- a real energy
    rintro E ⟨hE1, hE2⟩
    have h00 : ¬ (0 : ℝ) < 0 := lt_irrefl 0
    have hB := hM₁ M hM1 n hlog Λ hΛ c hc hdeg E hE1 hE2 0 (Or.inl rfl) Ω mΩ P ℱ W hW
    dsimp only at hB
    obtain ⟨A₁, hA₁, hg₁⟩ := SecondDet.exists_good hB
    have hDD := hDg M hMd n hln Λ hΛ c hc hdeg E hE1 hE2 0 le_rfl zero_le_one sJ hs12 hs1
      (Cq * (M : ℝ) ^ (-0.5 : ℝ)) Cq hε0 hε hKε Ω mΩ P ℱ W hW
    dsimp only at hDD
    obtain ⟨A₂, hA₂, hg₂⟩ := SecondDet.exists_good' hDD
    refine (measure_mono (show _ ⊆ A₁ ∪ A₂ from fun ω hω => ?_)).trans
      ((measure_union_le _ _).trans ((add_le_add hA₁ hA₂).trans hprob))
    by_contra hω'
    rw [Set.mem_union, not_or] at hω'
    rw [Set.mem_ofPred_eq] at hω
    obtain ⟨hex, hall⟩ := hg₁ ω hω'.1 sJ ⟨hs1.le, fun _ => hs1, hIR 0 le_rfl⟩
    have hdg := hg₂ ω hω'.2
    beta_reduce at hdg
    have per : ∀ g, (if (0 : ℝ) < 0 then
          IsUpperSolution (hermitianBM (walkMatrix c Λ) W sJ ω) (walkMatrix c Λ) sJ ⟨E, 0⟩ g
        else IsPositiveBranch (hermitianBM (walkMatrix c Λ) W sJ ω) (walkMatrix c Λ) sJ E g) →
        CrudeBoundsCore Cpr q₀ ((M : ℝ) ^ b) (((M : ℝ) ^ b) ^ ν₀) (hermitianBM (walkMatrix c Λ) W sJ ω)
          (shiftedResolvent (hermitianBM (walkMatrix c Λ) W sJ ω) (walkMatrix c Λ) sJ E g) ∧
        CrudeBoundsCore Cpr q₀ ((M : ℝ) ^ b) X (hermitianBM (walkMatrix c Λ) W sJ ω)
          (shiftedResolvent (hermitianBM (walkMatrix c Λ) W sJ ω) (walkMatrix c Λ) sJ E g) ∧
        (∀ Q, ExcessesAtMost Cemp 0 Q (shiftedResolvent (hermitianBM (walkMatrix c Λ) W sJ ω) (walkMatrix c Λ) sJ E g) g) ∧
        distSame (tauOf ((M : ℝ) ^ b)) 0
          (twoRes (shiftedResolvent (hermitianBM (walkMatrix c Λ) W sJ ω) (walkMatrix c Λ) sJ E g)
            (shiftedResolvent (hermitianBM (walkMatrix c Λ) W sJ ω) (walkMatrix c Λ) sJ E g))
          (walkKernel (walkMatrix c Λ) sJ (mscBoundary E) (mscBoundary E)) ≤ Cerr * (M : ℝ) ^ (-0.49 : ℝ) ∧
        IsUnit (1 + ((tauOf ((M : ℝ) ^ b) : ℝ) : ℂ) •
          (twoRes (shiftedResolvent (hermitianBM (walkMatrix c Λ) W sJ ω) (walkMatrix c Λ) sJ E g)
            (shiftedResolvent (hermitianBM (walkMatrix c Λ) W sJ ω) (walkMatrix c Λ) sJ E g)ᴴ * (1 - cplx (walkMatrix c Λ)))) ∧
        relError (walkMatrix c Λ) (tauOf ((M : ℝ) ^ b)) (realT (cellAverage (M6.singletonGrid Λ)) sJ E g)
            (twoRes (shiftedResolvent (hermitianBM (walkMatrix c Λ) W sJ ω) (walkMatrix c Λ) sJ E g)
              (shiftedResolvent (hermitianBM (walkMatrix c Λ) W sJ ω) (walkMatrix c Λ) sJ E g)ᴴ) ≤
          ENNReal.ofReal (Cerr * (M : ℝ) ^ (-0.49 : ℝ)) ∧
        (∀ Q : Finset (Fin 3 → ℤ), rmsDeviation Q g (mscBoundary E) ≤ Cerr * (M : ℝ) ^ (-0.49 : ℝ)) ∧
        ∀ i : Fin 3, displacementError (tauOf ((M : ℝ) ^ b)) 0 i
            (twoRes (shiftedResolvent (hermitianBM (walkMatrix c Λ) W sJ ω) (walkMatrix c Λ) sJ E g)
              (shiftedResolvent (hermitianBM (walkMatrix c Λ) W sJ ω) (walkMatrix c Λ) sJ E g)ᴴ)
            (walkKernel (walkMatrix c Λ) sJ (mscBoundary E) (conj (mscBoundary E))) ≤ (M : ℝ) ^ (-0.47 : ℝ) := by
      intro g hg
      obtain ⟨hG, hgm, -, hHn, hX2, hXX, hdisp, hreal⟩ := hall g hg
      rw [ite_eq_right h00] at hg hgm hXX hdisp
      obtain ⟨hunit, hrel⟩ := hreal rfl
      have hdiag := SecondDet.of_not_exists hdg hg.2.1
        (fun x => by rw [QD.Lib.Moment.mval_eq, ite_eq_right h00]; exact hgm x)
        (fun x => by simpa only [QD.Lib.M9RemovalProfile.profile_self, mul_one] using hG x x)
        (fun x y => (hX2 x y).trans (mul_le_mul_of_nonneg_left
          (QD.Lib.DiagonalTail.sqProfile_le_inv (by linarith) (hh0 0 le_rfl) _ _) hC₂.le))
      have hPG := SecondDet.per_g (z := ⟨E, 0⟩) (Cfix := X) hM0 hCpr1 hq₀ hL₀2 hsJ le_rfl (by change _ + 0 ≤ 1; linarith)
        hc₁ hg.2.1.2 hG hHn hXX hdiag hXR le_rfl hCemp herr hCq.le
      rw [e1] at hunit hrel hdisp
      exact ⟨hPG.1, hPG.2.1, hPG.2.2.1, hPG.2.2.2, hunit, hrel.trans (ENNReal.ofReal_le_ofReal h49),
        fun Q => (QD.Lib.BoxBounds.rmsDeviation_le Q g _ hε0 hgm).trans hrms, hdisp⟩
    obtain ⟨g, hg⟩ := hex
    have hgP := hg
    rw [ite_eq_right h00] at hgP
    obtain ⟨hP1, -, hP3, hP4, hP5, hP6, hP7, hP8⟩ := per g hg
    refine hω ⟨hsetup, ⟨hherm ω, hrange ω, g, ?_, ?_, ?_, ?_, ?_, ?_, fun Q _ => hP7 Q, ?_⟩, fun g' hg' => ?_⟩
    · rw [← hsJ]
      exact hgP
    · rw [← hsJ]
      exact hP1
    · rw [← hsJ]
      exact fun Q _ _ => ⟨(hP3 Q).1.trans herr0, (hP3 Q).2.trans herr0⟩
    · rw [← hsJ]
      exact hP4
    · rw [← hsJ]
      exact hP5
    · rw [← hsJ]
      exact hP6
    · rw [← hsJ]
      exact fun i => (hP8 i).trans hM047
    · obtain ⟨-, hQ2, hQ3, -, -, -, -, hQ8⟩ := per g' (by rw [ite_eq_right h00]; exact hg')
      exact ⟨hQ2, fun Q _ _ => hQ3 Q, hQ8⟩

end QD.Initial
