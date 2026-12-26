module

public import QD.Proofs.Initial.StrictGood
public import QD.Proofs.Initial.PoleLimit

/-!
# Proposition 10.3: the bounds of the first paragraph at a live time

At a live time (the stopping bounds hold up to `s`, at the working order `q_w`), with the conclusions of `M6TraceClaim`,
Lemma 10.6 and the second part of `M6DistanceClaim` at `s`: the bounds of the first paragraph at the prescribed order
`q ≤ q_w` ("Decreasing the working order to the prescribed order only increases the profiles" ).
-/

@[expose] public section

namespace QD.Initial

open QD.Lib.BlockRun MeasureTheory Set
open scoped Matrix ComplexConjugate NNReal

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The bounds of the first paragraph at a live time.** -/
theorem bounds_of_live (hMono : QD.M6MonotoneClaim.Stmt) (hPL : QD.M6PoleLevelClaim.Stmt) (S : Matrix Λ Λ ℝ)
    {Cpr qp qw CH Cpos Cmom Cop b A Cq C₂ CqT CqR : ℝ} {n : ℕ} {E η : ℝ} (hM : 1 ≤ M)
    (hCpr : 1 ≤ Cpr) (hqp : 1 ≤ qp) (hqpw : qp ≤ qw) (hη : 0 ≤ η) (hCop : 16 < Cop) (hCopq : Cop ≤ Cq) (hCq : 0 ≤ Cq)
    (hCH : CH ≤ C₂) (hCpos : 0 ≤ Cpos) (hCposC : Cpos ≤ C₂) (hCqTq : CqT ≤ Cq)
    (hnR : CqR * (M : ℝ) ^ (-0.52 : ℝ) * (1 + Real.log M) ≤ Cq * (M : ℝ) ^ (-0.5 : ℝ))
    (Hp : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (gp : ℝ≥0 → Λ → ℂ) (s : ℝ≥0)
    (hL : PathLive S Cpr qw CH Cpos Cmom Cop b A n E η ⟨E, η⟩
        (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E) Hp gp s)
    (hT : ∀ x, ‖gp s x - (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E)‖ ≤ CqT * (M : ℝ) ^ (-0.52 : ℝ))
    (hR : ∀ x y, ‖(twoRes (shiftedResolvent (Hp s) S s ⟨E, η⟩ (gp s)) (shiftedResolvent (Hp s) S s ⟨E, η⟩ (gp s)) -
          walkKernel S s (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E)
            (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E)) x y‖ ≤
        CqR * (M : ℝ) ^ (-0.52 : ℝ) * (1 + Real.log M) * M6.sqProfile Cpr qw (heightLength (1 - s) η) x.1 y.1)
    (hD2 : ∀ i : Fin 3, displacementError (1 - s) η i
        (twoRes (shiftedResolvent (Hp s) S s ⟨E, η⟩ (gp s)) (shiftedResolvent (Hp s) S s ⟨E, η⟩ (gp s))ᴴ)
        (walkKernel S s (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E)
          (conj (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E))) ≤ (M : ℝ) ^ (-0.47 : ℝ)) :
    let m : ℂ := if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E
    let G := shiftedResolvent (Hp s) S s ⟨E, η⟩ (gp s)
    let h := heightLength (1 - s) η
    (∀ x y, matOpNorm (block G x y) ≤ Cq * profile Cpr qp h x.1 y.1) ∧
    (∀ x, ‖gp s x - m‖ ≤ Cq * (M : ℝ) ^ (-0.5 : ℝ)) ∧
    distFromWalk S (cellAverage (M6.singletonGrid Λ)) s ⟨E, η⟩ (conj ⟨E, η⟩) m (conj m) (gp s) (fun x => conj (gp s x))
        (twoRes G Gᴴ) ≤ ENNReal.ofReal ((M : ℝ) ^ (-0.49 : ℝ)) ∧
    matOpNorm (Hp s) ≤ C₂ ∧
    (∀ x y, (twoRes G Gᴴ x y).re ≤ C₂ * M6.sqProfile Cpr qp h x.1 y.1) ∧
    (∀ x y, ‖(twoRes G G - walkKernel S s m m) x y‖ ≤ Cq * (M : ℝ) ^ (-0.5 : ℝ) * M6.sqProfile Cpr qp h x.1 y.1) ∧
    (∀ i : Fin 3, displacementError (1 - s) η i (twoRes G Gᴴ) (walkKernel S s m (conj m)) ≤ (M : ℝ) ^ (-0.47 : ℝ)) ∧
    (η = 0 → IsUnit (1 + ((1 - s : ℝ) : ℂ) • (twoRes G Gᴴ * (1 - cplx S))) ∧
      relError S (1 - s) (realT (cellAverage (M6.singletonGrid Λ)) s E (gp s)) (twoRes G Gᴴ) ≤
        ENNReal.ofReal ((M : ℝ) ^ (-0.49 : ℝ))) := by
  intro m G h
  have hs := hL.base_pos hη
  have hh : 0 < h := heightLength_pos' hs
  obtain ⟨-, -, -, -, hH, hdist, hη0, -, -, hpos, -, hpole⟩ := hL s le_rfl
  have hqw : 1 ≤ qw := hqp.trans hqpw
  have hMo := (hMono Cpr hCpr).1 qp qw h hqp hqpw hh
  have hM1 : (1 : ℝ) ≤ M := Nat.one_le_cast.2 hM
  have hM0 : (0 : ℝ) < M := one_pos.trans_le hM1
  refine ⟨fun x y => ?_, fun x => ?_, hdist, hH.trans hCH, fun x y => ?_, fun x y => ?_, hD2, fun hη' => ?_⟩
  · have h1 := block_le_of_poleLevel hPL hM hCop (by linarith) (by linarith) hh G x y (hpole x y)
    have h2 := (hMo x.1 y.1).2
    have hp0 : 0 ≤ profile Cpr qw h x.1 y.1 := le_of_lt (profile_pos' (by linarith) (by linarith) hh x.1 y.1)
    calc matOpNorm (block G x y) ≤ Cop * profile Cpr qw h x.1 y.1 := h1
      _ ≤ Cq * profile Cpr qp h x.1 y.1 := mul_le_mul hCopq h2 hp0 (by linarith)
  · have h1 : (M : ℝ) ^ (-0.52 : ℝ) ≤ (M : ℝ) ^ (-0.5 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
    calc ‖gp s x - m‖ ≤ CqT * (M : ℝ) ^ (-0.52 : ℝ) := hT x
      _ ≤ Cq * (M : ℝ) ^ (-0.5 : ℝ) := mul_le_mul hCqTq h1 (by positivity) (by linarith)
  · have h2 := (hMo x.1 y.1).1
    have hf0 : 0 ≤ M6.sqProfile Cpr qw h x.1 y.1 := le_of_lt (sqProfile_pos (by linarith) (by linarith) hh x.1 y.1)
    calc (twoRes G Gᴴ x y).re ≤ Cpos * M6.sqProfile Cpr qw h x.1 y.1 := hpos x y
      _ ≤ C₂ * M6.sqProfile Cpr qp h x.1 y.1 := mul_le_mul hCposC h2 hf0 (by linarith)
  · have h2 := (hMo x.1 y.1).1
    have hf0 : 0 ≤ M6.sqProfile Cpr qw h x.1 y.1 := le_of_lt (sqProfile_pos (by linarith) (by linarith) hh x.1 y.1)
    have hC0 : 0 ≤ Cq * (M : ℝ) ^ (-0.5 : ℝ) := by positivity
    calc ‖(twoRes G G - walkKernel S s m m) x y‖
        ≤ CqR * (M : ℝ) ^ (-0.52 : ℝ) * (1 + Real.log M) * M6.sqProfile Cpr qw h x.1 y.1 := hR x y
      _ ≤ Cq * (M : ℝ) ^ (-0.5 : ℝ) * M6.sqProfile Cpr qw h x.1 y.1 := mul_le_mul_of_nonneg_right hnR hf0
      _ ≤ Cq * (M : ℝ) ^ (-0.5 : ℝ) * M6.sqProfile Cpr qp h x.1 y.1 := mul_le_mul_of_nonneg_left h2 hC0
  · obtain ⟨hU, hrel⟩ := hη0 hη'
    refine ⟨hU, ?_⟩
    rw [← pairT_eq_realT hη']
    exact hrel

end QD.Initial
