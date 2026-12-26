module

public import QD.Proofs.Everylength.Core

/-!
# The events of Proposition 10.1 and Proposition 10.3, and the assertions of Proposition 12.4 from the
data at `s_J`

-/

public section

open MeasureTheory
open scoped Matrix ComplexConjugate NNReal ENNReal ComplexOrder

namespace QD.Everylength

variable {Λ : Finset (Fin 3 → ℤ)} {M n : ℕ} {S : Matrix Λ Λ ℝ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {H : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {ν₀ Cpr q Cq C₂ c₁ C₁ Cemp J E η x : ℝ}

/-- The bounds of Proposition 10.3 at all times with `h ≤ top` and (10.3) at `s_l` give `Raw` at `s_l`. -/
lemma short_event {l top : ℝ} {sl : ℝ≥0} (hη : 0 ≤ η) (hl : 2 ≤ l) (hηl : η ≤ l ^ (-10 : ℝ))
    (hsl : (sl : ℝ) = timeOf l) (htop : l ≤ top) (hln : l ≤ n)
    (h1 : P {ω | ¬ ∀ s : ℝ≥0,
        ((s : ℝ) ≤ 1 ∧ (η = 0 → (s : ℝ) < 1) ∧ heightLength (1 - s) η ≤ min top (1 * n)) →
        (∃ g, Br (H s ω) S s E η g) ∧ ∀ g, Br (H s ω) S s E η g →
          (let G := shiftedResolvent (H s ω) S s ⟨E, η⟩ g
           let h := heightLength (1 - s) η
           (∀ x y, matOpNorm (block G x y) ≤ Cq * profile Cpr q h x.1 y.1) ∧
           (∀ x, ‖g x - mc E η‖ ≤ Cq * (M : ℝ) ^ (-0.5 : ℝ)) ∧
           distFromWalk S (cellAverage (M6.singletonGrid Λ)) s ⟨E, η⟩ (conj (⟨E, η⟩ : ℂ)) (mc E η) (conj (mc E η)) g
              (fun x => conj (g x)) (twoRes G Gᴴ) ≤ ENNReal.ofReal ((M : ℝ) ^ (-0.49 : ℝ)) ∧
           matOpNorm (H s ω) ≤ C₂ ∧
           (∀ x y, (twoRes G Gᴴ x y).re ≤ C₂ * M6.sqProfile Cpr q h x.1 y.1) ∧
           (∀ x y, ‖(twoRes G G - walkKernel S s (mc E η) (mc E η)) x y‖ ≤
              Cq * (M : ℝ) ^ (-0.5 : ℝ) * M6.sqProfile Cpr q h x.1 y.1) ∧
           (∀ i : Fin 3, displacementError (1 - s) η i (twoRes G Gᴴ) (walkKernel S s (mc E η) (conj (mc E η))) ≤
              (M : ℝ) ^ (-0.47 : ℝ)) ∧
           (η = 0 → IsUnit (1 + ((1 - s : ℝ) : ℂ) • (twoRes G Gᴴ * (1 - cplx S))) ∧
              relError S (1 - s) (realT (cellAverage (M6.singletonGrid Λ)) s E g) (twoRes G Gᴴ) ≤
                ENNReal.ofReal ((M : ℝ) ^ (-0.49 : ℝ))))} ≤ ENNReal.ofReal x)
    (h2 : heightLength (1 - sl) η ≤ min top (1 * n) →
      P {ω | ¬ ∀ g, Br (H sl ω) S sl E η g → ∀ x,
        (matImPart (block (shiftedResolvent (H sl ω) S sl ⟨E, η⟩ g) x x) -
          ((c₁ : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosSemidef ∧
        (((C₁ : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) -
          matImPart (block (shiftedResolvent (H sl ω) S sl ⟨E, η⟩ g) x x)).PosSemidef ∧
        matOpNorm (block (shiftedResolvent (H sl ω) S sl ⟨E, η⟩ g) x x) ≤ C₁} ≤ ENNReal.ofReal x) :
    P {ω | ¬ ((∃ g, Br (H sl ω) S sl E η g) ∧
        ∀ g, Br (H sl ω) S sl E η g → Raw S Cpr q Cq C₂ c₁ C₁ sl E η (H sl ω) g)} ≤
      ENNReal.ofReal x + ENNReal.ofReal x := by
  have hl0 : 0 < l := by linarith
  obtain ⟨hpos, h1h, hhl, -⟩ := heights hl hη hηl
  rw [← hsl] at hpos h1h hhl
  have hrange : heightLength (1 - sl) η ≤ min top (1 * n) := by
    rw [one_mul]
    exact le_min (hhl.trans htop) (hhl.trans hln)
  have hτ : 0 < l ^ (-2 : ℝ) := Real.rpow_pos_of_pos hl0 _
  have hsl1 : (sl : ℝ) < 1 := by
    rw [hsl, timeOf]
    linarith
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans (add_le_add h1 (h2 hrange)))
  intro ω hω
  by_contra hnot
  simp only [Set.mem_union, not_or] at hnot
  obtain ⟨hb1, hb2⟩ := hnot
  obtain ⟨hex, hall⟩ := not_not.1 hb1 sl ⟨hsl1.le, fun _ => hsl1, hrange⟩
  have hdiag := not_not.1 hb2
  exact hω ⟨hex, fun g hg => raw_of_bounds (hall g hg) (hdiag g hg) (br_trace hη hg)⟩

/-- The conditions of Definition 10.2 on `J, ν₀, n, M` at the length `L₀ = M^b`. -/
lemma isInitialSetup_base {bexp : ℝ} (hM : 5 ≤ M) (hL2 : 2 ≤ (M : ℝ) ^ bexp) (hν : 0 < ν₀)
    (hν1 : ν₀ ≤ 10 ^ (-16 : ℝ)) (hbν : 10 ^ (3 : ℕ) ≤ bexp * ν₀) (hJ : (M : ℝ) ^ bexp ≤ J)
    (hn : J ^ (90 : ℝ) ≤ n) (hlog : Real.log ((n : ℝ) + 1) ≤ (M : ℝ) ^ (0.95 : ℝ)) :
    M6.IsInitialSetup ν₀ ((M : ℝ) ^ bexp) n M := by
  have hM1 : 1 ≤ M := le_trans (by norm_num) hM
  have hM1' : (1 : ℝ) ≤ M := Nat.one_le_cast.2 hM1
  have hM5 : (5 : ℝ) ≤ M := by exact_mod_cast hM
  have hMν : (M : ℝ) ^ (2 : ℝ) ≤ ((M : ℝ) ^ bexp) ^ ν₀ := by
    rw [← Real.rpow_mul (Nat.cast_nonneg _)]
    exact Real.rpow_le_rpow_of_exponent_le hM1' (le_trans (by norm_num) hbν)
  have h2M : 2 * (M : ℝ) ≤ (M : ℝ) ^ (2 : ℝ) := by
    rw [Real.rpow_two, sq]
    exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  refine ⟨hL2, hν, hν1, (Real.rpow_le_rpow (by positivity) hJ (by norm_num)).trans hn,
    max_le (le_trans (by linarith) (h2M.trans hMν)) (le_trans ?_ (h2M.trans hMν))⟩
  have h1 := log_add_le hM1 hlog
  have h2 : (M : ℝ) ^ (0.95 : ℝ) ≤ M :=
    (Real.rpow_le_rpow_of_exponent_le hM1' (by norm_num)).trans_eq (Real.rpow_one _)
  have h4 := Real.log_le_self (Nat.cast_nonneg (α := ℝ) M)
  linarith

/-- The increase of the relative error under the change of grid is absorbed. -/
lemma grid_error_le {bexp Cg c₀ Cm : ℝ} (hM : 1 ≤ M) (hb : 1000 ≤ bexp) (hJ : (M : ℝ) ^ bexp ≤ J)
    (h0 : 0 ≤ Cm * Cg * c₀) :
    (M : ℝ) ^ (-0.475 : ℝ) + 4 * Cm * Cg * c₀ * J ^ (-0.4 : ℝ) * (1 + (M : ℝ) ^ (-0.475 : ℝ)) ≤
      (1 + 8 * Cm * Cg * c₀) * (M : ℝ) ^ (-0.475 : ℝ) := by
  have hM1' : (1 : ℝ) ≤ M := Nat.one_le_cast.2 hM
  have hL0 : 0 < (M : ℝ) ^ bexp := Real.rpow_pos_of_pos (by linarith) _
  have hμ0 : 0 ≤ (M : ℝ) ^ (-0.475 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hμ1 : (M : ℝ) ^ (-0.475 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hM1' (by norm_num)
  have hJ4 : J ^ (-0.4 : ℝ) ≤ (M : ℝ) ^ (-0.475 : ℝ) := by
    have h1 : J ^ (-0.4 : ℝ) ≤ ((M : ℝ) ^ bexp) ^ (-0.4 : ℝ) := Real.rpow_le_rpow_of_nonpos hL0 hJ (by norm_num)
    have h2 := rpow_small (M := M) (bexp := bexp) (e := 0.4) (a := 0.475) hM (by linarith)
    rw [show (-(0.4 : ℝ)) = -0.4 by norm_num, show (-(0.475 : ℝ)) = -0.475 by norm_num] at h2
    exact h1.trans h2
  have h04 : 0 ≤ 4 * (Cm * Cg * c₀) := mul_nonneg zero_le_four h0
  have hprod : 4 * (Cm * Cg * c₀) * J ^ (-0.4 : ℝ) * (1 + (M : ℝ) ^ (-0.475 : ℝ)) ≤
      4 * (Cm * Cg * c₀) * (M : ℝ) ^ (-0.475 : ℝ) * 2 :=
    mul_le_mul (mul_le_mul_of_nonneg_left hJ4 h04) (by linarith) (by linarith) (mul_nonneg h04 hμ0)
  linear_combination hprod

variable {sJ : ℝ≥0} {A : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {err : ℝ}

/-- The assertions at an upper parameter. -/
lemma upper_conclusion {z : ℂ} {B : ℝ≥0∞} (hz : 0 < z.im) (hA : ∀ ω, (A ω).IsHermitian)
    (hr : ∀ ω, IsRangeOne (A ω)) (hsJ : (sJ : ℝ) = timeOf J) (hJ : 1 ≤ J) (hν : 0 ≤ ν₀) (hC : 0 ≤ Cpr)
    (hq : 0 ≤ q) (hErr : (M : ℝ) ^ (-0.475 : ℝ) ≤ err) (herr : 0 ≤ err)
    (core : P {ω | ¬ Data S Cpr q ν₀ Cemp J sJ z.re z.im (A ω)} ≤ B) :
    P {ω | ¬ (M6.InitialEstimateUpper S Cpr ν₀ Cemp q J err (M6.singletonGrid Λ) [z] (A ω) ∧
        ∀ g : Λ → ℂ, IsUpperSolution (A ω) S sJ z g →
          (∀ x, ‖g x - scStieltjes z‖ ≤ err) ∧
          (∀ i : Fin 3, displacementError (tauOf J) z.im i
              (twoRes (shiftedResolvent (A ω) S sJ z g) (shiftedResolvent (A ω) S sJ z g)ᴴ)
              (walkKernel S sJ (scStieltjes z) (conj (scStieltjes z))) < 1 / 5) ∧
          ∀ x y, matOpNorm (block (shiftedResolvent (A ω) S sJ z g) x y) ≤
            J ^ (ν₀ / 2) * profile Cpr q J x.1 y.1)} ≤ B := by
  refine le_trans (measure_mono ?_) core
  intro ω hω hdata
  refine hω ?_
  obtain ⟨⟨g₀, hg₀⟩, hall⟩ := hdata
  have hbr : ∀ g : Λ → ℂ, IsUpperSolution (A ω) S sJ z g → Br (A ω) S sJ z.re z.im g := by
    intro g hg
    unfold Br
    rw [ite_eq_left hz]
    exact hg
  have hg₀' : IsUpperSolution (A ω) S sJ z g₀ := by
    unfold Br at hg₀
    rwa [ite_eq_left hz] at hg₀
  refine ⟨?_, fun g hg => ?_⟩
  · have P₀ := hall g₀ hg₀
    rw [hsJ] at P₀ hg₀'
    exact P₀.upper (hA ω) (hr ω) hz hg₀' hJ hν hC hq hErr herr
  · have Pg := hall g (hbr g hg)
    rw [hsJ] at Pg
    have hm : mc z.re z.im = scStieltjes z := ite_eq_left hz
    have h := Pg.extra hErr
    rw [hm, ← hsJ] at h
    exact h

/-- The assertions at a real parameter, on a grid on which the relative error is at most `err`. -/
lemma real_conclusion {B : ℝ≥0∞} (hA : ∀ ω, (A ω).IsHermitian) (hr : ∀ ω, IsRangeOne (A ω))
    (hsJ : (sJ : ℝ) = timeOf J) (hJ : 1 ≤ J) (hν : 0 ≤ ν₀) (hC : 0 ≤ Cpr) (hq : 0 ≤ q)
    (hErr : (M : ℝ) ^ (-0.475 : ℝ) ≤ err) (herr : 0 ≤ err) (𝒢 : Finpartition Λ)
    (hgrid : ∀ ω (g : Λ → ℂ), IsPositiveBranch (A ω) S (timeOf J) E g →
      Pt S Cpr q ν₀ Cemp J ((M : ℝ) ^ (-0.475 : ℝ)) (timeOf J) E 0 (A ω) g →
      relError S (tauOf J) (realT (cellAverage 𝒢) (timeOf J) E g)
          (twoRes (shiftedResolvent (A ω) S (timeOf J) (E : ℂ) g)
            (shiftedResolvent (A ω) S (timeOf J) (E : ℂ) g)ᴴ) ≤ ENNReal.ofReal err)
    (core : P {ω | ¬ Data S Cpr q ν₀ Cemp J sJ E 0 (A ω)} ≤ B) :
    P {ω | ¬ (M6.InitialEstimateReal S Cpr ν₀ Cemp q J err 𝒢 E (A ω) ∧
        ∀ g : Λ → ℂ, IsPositiveBranch (A ω) S sJ E g →
          (∀ x, ‖g x - mscBoundary E‖ ≤ err) ∧
          (∀ i : Fin 3, displacementError (tauOf J) (E : ℂ).im i
              (twoRes (shiftedResolvent (A ω) S sJ E g) (shiftedResolvent (A ω) S sJ E g)ᴴ)
              (walkKernel S sJ (mscBoundary E) (conj (mscBoundary E))) < 1 / 5) ∧
          ∀ x y, matOpNorm (block (shiftedResolvent (A ω) S sJ E g) x y) ≤
            J ^ (ν₀ / 2) * profile Cpr q J x.1 y.1)} ≤ B := by
  refine le_trans (measure_mono ?_) core
  intro ω hω hdata
  refine hω ?_
  obtain ⟨⟨g₀, hg₀⟩, hall⟩ := hdata
  have hbr : ∀ g : Λ → ℂ, IsPositiveBranch (A ω) S sJ E g → Br (A ω) S sJ E 0 g := by
    intro g hg
    unfold Br
    rw [ite_eq_right (lt_irrefl _)]
    exact hg
  have hg₀' : IsPositiveBranch (A ω) S sJ E g₀ := by
    unfold Br at hg₀
    rwa [ite_eq_right (lt_irrefl _)] at hg₀
  have hm : mc E 0 = mscBoundary E := ite_eq_right (lt_irrefl _)
  refine ⟨?_, fun g hg => ?_⟩
  · have P₀ := hall g₀ hg₀
    rw [hsJ] at P₀ hg₀'
    exact P₀.real (hA ω) (hr ω) hg₀' hJ hν hC hq hErr herr 𝒢 (hgrid ω g₀ hg₀' P₀)
  · have Pg := hall g (hbr g hg)
    rw [hsJ] at Pg
    have h := Pg.extra hErr
    rw [hm, ← hsJ] at h
    exact h

end QD.Everylength
