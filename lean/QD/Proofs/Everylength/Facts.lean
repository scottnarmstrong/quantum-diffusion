module

public import QD.Defs.M6.Initial
public import QD.Proofs.Everylength.Analysis
public import QD.Lib.Semicircle

/-!
# The data of Proposition 12.4 at one time, and Definition 10.2 from them

Paper: proof of Proposition 12.4.

A parameter is a pair `(E, η)`, `η > 0` an upper parameter and `η = 0` a real energy. `Pt` collects what is known about one branch
solution at one time: every case of the proof ends in it, and Definition 10.2 and the further assertions of the proposition
follow.
-/

@[expose] public section

open scoped Matrix ComplexConjugate ENNReal ComplexOrder

namespace QD.Everylength

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The branch at the parameter `(E, η)`: the upper solution if `η > 0`, the positive branch if `η = 0`. -/
def Br (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (S : Matrix Λ Λ ℝ) (s E η : ℝ) (g : Λ → ℂ) : Prop :=
  if 0 < η then IsUpperSolution H S s ⟨E, η⟩ g else IsPositiveBranch H S s E g

/-- The semicircle value at the parameter `(E, η)`. -/
noncomputable def mc (E η : ℝ) : ℂ :=
  if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E

/-- The bounds on one branch solution `g` at the time `s`, at the length `J`, with error `μ`, on the singleton grid. -/
structure Pt (S : Matrix Λ Λ ℝ) (Cpr q ν₀ Cemp J μ s E η : ℝ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (g : Λ → ℂ) : Prop where
  norm : matOpNorm H ≤ J ^ ν₀
  im : ∀ x, (matImPart (block (shiftedResolvent H S s ⟨E, η⟩ g) x x) - (((J ^ ν₀)⁻¹ : ℝ) : ℂ) • 1).PosSemidef ∧
    (((J ^ ν₀ : ℝ) : ℂ) • 1 - matImPart (block (shiftedResolvent H S s ⟨E, η⟩ g) x x)).PosSemidef
  blk : ∀ x y, matOpNorm (block (shiftedResolvent H S s ⟨E, η⟩ g) x y) ≤ J ^ (ν₀ / 2) * profile Cpr q J x.1 y.1
  diag : ∀ x, matOpNorm (block (shiftedResolvent H S s ⟨E, η⟩ g) x x) ≤ Cemp
  inv : ∀ x, 0 < (g x).im ∧ ((g x).im)⁻¹ ≤ Cemp
  trace : ∀ x, ‖g x - mc E η‖ ≤ μ
  opp : distFromWalk S (cellAverage (M6.singletonGrid Λ)) s ⟨E, η⟩ (conj (⟨E, η⟩ : ℂ)) (mc E η) (conj (mc E η)) g
      (fun x => conj (g x))
      (twoRes (shiftedResolvent H S s ⟨E, η⟩ g) (shiftedResolvent H S s ⟨E, η⟩ g)ᴴ) ≤ ENNReal.ofReal μ
  same : distSame (1 - s) η (twoRes (shiftedResolvent H S s ⟨E, η⟩ g) (shiftedResolvent H S s ⟨E, η⟩ g))
      (walkKernel S s (mc E η) (mc E η)) ≤ μ
  disp : ∀ i : Fin 3, displacementError (1 - s) η i
      (twoRes (shiftedResolvent H S s ⟨E, η⟩ g) (shiftedResolvent H S s ⟨E, η⟩ g)ᴴ)
      (walkKernel S s (mc E η) (conj (mc E η))) ≤ 1 / 6
  rel : η = 0 → IsUnit (1 + ((1 - s : ℝ) : ℂ) •
        (twoRes (shiftedResolvent H S s ⟨E, η⟩ g) (shiftedResolvent H S s ⟨E, η⟩ g)ᴴ * (1 - cplx S))) ∧
      relError S (1 - s) (realT (cellAverage (M6.singletonGrid Λ)) s E g)
        (twoRes (shiftedResolvent H S s ⟨E, η⟩ g) (shiftedResolvent H S s ⟨E, η⟩ g)ᴴ) ≤ ENNReal.ofReal μ

lemma one_sub_timeOf (J : ℝ) : 1 - timeOf J = tauOf J := by
  unfold timeOf tauOf
  ring

lemma excessNorm_eq_zero (Q : Finset (Fin 3 → ℤ)) (C : ℝ) (f : Λ → ℝ) (h : ∀ x, f x ≤ C) : excessNorm Q C f = 0 := by
  have h0 : boxMean Q (fun x => max (f x - C) 0 ^ Numbers.excessExp) = 0 := by
    unfold boxMean
    rw [Finset.sum_eq_zero, zero_div]
    intro x _
    rw [max_eq_right (sub_nonpos.2 (h x)), zero_pow (by norm_num [Numbers.excessExp])]
  unfold excessNorm
  rw [h0, Real.zero_rpow (by norm_num [Numbers.excessExp])]

lemma rmsDeviation_le (Q : Finset (Fin 3 → ℤ)) (g : Λ → ℂ) (m : ℂ) {a : ℝ} (ha : 0 ≤ a) (h : ∀ x, ‖g x - m‖ ≤ a) :
    rmsDeviation Q g m ≤ a := by
  have h1 : boxMean Q (fun x => ‖g x - m‖ ^ 2) ≤ a ^ 2 := by
    unfold boxMean
    refine div_le_of_le_mul₀ (Nat.cast_nonneg _) (sq_nonneg _) ?_
    have hcard : (Finset.univ.filter fun x : Λ => x.1 ∈ Q).card ≤ Q.card :=
      Finset.card_le_card_of_injOn (fun x => x.1) (fun x hx => (Finset.mem_filter.1 hx).2)
        Subtype.val_injective.injOn
    refine (Finset.sum_le_card_nsmul _ _ (a ^ 2) fun x _ => pow_le_pow_left₀ (norm_nonneg _) (h x) 2).trans ?_
    rw [nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (sq_nonneg _)
  unfold rmsDeviation
  exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq ha)

variable {S : Matrix Λ Λ ℝ} {Cpr q ν₀ Cemp J μ err E η : ℝ} {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : Λ → ℂ}

/-- The crude bounds (i) of Definition 10.2. -/
lemma Pt.crude (P : Pt S Cpr q ν₀ Cemp J μ (timeOf J) E η H g) (hJ : 1 ≤ J) (hν : 0 ≤ ν₀) (hC : 0 ≤ Cpr)
    (hq : 0 ≤ q) :
    CrudeBoundsCore Cpr q J (J ^ ν₀) H (shiftedResolvent H S (timeOf J) ⟨E, η⟩ g) := by
  refine ⟨P.norm, P.im, fun x y => (P.blk x y).trans ?_⟩
  have hJ0 : 0 ≤ J := zero_le_one.trans hJ
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hJ (by linarith))
    (profile_nonneg' hC hq hJ0 _ _)

lemma Pt.excess (P : Pt S Cpr q ν₀ Cemp J μ (timeOf J) E η H g) (herr : 0 ≤ err) (Q : Finset (Fin 3 → ℤ)) :
    ExcessesAtMost Cemp err Q (shiftedResolvent H S (timeOf J) ⟨E, η⟩ g) g := by
  constructor
  · rw [excessNorm_eq_zero Q Cemp _ P.diag]
    exact herr
  · rw [excessNorm_eq_zero Q Cemp _ fun x => (P.inv x).2]
    exact herr

/-- The further assertions of the proposition. -/
lemma Pt.extra (P : Pt S Cpr q ν₀ Cemp J μ (timeOf J) E η H g) (hμ : μ ≤ err) :
    (∀ x, ‖g x - mc E η‖ ≤ err) ∧
      (∀ i : Fin 3, displacementError (tauOf J) η i
          (twoRes (shiftedResolvent H S (timeOf J) ⟨E, η⟩ g) (shiftedResolvent H S (timeOf J) ⟨E, η⟩ g)ᴴ)
          (walkKernel S (timeOf J) (mc E η) (conj (mc E η))) < 1 / 5) ∧
      ∀ x y, matOpNorm (block (shiftedResolvent H S (timeOf J) ⟨E, η⟩ g) x y) ≤
        J ^ (ν₀ / 2) * profile Cpr q J x.1 y.1 := by
  refine ⟨fun x => (P.trace x).trans hμ, fun i => ?_, P.blk⟩
  rw [← one_sub_timeOf]
  exact (P.disp i).trans_lt (by norm_num)

/-- Definition 10.2 at an upper parameter. -/
lemma Pt.upper (P : Pt S Cpr q ν₀ Cemp J μ (timeOf J) E η H g) (hH : H.IsHermitian) (hr : IsRangeOne H)
    (hη : 0 < η) (hg : IsUpperSolution H S (timeOf J) ⟨E, η⟩ g) (hJ : 1 ≤ J) (hν : 0 ≤ ν₀) (hC : 0 ≤ Cpr)
    (hq : 0 ≤ q) (hμ : μ ≤ err) (herr : 0 ≤ err) :
    M6.InitialEstimateUpper S Cpr ν₀ Cemp q J err (M6.singletonGrid Λ) [⟨E, η⟩] H := by
  have hm : mc E η = scStieltjes ⟨E, η⟩ := ite_eq_left hη
  have hmc : scStieltjes (conj (⟨E, η⟩ : ℂ)) = conj (mc E η) := by rw [hm, QD.Lib.Semicircle.scStieltjes_conj]
  refine ⟨hH, hr, fun _ => g, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    rw [List.mem_singleton.1 hz]
    exact hg
  · intro z hz
    rw [List.mem_singleton.1 hz]
    exact P.crude hJ hν hC hq
  · intro z hz Q _ _
    rw [List.mem_singleton.1 hz]
    exact P.excess herr Q
  · intro z₁ h1 z₂ h2
    rw [List.mem_singleton.1 h1, List.mem_singleton.1 h2, hmc, ← hm, ← one_sub_timeOf]
    exact ⟨P.opp.trans (ENNReal.ofReal_le_ofReal hμ), P.same.trans hμ⟩
  · intro z hz i
    rw [List.mem_singleton.1 hz, hmc, ← hm, ← one_sub_timeOf]
    exact (P.disp i).trans (by norm_num)

/-- Definition 10.2 at a real energy, on any grid on which the relative error is at most `err`. -/
lemma Pt.real (P : Pt S Cpr q ν₀ Cemp J μ (timeOf J) E 0 H g) (hH : H.IsHermitian) (hr : IsRangeOne H)
    (hg : IsPositiveBranch H S (timeOf J) E g) (hJ : 1 ≤ J) (hν : 0 ≤ ν₀) (hC : 0 ≤ Cpr)
    (hq : 0 ≤ q) (hμ : μ ≤ err) (herr : 0 ≤ err) (𝒢 : Finpartition Λ)
    (hrel : relError S (tauOf J) (realT (cellAverage 𝒢) (timeOf J) E g)
      (twoRes (shiftedResolvent H S (timeOf J) (E : ℂ) g) (shiftedResolvent H S (timeOf J) (E : ℂ) g)ᴴ) ≤
        ENNReal.ofReal err) :
    M6.InitialEstimateReal S Cpr ν₀ Cemp q J err 𝒢 E H := by
  have hz : (⟨E, 0⟩ : ℂ) = (E : ℂ) := rfl
  have hm : mc E 0 = mscBoundary E := ite_eq_right (lt_irrefl _)
  have hsame := P.same.trans hμ
  have hunit := (P.rel rfl).1
  have hcrude := P.crude hJ hν hC hq
  have hexc := fun Q => P.excess herr Q
  have hdisp := P.disp
  have htr := P.trace
  rw [hz] at hsame hunit hcrude hexc hdisp
  rw [hm, one_sub_timeOf] at hsame hdisp
  rw [one_sub_timeOf] at hunit
  rw [hm] at htr
  refine ⟨hH, hr, g, hg, hcrude, fun Q _ _ => hexc Q, hsame, hunit, hrel, fun Q _ => ?_, fun i => ?_⟩
  · exact rmsDeviation_le Q g _ herr fun x => (htr x).trans hμ
  · exact (hdisp i).trans (by norm_num)

end QD.Everylength
