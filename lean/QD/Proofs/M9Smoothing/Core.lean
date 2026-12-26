module

public import QD.Proofs.M9Smoothing.Event
public import QD.Proofs.M9Smoothing.Bound
public import QD.Proofs.M9Smoothing.Moment

/-!
# The matrix `Y`, the bad pairs and the tail of `‖Y‖`

"Let `Y = i(Ψ - Ψᵗ)` on the event in the statement and zero elsewhere" (proof of Lemma 14.12) as a function of the
coordinates, "In particular `Y` and `-Y` have the same law", the probability that the bound for `∑_Ω (Y - Y^{(Ω)})²`
fails, and Markov's inequality.
-/

@[expose] public section

open Matrix MeasureTheory QD.Lib.Smooth QD.Lib.PairIncrement QD.Lib.CoordLaw QD.Lib.CubeBlocks
open scoped Matrix ComplexConjugate ComplexOrder NNReal Matrix.Norms.L2Operator
open QD.Lib.Smooth hiding sq

namespace QD.M9Smoothing

section Markov

variable {α n : Type*} [MeasurableSpace α] [Fintype n] [DecidableEq n] {μ : Measure α} [IsProbabilityMeasure μ]

/-- Markov's inequality for the operator norm through the trace moment. -/
lemma real_norm_gt_le {Y : α → Matrix n n ℂ} (hm : MeasM Y) (hH : ∀ v, (Y v).IsHermitian) {C : ℝ}
    (hC : ∀ v, ‖Y v‖ ≤ C) {p : ℕ} (hp : 0 < p) {t : ℝ} (ht : 0 < t) :
    μ.real {v | t < ‖Y v‖} ≤ (∫ v, (Y v ^ (2 * p)).trace.re ∂μ) / t ^ (2 * p) := by
  have C0 : ∀ v : α, 0 ≤ C := fun v => (norm_nonneg _).trans (hC v)
  have hint : Integrable (fun v => (Y v ^ (2 * p)).trace.re) μ :=
    integrable_trace (measM_pow hm _) (c := C ^ (2 * p)) fun v =>
      (norm_pow_le' _ (by omega)).trans (pow_le_pow_left₀ (norm_nonneg _) (hC v) _)
  have h0 : ∀ v, 0 ≤ (Y v ^ (2 * p)).trace.re := fun v => by
    rw [← frob_pow (hH v)]
    exact frob_nonneg _
  have h := mul_meas_ge_le_integral_of_nonneg (μ := μ) (ae_of_all _ h0) hint (t ^ (2 * p))
  rw [le_div_iff₀ (pow_pos ht _), mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono fun v hv => ?_) (pow_nonneg ht.le _)) h
  exact (pow_le_pow_left₀ ht.le (le_of_lt hv) _).trans (norm_pow_le_trace (hH v) hp)

end Markov

variable {a : Fin 3 → ℤ} {n M L : ℕ} {S : Matrix (cube a n) (cube a n) ℝ} {J E b ε cstar : ℝ}
  {𝒢 : Finpartition (cube a n)} {Cpoly Cfac : ℝ}

/-- The coordinates on the real event. -/
def Bset (S : Matrix (cube a n) (cube a n) ℝ) (J E : ℝ) (𝒢 : Finpartition (cube a n)) (Cpoly Cfac ε : ℝ) :
    Set (CubeDirection (cube a n) M → ℝ) :=
  {v | Good S J E 𝒢 n Cpoly Cfac ε (coordMatrix S v)}

/-- The coordinates on the real event and on its image under conjugation. -/
def B2 (S : Matrix (cube a n) (cube a n) ℝ) (J E : ℝ) (𝒢 : Finpartition (cube a n)) (Cpoly Cfac ε : ℝ) :
    Set (CubeDirection (cube a n) M → ℝ) :=
  Bset S J E 𝒢 Cpoly Cfac ε ∩ sigma ⁻¹' Bset S J E 𝒢 Cpoly Cfac ε

open Classical in
/-- `Y = i(Ψ - Ψᵗ)` on the event and zero elsewhere. -/
noncomputable def Yv (S : Matrix (cube a n) (cube a n) ℝ) (J E : ℝ) (𝒢 : Finpartition (cube a n))
    (Cpoly Cfac ε b : ℝ) (v : CubeDirection (cube a n) M → ℝ) : Matrix (cube a n) (cube a n) ℂ :=
  if v ∈ B2 S J E 𝒢 Cpoly Cfac ε then
    Complex.I • (PsiofH S J E 𝒢 b (coordMatrix S v) - (PsiofH S J E 𝒢 b (coordMatrix S v))ᵀ)
  else 0

/-- The standing assumptions of the probabilistic part. -/
structure Run (S : Matrix (cube a n) (cube a n) ℝ) (M L : ℕ) (J E b ε cstar : ℝ) : Prop where
  ctx : Ctx S M J
  frame : Frame S L b (7 * ε) cstar
  var : QD.M1Variational.Stmt
  energy : E ^ 2 < 4
  eps0 : 0 < ε
  eps14 : ε ≤ 1 / 14

lemma measurableSet_Bset (h : Run S M L J E b ε cstar) :
    MeasurableSet (Bset (M := M) S J E 𝒢 Cpoly Cfac ε) ∧
      Measurable fun v : CubeDirection (cube a n) M → ℝ => gsel S J E (coordMatrix S v) :=
  measurableSet_good h.ctx (measM_coordMatrix S) (fun v => QD.Lib.CoordHerm.coordMatrix_herm S v)
    fun v => QD.Lib.RangeOne.isRangeOne_sum_direction S v

lemma measurableSet_B2 (h : Run S M L J E b ε cstar) : MeasurableSet (B2 (M := M) S J E 𝒢 Cpoly Cfac ε) :=
  (measurableSet_Bset h).1.inter ((measurePreserving_sigma (timeOf J).toNNReal).measurable (measurableSet_Bset h).1)

lemma measM_Yv (h : Run S M L J E b ε cstar) : MeasM (Yv (M := M) S J E 𝒢 Cpoly Cfac ε b) := by
  classical
  set H := fun v : CubeDirection (cube a n) M → ℝ => coordMatrix S v with hH
  have hg := (measurableSet_Bset (𝒢 := 𝒢) (Cpoly := Cpoly) (Cfac := Cfac) h).2
  obtain ⟨-, mP, -, mC⟩ := measM_forms (S := S) (J := J) (E := E) (𝒢 := 𝒢) (H := H) (measM_coordMatrix S) hg
  have mW : MeasM fun v => WofH S J E 𝒢 b (H v) :=
    (MeasM.smul measurable_const mP).add (MeasM.smul measurable_const mC)
  have mΨ : MeasM fun v => PsiofH S J E 𝒢 b (H v) := MeasM.smul measurable_const mW.inv
  have mD : MeasM fun v => Complex.I • (PsiofH S J E 𝒢 b (H v) - (PsiofH S J E 𝒢 b (H v))ᵀ) :=
    MeasM.smul measurable_const (mΨ.sub (measM_transpose mΨ))
  intro i j
  have e : (fun v => Yv (M := M) S J E 𝒢 Cpoly Cfac ε b v i j) = fun v =>
      if v ∈ B2 S J E 𝒢 Cpoly Cfac ε then
        (Complex.I • (PsiofH S J E 𝒢 b (H v) - (PsiofH S J E 𝒢 b (H v))ᵀ)) i j else 0 := by
    funext v
    unfold Yv
    split_ifs <;> rfl
  rw [e]
  exact Measurable.ite (measurableSet_B2 h) (mD i j) measurable_const

/-- `Y` is a bounded Hermitian matrix which changes sign under conjugation. -/
lemma Yv_props (h : Run S M L J E b ε cstar) :
    (∀ v : CubeDirection (cube a n) M → ℝ, (Yv S J E 𝒢 Cpoly Cfac ε b v).IsHermitian) ∧
      (∀ v : CubeDirection (cube a n) M → ℝ, ‖Yv S J E 𝒢 Cpoly Cfac ε b v‖ ≤ 8) ∧
      ∀ v : CubeDirection (cube a n) M → ℝ, Yv S J E 𝒢 Cpoly Cfac ε b (sigma v) =
        -Yv S J E 𝒢 Cpoly Cfac ε b v := by
  have good : ∀ v : CubeDirection (cube a n) M → ℝ, v ∈ Bset S J E 𝒢 Cpoly Cfac ε →
      IsData S J (7 * ε) (TofH S J E 𝒢 (coordMatrix S v)) (CofH S J E 𝒢 (coordMatrix S v)) ∧
        IsRealM (TofH S J E 𝒢 (coordMatrix S v)) ∧ IsRealM (CofH S J E 𝒢 (coordMatrix S v)) :=
    fun v hv => good_data h.ctx h.var h.energy h.eps0 h.eps14 hv
  refine ⟨fun v => ?_, fun v => ?_, fun v => ?_⟩
  · unfold Yv
    split_ifs with hv
    · exact isHermitian_anti (isRealM_psi (good v hv.1).2.1 (good v hv.1).2.2)
    · exact isHermitian_zero
  · unfold Yv
    split_ifs with hv
    · have h4 : ‖PsiofH S J E 𝒢 b (coordMatrix S v)‖ ≤ 4 :=
        (isUnit_W_and_norm_psi h.frame.walk J h.frame.b0 h.frame.bh h.frame.eta (good v hv.1).1).2
      have h4t := (QD.Lib.MatrixBasics.norm_transpose_le_self _).trans h4
      rw [norm_smul, Complex.norm_I, one_mul]
      exact (norm_sub_le _ _).trans (by linarith)
    · rw [norm_zero]
      norm_num
  · have hmem : sigma v ∈ B2 S J E 𝒢 Cpoly Cfac ε ↔ v ∈ B2 S J E 𝒢 Cpoly Cfac ε := by
      simp only [B2, Set.mem_inter_iff, Set.mem_preimage, sigma_sigma, and_comm]
    unfold Yv
    by_cases hv : v ∈ B2 S J E 𝒢 Cpoly Cfac ε
    · have ht := (good_transpose h.ctx (H := coordMatrix S v) hv.1).2.2 b
      rw [ite_eq_left (hmem.2 hv), ite_eq_left hv, coordMatrix_sigma, ht, transpose_transpose, ← smul_neg, neg_sub]
    · rw [ite_eq_right (mt hmem.1 hv), ite_eq_right hv, neg_zero]

/-- The group of a coordinate: the block of its root site. -/
def grp (a : Fin 3 → ℤ) (n L : ℕ) (ι : CubeDirection (cube a n) M) : Finset (Fin 3 → ℤ) :=
  (blocks a n L).part ι.root.site.1

lemma mix_grp {Q : Finset (Fin 3 → ℤ)} (hQ : Q ∈ (blocks a n L).parts) (v w : CubeDirection (cube a n) M → ℝ) :
    mix (fun ι => grp a n L ι = Q) v w = replaceCoords Q v w := by
  funext ι
  unfold mix replaceCoords grp
  exact if_congr ((blocks a n L).part_eq_iff_mem hQ) rfl rfl

/-- The changes made by the replacements are localized. -/
def LocAll (S : Matrix (cube a n) (cube a n) ℝ) (L : ℕ) (J E : ℝ) (𝒢 : Finpartition (cube a n))
    (Cpoly Cfac ε δ : ℝ) (z : (CubeDirection (cube a n) M → ℝ) × (CubeDirection (cube a n) M → ℝ)) : Prop :=
  ∀ Q ∈ (blocks a n L).parts, z.1 ∈ Bset S J E 𝒢 Cpoly Cfac ε →
    replaceCoords Q z.1 z.2 ∈ Bset S J E 𝒢 Cpoly Cfac ε →
    Loc J δ Q (TofH S J E 𝒢 (coordMatrix S z.1)) (CofH S J E 𝒢 (coordMatrix S z.1))
      (TofH S J E 𝒢 (coordMatrix S (replaceCoords Q z.1 z.2)))
      (CofH S J E 𝒢 (coordMatrix S (replaceCoords Q z.1 z.2)))

/-- The local energies of the solutions of either equation on the real event (Lemma 14.11). -/
def Energy (S : Matrix (cube a n) (cube a n) ℝ) (M : ℕ) (J E : ℝ) (𝒢 : Finpartition (cube a n))
    (Cpoly Cfac ε b e : ℝ) : Prop :=
  ∀ H : Matrix (cube a n × Fin M) (cube a n × Fin M) ℂ, Good S J E 𝒢 n Cpoly Cfac ε H →
    ∀ f w : cube a n → ℂ, QD.Lib.Smooth.sq f = 1 →
      ((WofH S J E 𝒢 b H)ᵀ *ᵥ w = (Real.sqrt b : ℂ) • f ∨ WofH S J E 𝒢 b H *ᵥ w = (Real.sqrt b : ℂ) • f) →
      ∀ x : Fin 3 → ℤ, localEnergy J b S w (boxAbout (cube a n) x (12 * J ^ (10 : ℝ))) ≤ e

/-- On a pair with all replacements on the event and localized changes, the sum of squares is bounded. -/
lemma posSemidef_repSq (h : Run S M L J E b ε cstar) {δ e κ : ℝ} (hJL : J ^ (8 : ℝ) ≤ L)
    (hLJ : 6 * (L : ℝ) ≤ 12 * J ^ (10 : ℝ)) (hδ : 0 ≤ δ) (he : 0 ≤ e)
    (hen : Energy S M J E 𝒢 Cpoly Cfac ε b e)
    (hκ : 4 * (2 * (5 * 10 ^ 7) ^ 2 * e * (15 ^ 3 * (16 / cstar)) +
        2 * (blocks a n L).parts.card * (δ * (16 + 32 * (1 + (cube a n).card) ^ 2 / b)) ^ 2) ≤ κ)
    {z : (CubeDirection (cube a n) M → ℝ) × (CubeDirection (cube a n) M → ℝ)}
    (h1 : z.1 ∈ B2 S J E 𝒢 Cpoly Cfac ε)
    (h2 : ∀ Q ∈ (blocks a n L).parts, replaceCoords Q z.1 z.2 ∈ B2 S J E 𝒢 Cpoly Cfac ε)
    (hloc : LocAll S L J E 𝒢 Cpoly Cfac ε δ z) :
    ((κ : ℂ) • (1 : Matrix (cube a n) (cube a n) ℂ) -
      repSq (grp a n L) (Yv S J E 𝒢 Cpoly Cfac ε b) (blocks a n L).parts z).PosSemidef := by
  classical
  have gd := good_data h.ctx h.var h.energy h.eps0 h.eps14 (𝒢 := 𝒢) (H := coordMatrix S z.1) h1.1
  set T' := fun Q => TofH S J E 𝒢 (coordMatrix S (replaceCoords Q z.1 z.2)) with hT'
  set C' := fun Q => CofH S J E 𝒢 (coordMatrix S (replaceCoords Q z.1 z.2)) with hC'
  set Y' := fun Q => Yv S J E 𝒢 Cpoly Cfac ε b (replaceCoords Q z.1 z.2) with hY'
  have e1 : repSq (grp a n L) (Yv S J E 𝒢 Cpoly Cfac ε b) (blocks a n L).parts z =
      ∑ Q ∈ (blocks a n L).parts, (Yv S J E 𝒢 Cpoly Cfac ε b z.1 - Y' Q) *
        (Yv S J E 𝒢 Cpoly Cfac ε b z.1 - Y' Q) := by
    refine Finset.sum_congr rfl fun Q hQ => ?_
    simp only [repDiff, mix_grp hQ, hY']
  rw [e1]
  refine posSemidef_of_blocks h.frame gd.1 hJL hδ he T' C' (fun Q hQ => ?_) hκ ?_ (fun Q hQ => ?_)
    ((Yv_props h).1 _) fun Q _ => (Yv_props h).1 _
  · have gd' := good_data h.ctx h.var h.energy h.eps0 h.eps14 (𝒢 := 𝒢)
      (H := coordMatrix S (replaceCoords Q z.1 z.2)) (h2 Q hQ).1
    refine ⟨gd'.1, gd'.2.1, gd'.2.2, hloc Q hQ h1.1 (h2 Q hQ).1, fun f' v hf' hv => ?_⟩
    exact (localEnergy_mono (boxAbout_mono hLJ) h.frame.b0.le S v).trans
      (hen _ (h2 Q hQ).1 f' v hf' hv _)
  · unfold Yv
    rw [ite_eq_left h1]
    rfl
  · simp only [hY']
    unfold Yv
    rw [ite_eq_left (h2 Q hQ)]
    rfl

end QD.M9Smoothing
