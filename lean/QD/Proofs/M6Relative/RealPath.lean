module

public import QD.Statements.M6.M6EntriesClaim
public import QD.Proofs.M6Relative.GenericPath
public import QD.Proofs.M6Relative.RealScales
public import QD.Proofs.M6Relative.RealCond
public import QD.Proofs.M6Relative.Start
public import QD.Proofs.M6Relative.CentredAt

/-!
# Lemma 10.7 at `η = 0`: the data at every time up to the stopping time (§10.2)

"All the preceding estimates hold up to every mesh horizon" needs the bounds of `M6ToStopClaim` and `M6EntriesClaim` at every time
up to `σ`; on the path they hold only on the closure `F` of the good unknowns, so they are read off closed sets.

`realSet … := matrixCond ∩ realCond ∩ locCond ∩ normCond` (closed, `isClosed_realSet`). `RealPt cd Λ E t C ε K CH Cpos Cpr q H' g`:
`RealAt` (Step 3), the Hermitian input, the positive branch, the invertible Jacobian and the four bounds of `realCond` at
`h = h(t)` (Step 1). `realPt_of_mem`: `Setup.Base` and membership in `realSet` give `RealPt`. `real_path`: `shared_path` at
`η = 0` with `F ⊆ realSet` (the constants `C` of `M6ToStopClaim`, chosen after `C_pr`, and `K ≥ 1` of `M6EntriesClaim`, after
`q, b`): the exit time `σ`, the chosen solution `gs` (equal to `gp` up to a live time), and a.s. `RealPt` at every `u ≤ σ`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexConjugate NNReal ENNReal Matrix.Norms.L2Operator

namespace QD.M6Relative

open QD.Lib.M6Path

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The data at one time `t` of the stopped path at `E + i0`. -/
structure RealPt (cd : Cond) (Λ : Finset (Fin 3 → ℤ)) (E t C ε K CH Cpos Cpr q : ℝ)
    (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : Λ → ℂ) : Prop where
  at' : RealAt cd Λ E t C ε CH Cpos Cpr q H' g
  herm : H'.IsHermitian
  branch : IsPositiveBranch H' (walkMatrix cd Λ) t E g
  jac : IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes (shiftedResolvent H' (walkMatrix cd Λ) t ⟨E, 0⟩ g)
    (shiftedResolvent H' (walkMatrix cd Λ) t ⟨E, 0⟩ g) * cplx (walkMatrix cd Λ)))
  tr : ∀ x : Λ, ∑ ι : CubeDirection Λ M, ‖traceCoeff (walkMatrix cd Λ) t (shiftedResolvent H' (walkMatrix cd Λ) t ⟨E, 0⟩ g)
    (direction (walkMatrix cd Λ) ι) x‖ ^ 2 ≤ K * heightLength (1 - t) 0 / (M : ℝ) ^ 2
  trd : ∀ x : Λ, ∑ r : Root Λ, ‖rootTraceDrift (walkMatrix cd Λ) t (shiftedResolvent H' (walkMatrix cd Λ) t ⟨E, 0⟩ g) r x‖ ≤
    K * heightLength (1 - t) 0 ^ (3 / 2 : ℝ) / (M : ℝ) ^ 2
  noise : ∀ ℬ : Finset (Root Λ), √(familyVariance fun ι : CubeDirection Λ M =>
    if ι.root ∈ ℬ then pairNoise (walkMatrix cd Λ) t (shiftedResolvent H' (walkMatrix cd Λ) t ⟨E, 0⟩ g)
      (shiftedResolvent H' (walkMatrix cd Λ) t ⟨E, 0⟩ g)ᴴ ι else 0) ≤ K * heightLength (1 - t) 0 ^ 3 / M
  drift : ∀ ℬ : Finset (Root Λ), ‖∑ r ∈ ℬ, pairRootDrift (walkMatrix cd Λ) t
    (shiftedResolvent H' (walkMatrix cd Λ) t ⟨E, 0⟩ g) (shiftedResolvent H' (walkMatrix cd Λ) t ⟨E, 0⟩ g)ᴴ r‖ ≤
    K * heightLength (1 - t) 0 ^ 4 / (M : ℝ) ^ 2

/-- The closed conditions of the real part. -/
def realSet (S : Matrix Λ Λ ℝ) (m : ℂ) (T ε K CH Cpos Cpr q C : ℝ) (len : ℝ → ℝ) : Set (Unknowns Λ M) :=
  matrixCond S 0 m T ε K len ∩ realCond S T K len ∩ locCond S T CH Cpos Cpr q len ∩ normCond T C len

lemma isClosed_realSet (S : Matrix Λ Λ ℝ) (hS : ‖cplx S‖ ≤ 1) (m : ℂ) (T ε K CH Cpos Cpr q C : ℝ) (len : ℝ → ℝ)
    (hlen : Continuous len) (hpos : ∀ t, 0 < len t) (hL : 0 < Cpr * q) (hT : T < ‖walkLambda m (conj m)‖) :
    IsClosed (realSet (M := M) S m T ε K CH Cpos Cpr q C len) :=
  (((isClosed_matrixCond S hS 0 m T ε K len hlen hT).inter (isClosed_realCond S T K len hlen)).inter
    (isClosed_locCond S T CH Cpos Cpr q hL hlen hpos)).inter (isClosed_normCond T C hlen)

lemma mscOf_real (E : ℝ) : mscOf (⟨E, 0⟩ : ℂ) = mscBoundary E := by
  simp [mscOf]

/-- **`RealPt` from the basic conditions and the closed conditions.** -/
lemma realPt_of_mem {cd : Cond} {E T ε c C' C K CH Cpos Cpr q t : ℝ} (hc : 0 < c) (hT0 : 0 < 1 - T + 0)
    (hT1 : T < 1) (htT : t ≤ T) {m : ℂ} (hmE : m = mscBoundary E) {v : CubeDirection Λ M → ℝ} {g : Λ → ℂ}
    {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {J : Matrix Λ Λ ℂ}
    (hB : Setup.Base (M := M) ⟨walkMatrix cd Λ, ⟨E, 0⟩, m, T, ε, c, C'⟩ t (input (walkMatrix cd Λ) v) g G J)
    (hm : (t, v, g, G, J) ∈ realSet (walkMatrix cd Λ) m T ε K CH Cpos Cpr q C
      (Setup.len (M := M) ⟨walkMatrix cd Λ, ⟨E, 0⟩, m, T, ε, c, C'⟩)) :
    RealPt cd Λ E t C ε K CH Cpos Cpr q (input (walkMatrix cd Λ) v) g := by
  subst hmE
  set D : Setup Λ M := ⟨walkMatrix cd Λ, ⟨E, 0⟩, mscBoundary E, T, ε, c, C'⟩ with hD
  have hlen : D.len t = heightLength (1 - t) 0 := D.len_eq htT
  obtain ⟨hG, hJ, hsol, hU, hbr⟩ := hB.spec D le_rfl hc (D.len_pos hT0 t) (htT.trans hT1.le)
    fun _ => lt_of_le_of_lt htT hT1
  subst hG
  obtain ⟨⟨⟨⟨-, hinv, hdist, -, -⟩, ⟨-, htr, htd, hno, hdr⟩⟩, ⟨-, hH, hpos⟩⟩, ⟨-, hJn, hGn⟩⟩ := hm
  simp only at hinv hdist htr htd hno hdr hH hpos hJn hGn
  rw [hlen] at htr htd hno hdr hpos hGn
  have hbr' : IsPositiveBranch (input (walkMatrix cd Λ) v) (walkMatrix cd Λ) t E g := by
    have e : ¬ (0 < D.z.im) := lt_irrefl 0
    rw [ite_eq_right e] at hbr
    exact hbr
  refine ⟨⟨hsol, QD.Lib.RangeOne.isRangeOne_sum_direction _ v, ⟨J, hinv, hJn⟩, hGn, ?_, ?_, hH, hpos⟩,
    isHermitian_input _ v, hbr', hU, htr, htd, hno, hdr⟩
  · rw [add_zero] at hdist
    exact hdist
  · intro x
    rw [mscOf_real]
    exact hB.close x

/-- A bound with constant `K` holds with any larger constant. -/
lemma le_const_mul_div {a K K' x y : ℝ} (hK : K ≤ K') (hx : 0 ≤ x) (hy : 0 ≤ y) (h : a ≤ K * x / y) :
    a ≤ K' * x / y :=
  h.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hK hx) hy)

/-- The length is at most `min(M^b, An)` before the final time `T = min 1 (1 + η - min(M^b, An)^{-2})`. -/
lemma height_le_of_le_T {Hs η t : ℝ} (hη : 0 ≤ η) (hstart : heightLength 1 η ≤ Hs)
    (ht : t ≤ min 1 (1 + η - (Hs ^ 2)⁻¹)) : heightLength (1 - t) η ≤ Hs := by
  have hHs0 : 0 < Hs := lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith) _) hstart
  have h1 : (Hs ^ 2)⁻¹ ≤ 1 - t + η := by linarith [min_le_right 1 (1 + η - (Hs ^ 2)⁻¹)]
  have hx : 0 < 1 - t + η := (inv_pos.2 (pow_pos hHs0 2)).trans_le h1
  unfold heightLength
  rw [Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow, inv_le_comm₀ (Real.sqrt_pos.2 hx) hHs0,
    Real.le_sqrt (inv_nonneg.2 hHs0.le) hx.le, inv_pow]
  exact h1

/-- The reference parameter at `η = 0` is below `‖λ‖`, for the closedness of `matrixCond`. -/
lemma lt_norm_walkLambda {E T : ℝ} (hE : |E| < 2) (hT : T < 1) :
    T < ‖walkLambda (mscBoundary E) (conj (mscBoundary E))‖ := by
  obtain ⟨hm1, hm⟩ := mscOf_facts (z := ⟨E, 0⟩) hE le_rfl zero_le_one
  rw [mscOf_real] at hm1 hm
  have hm0 : 0 < ‖mscBoundary E‖ := norm_pos_iff.2 fun h => by rw [h, Complex.zero_im] at hm; exact lt_irrefl 0 hm
  have h1 : 1 ≤ ‖walkLambda (mscBoundary E) (conj (mscBoundary E))‖ := by
    rw [walkLambda, norm_inv, norm_mul, Complex.norm_conj, le_inv_comm₀ one_pos (by positivity), inv_one]
    nlinarith
  linarith

/-- **The stopped path at `η = 0` with the data at every time up to `σ`** (`shared_path` and `F ⊆ realSet`). -/
theorem real_path (hStop : QD.M6ToStopClaim.Stmt) (hEnt : QD.M6EntriesClaim.Stmt) {a b' : ℝ} (ha : -2 < a)
    (hab : a ≤ b') (hb' : b' < 2) {cstar : ℝ} (hcs : 0 < cstar) (hcs' : cstar ≤ 1 / 12) {A : ℝ} (hA : 0 < A) :
    ∃ Cpr₀ : ℝ, 1 ≤ Cpr₀ ∧ ∀ Cpr : ℝ, Cpr₀ ≤ Cpr → ∃ C : ℝ, 0 < C ∧
    ∀ CH Cpos Cmom Cop : ℝ, 0 < CH → 4 < Cpos → 4 < Cmom → 16 < Cop → ∀ q : ℝ, 10003 ≤ q → ∀ b : ℝ, 0 < b →
    ∃ K : ℝ, 1 ≤ K ∧ ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
    ∀ n : ℕ, Real.log ((n : ℝ) + 1) ≤ (M : ℝ) ^ (0.95 : ℝ) →
    ∀ Λ : Finset (Fin 3 → ℤ), IsCubeOfSide Λ n →
    ∀ cd : Cond, (∀ x j, cstar ≤ cd x j) → (∀ x, cd.degree x ≤ 1 / 2) →
    ∀ E : ℝ, a ≤ E → E ≤ b' → ∀ η : ℝ, η = 0 →
    heightLength 1 η ≤ min ((M : ℝ) ^ b) (A * n) →
    ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
    ∀ gp : ℝ≥0 → Ω → Λ → ℂ,
      let S := walkMatrix cd Λ
      let z : ℂ := ⟨E, η⟩
      let m : ℂ := if 0 < η then scStieltjes z else mscBoundary E
      let H : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun s ω => hermitianBM S W s ω
      let h : ℝ≥0 → ℝ := fun s => heightLength (1 - s) η
      let Live : ℝ≥0 → Ω → Prop := fun s ω => ∀ u : ℝ≥0, u ≤ s →
        (u : ℝ) ≤ 1 ∧ (η = 0 → (u : ℝ) < 1) ∧ h u ≤ min ((M : ℝ) ^ b) (A * n) ∧
        (if 0 < η then IsUpperSolution (H u ω) S u z (gp u ω) else IsPositiveBranch (H u ω) S u E (gp u ω)) ∧
        M6.StoppingBounds S Cpr q CH Cpos Cmom Cop u η z m (H u ω) (gp u ω)
      let T : ℝ := min 1 (1 + η - (min ((M : ℝ) ^ b) (A * n) ^ 2)⁻¹)
      ∃ (σ : Ω → ℝ≥0) (gs : ℝ≥0 → Ω → Λ → ℂ), IsStoppingTime ℱ.rightCont (fun ω => (σ ω : WithTop ℝ≥0)) ∧
        (∀ ω (s : ℝ≥0), Live s ω → s ≤ σ ω ∧ ∀ u ≤ s, gs u ω = gp u ω) ∧ 0 ≤ T ∧ T < 1 ∧
        ∀ᵐ ω ∂P, (∀ ι : CubeDirection Λ M, Continuous fun u => W ι.toLattice u ω) ∧
          (∀ ι : CubeDirection Λ M, W ι.toLattice 0 ω = 0) ∧
          ∀ u : ℝ≥0, u ≤ σ ω → (u : ℝ) ≤ T ∧
            RealPt cd Λ E u C ((M : ℝ) ^ (-0.49 : ℝ)) K CH Cpos Cpr q (H u ω) (gs u ω) := by
  obtain ⟨Cs, hCs, hsp⟩ := shared_path hStop ha hab hb' hcs hcs' hA
  obtain ⟨CprT, hCprT, hT1⟩ := hStop.1 a b' ha hab hb' cstar hcs hcs' A hA
  obtain ⟨CprE, hCprE, hE1⟩ := hEnt a b' ha hab hb' cstar hcs hcs' A hA
  refine ⟨max Cs (max CprT CprE), hCs.trans (le_max_left _ _), fun Cpr hCpr => ?_⟩
  have hCs' : Cs ≤ Cpr := (le_max_left _ _).trans hCpr
  have hCT : CprT ≤ Cpr := (le_max_left _ _).trans ((le_max_right _ _).trans hCpr)
  have hCE : CprE ≤ Cpr := (le_max_right _ _).trans ((le_max_right _ _).trans hCpr)
  have hCpr0 : 0 < Cpr := lt_of_lt_of_le one_pos (hCs.trans hCs')
  obtain ⟨C, c, hC, hc, hT2⟩ := hT1 Cpr hCT
  refine ⟨C, hC, fun CH Cpos Cmom Cop hCH hCpos hCmom hCop q hq b hb => ?_⟩
  obtain ⟨K, hK, M₀E, hE2⟩ := hE1 Cpr hCE CH Cpos Cmom Cop hCH hCpos hCmom hCop q hq b hb
  obtain ⟨CqT, -, M₀T, hT3⟩ := hT2 CH Cpos Cmom Cop hCH hCpos hCmom hCop q hq b hb
  obtain ⟨M₀s, hsp2⟩ := hsp Cpr hCs' CH Cpos Cmom Cop hCH hCpos hCmom hCop q hq b hb
  refine ⟨K + 1, by linarith, max M₀s (max M₀E M₀T), fun M hM n hn Λ hΛ cd hcd hdeg E hEa hEb η hη0 hstart Ω mΩ P ℱ W
    hW gp => ?_⟩
  subst hη0
  have hMs : M₀s ≤ M := (le_max_left _ _).trans hM
  have hME : M₀E ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans hM)
  have hMT : M₀T ≤ M := (le_max_right _ _).trans ((le_max_right _ _).trans hM)
  obtain ⟨D, hDS, hDz, hDm, hDT, hDε, hDc, hT0, -, hTη, hTb, ⟨Dp⟩⟩ :=
    hsp2 M hMs n hn Λ hΛ cd hcd hdeg E hEa hEb 0 (Or.inl rfl) hstart Ω mΩ P ℱ W hW gp
  intro S z m H h Live T
  have hE2' : |E| < 2 := abs_lt.2 ⟨ha.trans_le hEa, hEb.trans_lt hb'⟩
  have hTlt : T < 1 := hTη rfl
  have hmE : m = mscBoundary E := by simp [m]
  have hcnn : ∀ x j, 0 ≤ cd x j := fun x j => hcs.le.trans (hcd x j)
  have hSn : ‖cplx S‖ ≤ 1 := Lib.Walk.norm_cplx_le_one_of_symm_stochastic _ Lib.Walk.walkMatrix_symm
    (Lib.Walk.walkMatrix_nonneg hcnn hdeg) Lib.Walk.walkMatrix_row_sum
  have hε0 : (0 : ℝ) ≤ (M : ℝ) ^ (-0.49 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg M) _
  have hlenD : ∀ t : ℝ, t ≤ T → D.len t = heightLength (1 - t) 0 := fun t ht => by
    rw [D.len_eq (hDT ▸ ht), hDz]
  -- the closed set contains the good unknowns
  set X : Set (Unknowns Λ M) := realSet S m T ((M : ℝ) ^ (-0.49 : ℝ)) (K + 1) CH Cpos Cpr q C D.len with hX
  have hXc : IsClosed X := isClosed_realSet S hSn m T _ (K + 1) CH Cpos Cpr q C D.len
    (D.continuous_len (by rw [hDT, hDz]; exact hTb)) (D.len_pos (by rw [hDT, hDz]; exact hTb))
    (mul_pos hCpr0 (by linarith)) (hmE ▸ lt_norm_walkLambda hE2' hTlt)
  have hsub : closure (okSet S z T (okPred S Cpr q CH Cpos Cmom Cop E 0 z m)) ⊆ X := by
    refine closure_okSet_subset hXc fun t v g ht0 htT ⟨hbr, hstop⟩ => ?_
    have ht1 : t < 1 := lt_of_le_of_lt htT hTlt
    have hheight := height_le_of_le_T le_rfl hstart htT
    have hH' := isHermitian_input S v
    have hR := QD.Lib.RangeOne.isRangeOne_sum_direction S v
    obtain ⟨-, -, -, hGn, -, -, hU, -, hJn, -⟩ := hT3 M hMT n hn Λ hΛ cd hcd hdeg E hEa hEb 0 (Or.inl rfl) t ht0
      ht1.le (fun _ => ht1) hheight (input S v) hH' hR g hbr hstop
    obtain ⟨hsite, hfam⟩ := hE2 M hME n hn Λ hΛ cd hcd hdeg E hEa hEb 0 (Or.inl rfl) t ht0 ht1.le (fun _ => ht1)
      hheight (input S v) hH' hR g hbr hstop _ (Or.inr rfl)
    have hl := hlenD t htT
    have hinv := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hU)
    have hd := (distOpp_parts hε0 hstop.2.1).2.1
    have hΔ : ‖specGap z (conj z)‖ = 0 := by simp [z, specGap_conj_self]
    rw [hΔ] at hd
    have hh0 : 0 ≤ heightLength (1 - t) 0 := (Real.rpow_pos_of_pos (by linarith) _).le
    have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    have hK1 : K ≤ K + 1 := by linarith
    refine ⟨⟨⟨⟨⟨ht0, htT⟩, hinv, ?_, ?_, ?_⟩, ⟨⟨ht0, htT⟩, hinv⟩, fun x => ?_, fun x => ?_, fun ℬ => ?_, fun ℬ => ?_⟩,
      mem_locCond_of_stopping ⟨ht0, htT⟩ hl v g _ hstop⟩, ⟨ht0, htT⟩, ?_, ?_⟩
    · exact hd
    · have hv := (hfam Finset.univ).1
      simp only [Finset.mem_univ, ite_true] at hv
      rw [hl]
      exact le_const_mul_div hK1 (pow_nonneg hh0 3) hM0 hv
    · rw [hl]
      exact le_const_mul_div hK1 (pow_nonneg hh0 4) (by positivity) (hfam Finset.univ).2
    · rw [hl]
      exact le_const_mul_div hK1 hh0 (by positivity) (hsite x x).1
    · rw [hl]
      exact le_const_mul_div hK1 (Real.rpow_nonneg hh0 _) (by positivity) (hsite x x).2.1
    · rw [hl]
      exact le_const_mul_div hK1 (pow_nonneg hh0 3) hM0 (hfam ℬ).1
    · rw [hl]
      exact le_const_mul_div hK1 (pow_nonneg hh0 4) (by positivity) (hfam ℬ).2
    · have h2 : 0 ≤ (1 - t) * matOpNorm (twoRes (shiftedResolvent (input S v) S t z g)
          (shiftedResolvent (input S v) S t z g)ᴴ) := mul_nonneg (by linarith) (norm_nonneg _)
      exact le_trans (le_add_of_nonneg_right h2) hJn
    · rw [hl]
      exact hGn
  have hae := Dp.mem_of_subset hsub
  refine ⟨Dp.σ, Dp.gs, Dp.isStop, Dp.live, hT0, hTlt, ?_⟩
  filter_upwards [Dp.ae, hae] with ω h1 h2
  refine ⟨h1.1, h1.2.1, fun u hu => ?_⟩
  obtain ⟨huT, G, J, hB, hm⟩ := h2 u hu
  obtain ⟨S', z', m', T', ε', c', C'⟩ := D
  simp only at hDS hDz hDm hDT hDε hDc huT hB hm
  subst hDS hDz hDm hDT hDε
  exact ⟨huT, realPt_of_mem hDc (by linarith) hTlt huT hmE hB hm⟩

end QD.M6Relative
