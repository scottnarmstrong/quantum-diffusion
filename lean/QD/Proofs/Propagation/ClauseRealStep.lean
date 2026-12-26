module

public import QD.Proofs.Propagation.ClauseReal
public import QD.Proofs.Propagation.ClauseNonneg
public import QD.Proofs.Propagation.ClauseChain
public import QD.Lib.RealTransform
public import QD.Lib.M8TailShared

/-!
# Proposition 11.1, Step 1: one step at a real parameter

  at a real parameter (`η = 0`, `U = [E]`), along a tracked path. The data at a time `t` are the
real conjugate pair `v_t = Im g_t(E) > 0`, `X_t = 𝒳(G_t, G_t^*) ≥ 0` (`QD.Propagation.real_data`), with the conditions of the stop
`ε ≤ ε_d`, `‖T - 1‖ ≤ ε_d/v_*` (`QD.Propagation.real_small`), so that `ε + ‖T - 1‖ ≤ c₀` for every radius `c₀` of §5. Over a step
`a ≤ b` inside a doubling interval, Proposition 5.9 (E) gives that the continuation exists, has a transfer and does not increase
`ε`; Proposition 11.5 (b) bounds `‖[𝒞]‖ + ‖[T]‖ + ‖[𝓕]‖` between the data at `b` and the continuation of the data at `a`. Then:
* Corollary 5.12 with one step: `ε_b ≤ ε_a + C δ_b`;
* the transform `T = 1 + diag(v/v_* - 𝟙)𝒬` does not depend on `τ`, so `‖T_b - 1‖ ≤ ‖T_a - 1‖ + δ_b`;
* Lemma 5.14 at `b` for the data at `b` and the continuation of the data at `a` (real and nonnegative by
  `QD.Propagation.continuation_real_nonneg`, with the Ward identity by `M1ContinuationClaim`), continued to a later `s`, with the
  composition rule (5.21): the differences at `s` are at most `(C + 1)δ_b`.
-/

@[expose] public section

open scoped Matrix ComplexConjugate NNReal ENNReal

namespace QD.Propagation

open QD.Lib.RealTEq

open QD.Lib.M8TailShared

variable {B : Base} {c : Cond} {Λ : Finset (Fin 3 → ℤ)} {n M : ℕ} {J ν₀ η : ℝ} {U : List ℂ} {𝒢 : Finpartition Λ}
  {sJ sF T : ℝ≥0} {R' ε₂ εd μ : ℝ} {qStar : ℕ} {Cd : ℝ} {further : List (ℕ × ℝ)} {δ M₁ : ℝ → ℝ}
  {H : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}

/-- The trace difference `v_t = Im g_t(E)` at a real energy, at a real time. -/
noncomputable def vReal (c : Cond) (H : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (E t : ℝ) : Λ → ℝ :=
  fun x => (branchOf (walkMatrix c Λ) (H t.toNNReal) t.toNNReal E x).im

/-- The real pair `X_t = 𝒳(G_t, G_t^*)` at a real energy, at a real time. -/
noncomputable def xReal (c : Cond) (H : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (E t : ℝ) : Matrix Λ Λ ℝ :=
  realX (resOf (walkMatrix c Λ) (H t.toNNReal) t.toNNReal E)

/-- At a real energy `v_* = v_*(E)`. -/
lemma vStar_real (E : ℝ) : vStarPair (mscOf (E : ℂ)) (mscLowOf (E : ℂ)) = ((vStarReal E : ℝ) : ℂ) := by
  have hmo : mscOf (E : ℂ) = mscBoundary E := by simp [mscOf]
  have hml : mscLowOf (E : ℂ) = conj (mscBoundary E) := by simp [mscLowOf]
  rw [hmo, hml, vStarPair, sub_conj_div]
  rfl

/-- The differences of `QD.M7.realDataDiff` satisfy the triangle inequality. -/
lemma realDataDiff_triangle (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (τ : ℝ) (vs : ℂ) (v : Λ → ℂ) (X : Matrix Λ Λ ℂ)
    (v' : Λ → ℂ) (X' : Matrix Λ Λ ℂ) (v'' : Λ → ℂ) (X'' : Matrix Λ Λ ℂ) :
    M7.realDataDiff S 𝒬 τ vs v X v'' X'' ≤ M7.realDataDiff S 𝒬 τ vs v X v' X' + M7.realDataDiff S 𝒬 τ vs v' X' v'' X'' := by
  unfold M7.realDataDiff
  set C₁ := comparisonC (transformT 𝒬 τ 0 vs v) (transfer S τ X)
  set C₂ := comparisonC (transformT 𝒬 τ 0 vs v') (transfer S τ X')
  set C₃ := comparisonC (transformT 𝒬 τ 0 vs v'') (transfer S τ X'')
  set T₁ := transformT 𝒬 τ 0 vs v
  set T₂ := transformT 𝒬 τ 0 vs v'
  set T₃ := transformT 𝒬 τ 0 vs v''
  set F₁ := transfer S τ X
  set F₂ := transfer S τ X'
  set F₃ := transfer S τ X''
  have e1 : relNorm (energyForm S τ 0) (C₁ - C₃) ≤
      relNorm (energyForm S τ 0) (C₁ - C₂) + relNorm (energyForm S τ 0) (C₂ - C₃) := by
    rw [show C₁ - C₃ = (C₁ - C₂) + (C₂ - C₃) by abel]
    exact QD.Lib.RelNorm.relNorm_add_le _ _ _
  have e2 : ENNReal.ofReal (matOpNorm (T₁ - T₃)) ≤
      ENNReal.ofReal (matOpNorm (T₁ - T₂)) + ENNReal.ofReal (matOpNorm (T₂ - T₃)) := by
    rw [show T₁ - T₃ = (T₁ - T₂) + (T₂ - T₃) by abel]
    exact (ENNReal.ofReal_le_ofReal (matOpNorm_add_le' _ _)).trans ENNReal.ofReal_add_le
  have e3 : ENNReal.ofReal (matOpNorm (F₁ - F₃)) ≤
      ENNReal.ofReal (matOpNorm (F₁ - F₂)) + ENNReal.ofReal (matOpNorm (F₂ - F₃)) := by
    rw [show F₁ - F₃ = (F₁ - F₂) + (F₂ - F₃) by abel]
    exact (ENNReal.ofReal_le_ofReal (matOpNorm_add_le' _ _)).trans ENNReal.ofReal_add_le
  calc _ ≤ _ := add_le_add (add_le_add e1 e2) e3
    _ = _ := by ring

/-- The smallness `ε + ‖T - 1‖ ≤ c₀` from the conditions of the stop. -/
lemma good_of_small {hy : Hyps} {qStar : ℕ} {Cd εd v c₀ : ℝ} (h0 : 0 ≤ εd) (hεd : εd ≤ εDist hy B qStar Cd)
    (hv : bulkC B ≤ v) (hc : cSmall hy B ≤ c₀) {r : ℝ≥0∞} {t : ℝ} (hr : r ≤ ENNReal.ofReal εd) (ht : t ≤ εd / v) :
    r + ENNReal.ofReal t ≤ ENNReal.ofReal c₀ := by
  have hb := bulkC_pos B
  have hs := εDist_add_div_le h0 hεd hv
  have hp := cSmall_pos hy B
  calc r + ENNReal.ofReal t ≤ ENNReal.ofReal εd + ENNReal.ofReal (εd / v) := add_le_add hr (ENNReal.ofReal_le_ofReal ht)
    _ = ENNReal.ofReal (εd + εd / v) := (ENNReal.ofReal_add h0 (div_nonneg h0 (hb.le.trans hv))).symm
    _ ≤ ENNReal.ofReal c₀ := ENNReal.ofReal_le_ofReal (by linarith only [hs, hc, hp])

/-- `0 ≤ ε_d` along a tracked path. -/
lemma tracked_εd_nonneg (hy : Hyps) (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) (hM : 0 < M)
    (hTF : T ≤ sF) (hT : Tracked c U η n J (J ^ ν₀) R' ε₂ εd μ 𝒢 qStar Cd further δ M₁ sJ T sF H) {z : ℂ} (hz : z ∈ U) (hJT : sJ ≤ T) :
    0 ≤ εd := by
  obtain ⟨-, -, g, _, -, -, -, -, hQ⟩ := mem_stopSet_branchOf hy hst hM (hJT.trans hTF) (hT.1 sJ le_rfl hJT)
  have hd := hQ.2.2.2.2.2.1 z hz z hz
  have hpos := hst.pos_of_le (NNReal.coe_le_coe.2 (hJT.trans hTF))
  exact le_trans (mul_nonneg (by linarith) (norm_nonneg _)) hd

/-- `-2 < E < 2` and `v_*(E) ≥ C_bulk` at a real parameter. -/
lemma real_energy (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) {E : ℝ} (hU : U = [(E : ℂ)]) :
    -2 < E ∧ E < 2 ∧ bulkC B ≤ vStarReal E ∧ E ∈ Set.Icc B.a B.b := by
  have hE : (E : ℂ) ∈ U := by rw [hU]; exact List.mem_singleton_self _
  have hEabs : |E| ≤ max |B.a| |B.b| := by simpa using hst.re_abs_le _ hE
  have hA := Standing.max_abs_lt_two (B := B)
  refine ⟨by linarith [neg_abs_le E], by linarith [le_abs_self E], bulkC_le_vStar hEabs, by simpa using hst.re _ hE⟩

/-- **The data at a real time** `t ∈ [s_J, s_fin]`. -/
theorem real_at (hy : Hyps) (hward : QD.WardPairClaim.Stmt) (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) (hM : 0 < M)
    (hTF : T ≤ sF) (hT : Tracked c U η n J (J ^ ν₀) R' ε₂ εd μ 𝒢 qStar Cd further δ M₁ sJ T sF H) (h0 : η = 0) {E : ℝ}
    (hU : U = [(E : ℂ)]) (hεd : 0 ≤ εd) {t : ℝ} (h1 : (sJ : ℝ) ≤ t) (h2 : t ≤ T) :
    (∀ x, 0 < vReal c H E t x) ∧ (∀ x y, 0 ≤ xReal c H E t x y) ∧
      WardPair (walkMatrix c Λ) (1 - t) 0 (fun x => (vReal c H E t x : ℂ)) (cplx (xReal c H E t)) ∧
      IsUnit (1 + ((1 - t : ℝ) : ℂ) • (cplx (xReal c H E t) * (1 - cplx (walkMatrix c Λ)))) ∧
      relError (walkMatrix c Λ) (1 - t) (transformT (cellAverage 𝒢) (1 - t) 0 ((vStarReal E : ℝ) : ℂ)
        (fun x => (vReal c H E t x : ℂ))) (cplx (xReal c H E t)) ≤ ENNReal.ofReal εd ∧
      matOpNorm (transformT (cellAverage 𝒢) (1 - t) 0 ((vStarReal E : ℝ) : ℂ) (fun x => (vReal c H E t x : ℂ)) - 1) ≤
        εd / vStarReal E := by
  have ht0 : 0 ≤ t := (NNReal.coe_nonneg sJ).trans h1
  obtain ⟨t, rfl⟩ : ∃ u : ℝ≥0, (u : ℝ) = t := ⟨t.toNNReal, Real.coe_toNNReal t (ht0)⟩
  have h1' : sJ ≤ t := NNReal.coe_le_coe.1 h1
  have h2' : t ≤ T := NNReal.coe_le_coe.1 h2
  obtain ⟨hv, hw⟩ := real_data hy hward hst hM hTF hT hU h1' h2'
  obtain ⟨-, hu, hrel, hTn⟩ := real_small hy hst hM hTF hT h0 hU h1' h2' hεd
  simp only [vReal, xReal, Real.toNNReal_coe]
  exact ⟨hv, fun x y => realX_nonneg _ x y, hw, hu, hrel, hTn⟩

/-- **One step of Proposition 11.5** at a real parameter, inside the `k`th doubling interval. -/
theorem real_step (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF)
    (hTF : T ≤ sF) (hT : Tracked c U η n J (J ^ ν₀) R' ε₂ εd μ 𝒢 qStar Cd further δ M₁ sJ T sF H) (h0 : η = 0) {E : ℝ}
    (hU : U = [(E : ℂ)]) {k : ℕ} {a b : ℝ} (hJa : (sJ : ℝ) ≤ a) (hka : dTime η (heightLength (1 - (sJ : ℝ)) η) k ≤ a)
    (hab : a ≤ b) (hbk : b ≤ dTime η (heightLength (1 - (sJ : ℝ)) η) (k + 1)) (hbF : b ≤ T) :
    IsUnit (1 - ((b - a : ℝ) : ℂ) • (cplx (xReal c H E a) * cplx (walkMatrix c Λ))) ∧
      M7.realDataDiff (walkMatrix c Λ) (cellAverage 𝒢) (1 - b) ((vStarReal E : ℝ) : ℂ) (fun x => (vReal c H E b x : ℂ))
          (cplx (xReal c H E b)) (fun x => (vReal c H E a x : ℂ))
          (continuation (walkMatrix c Λ) (b - a) (cplx (xReal c H E a))) ≤
        ENNReal.ofReal (((2 : ℝ) ^ k * heightLength (1 - (sJ : ℝ)) η) ^ (-(0.2 : ℝ))) := by
  have hF : 0 < 1 - (sF : ℝ) + η := hst.pos_of_le le_rfl
  have hJT : sJ ≤ T := NNReal.coe_le_coe.1 (hJa.trans (hab.trans hbF))
  obtain ⟨hstp, hh, ha0⟩ := tracked_step rfl hT hF hJT hTF hka hab hbk hbF
  obtain ⟨a, rfl⟩ : ∃ u : ℝ≥0, (u : ℝ) = a := ⟨a.toNNReal, Real.coe_toNNReal a (ha0)⟩
  obtain ⟨b, rfl⟩ : ∃ u : ℝ≥0, (u : ℝ) = b := ⟨b.toNNReal, Real.coe_toNNReal b ((NNReal.coe_nonneg a).trans hab)⟩
  simp only [Real.toNNReal_coe] at hstp hh
  have hE : (E : ℂ) ∈ U := by rw [hU]; exact List.mem_singleton_self _
  obtain ⟨hUo, -, -, -, hre⟩ := hstp.2 E hE E hE
  obtain ⟨-, -, hd⟩ := hre h0
  dsimp only at hUo hd
  simp only [← cplx_realX, traceGap_conj, vStar_real, hh] at hUo hd
  simp only [vReal, xReal, Real.toNNReal_coe]
  exact ⟨hUo, hd⟩

/-- **Proposition 5.9 (E) over a step**: the continuation exists, has a transfer and does not increase `ε`. -/
theorem real_E (hy : Hyps) (hward : QD.WardPairClaim.Stmt) (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) (hM : 0 < M)
    (hTF : T ≤ sF) (hT : Tracked c U η n J (J ^ ν₀) R' ε₂ εd μ 𝒢 qStar Cd further δ M₁ sJ T sF H) (h0 : η = 0) {E : ℝ}
    (hU : U = [(E : ℂ)]) (hεd : 0 ≤ εd) (hεd1 : εd ≤ 1) {a b : ℝ} (h1 : (sJ : ℝ) ≤ a) (hab : a ≤ b) (h2 : b ≤ T) :
    IsUnit (1 - ((b - a : ℝ) : ℂ) • (cplx (xReal c H E a) * cplx (walkMatrix c Λ))) ∧
      IsUnit (1 + ((1 - b : ℝ) : ℂ) • (continuation (walkMatrix c Λ) (b - a) (cplx (xReal c H E a)) *
        (1 - cplx (walkMatrix c Λ)))) ∧
      relError (walkMatrix c Λ) (1 - b) (transformT (cellAverage 𝒢) (1 - b) 0 ((vStarReal E : ℝ) : ℂ)
          (fun x => (vReal c H E a x : ℂ))) (continuation (walkMatrix c Λ) (b - a) (cplx (xReal c H E a))) ≤
        ENNReal.ofReal εd := by
  obtain ⟨hv, hX, hw, hu, hrel, -⟩ := real_at hy hward hst hM hTF hT h0 hU hεd h1 (hab.trans h2)
  obtain ⟨hE1, hE2, -⟩ := real_energy hst hU
  have hb1 : b < 1 := (h2.trans (NNReal.coe_le_coe.2 hTF)).trans_lt (hst.sF_lt_one h0)
  have ha0 : 0 ≤ a := (NNReal.coe_nonneg sJ).trans h1
  obtain ⟨u1, u2, -, -, hr⟩ := hy.cont.2 B.cstar B.hc0 B.hc1 Λ hst.isBox c hst.hc hst.hdeg 𝒢 E hE1 hE2 a b ha0 hab hb1
    (vReal c H E a) (xReal c H E a) hv hX hw hu (hrel.trans (ENNReal.ofReal_le_one.2 hεd1))
  exact ⟨u1, u2, hr.trans hrel⟩

end QD.Propagation
