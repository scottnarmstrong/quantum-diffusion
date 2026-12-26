module

public import QD.Proofs.Propagation.BadContactRealPath
public import QD.Proofs.Propagation.BadContactRelErr
public import QD.Lib.M8TailShared

/-!
# Proposition 11.1: the conditions at a real energy just after a contact time (item C2, `η = 0`)

proof of Proposition 11.1 at a real parameter `z = E` (`|E| < 2`, `t < 1`). The four conditions `RealConds` of the
stop (the distance, the two inverses, the relative error) hold along any filter on which the time, the trace field and the
resolvent converge, the trace field solves the equation, and the distance and the relative error are strictly below `ε_d` at the
limit (`ev_realConds`). The relative error uses `relError_eventually_lt`: the transform `T⁰` is real (`transformT_real`:
`v = Im g`, `v_*` and the cell average are real), near the identity (`norm_realT_sub_one_le`, from the distance), and the
transfer kills `T⁰𝟙` by the Ward pair of the data (`transfer_kills_T`, `ward_data_real`).
-/

@[expose] public section

open Filter Topology
open scoped Matrix ComplexConjugate NNReal ENNReal Matrix.Norms.L2Operator

namespace QD.Propagation

open QD.Lib.DistOppLimit

open QD.Lib.BranchRegularity

open QD.Lib.M8TailShared

variable {M : ℕ} {Λ : Finset (Fin 3 → ℤ)}

/-- `(a - ā)/(2i)` is real. -/
lemma conj_im_div (a : ℂ) : conj ((a - conj a) / (2 * Complex.I)) = (a - conj a) / (2 * Complex.I) := by
  have e : (a - conj a) / (2 * Complex.I) = (a.im : ℂ) := by
    rw [Complex.sub_conj]
    push_cast
    field_simp
  rw [e, Complex.conj_ofReal]

lemma conj_cellAverage (𝒢 : Finpartition Λ) (x y : Λ) : conj (cellAverage 𝒢 x y) = cellAverage 𝒢 x y := by
  unfold cellAverage
  split_ifs <;> simp

/-- **The transform at `Δ = 0` with real data is real**: `Tᴴ = Tᵀ`. -/
lemma transformT_real {σ : Type*} [Fintype σ] [DecidableEq σ] {𝒬 : Matrix σ σ ℂ} (h𝒬 : ∀ x y, conj (𝒬 x y) = 𝒬 x y)
    (τ : ℝ) {vS : ℂ} (hvS : conj vS = vS) {v : σ → ℂ} (hv : ∀ x, conj (v x) = v x) :
    (transformT 𝒬 τ 0 vS v)ᴴ = (transformT 𝒬 τ 0 vS v)ᵀ := by
  ext i j
  rw [Matrix.conjTranspose_apply, Matrix.transpose_apply]
  have hq : conj ((τ : ℂ) / (0 + τ * vS)) = (τ : ℂ) / (0 + τ * vS) := by
    rw [map_div₀, map_add, map_mul, Complex.conj_ofReal, hvS, map_zero]
  unfold transformT
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_mul, Matrix.one_apply, smul_eq_mul]
  change conj _ = _
  rw [map_add, map_mul, map_mul, map_sub, hq, hv, hvS, h𝒬]
  split_ifs <;> simp

/-- **`T⁰` is near the identity** when the distance at a real energy is at most `ε_d ≤ Im m_sc(E + i0)/8`. -/
lemma norm_realT_sub_one_le {c : Cond} (𝒢 : Finpartition Λ) {εd t E : ℝ} (hεd : 0 ≤ εd) (hE : E ^ 2 < 4)
    (hεv : 8 * εd ≤ (mscBoundary E).im) (ht1 : t < 1) {g : Λ → ℂ} {X : Matrix Λ Λ ℂ}
    (hd : distFromWalk (walkMatrix c Λ) (cellAverage 𝒢) t E (conj (E : ℂ)) (mscOf E) (mscLowOf E) g
      (fun x => conj (g x)) X ≤ ENNReal.ofReal εd) :
    ‖realT (cellAverage 𝒢) t E g - 1‖ ≤ 1 / 8 ∧ vStarPair (mscBoundary E) (conj (mscBoundary E)) ≠ 0 ∧
      realT (cellAverage 𝒢) t E g = transformT (cellAverage 𝒢) (1 - t) 0
        (vStarPair (mscBoundary E) (conj (mscBoundary E))) (traceGap g fun x => conj (g x)) := by
  have hre : (E : ℂ).re = E := Complex.ofReal_re E
  obtain ⟨hconj, -, hm, hml, hΔ, hvS, -⟩ := real_values (Λ := Λ) (Complex.ofReal_im E) (by rw [hre]; exact hE.le)
  rw [hre] at hm hml hvS
  unfold distFromWalk at hd
  rw [hconj, hm, hml, hΔ] at hd
  have hD := (ofReal_le_of_distOpp_le hεd hd).1
  have h4 : 0 < Real.sqrt (4 - E ^ 2) := Real.sqrt_pos.2 (by linarith only [hE])
  rw [mscBoundary_im] at hvS hεv
  have hvpos : 0 < ‖vStarPair (mscBoundary E) (conj (mscBoundary E))‖ := by linarith only [h4, hvS]
  have hv0 := norm_pos_iff.1 hvpos
  have eT : realT (cellAverage 𝒢) t E g = transformT (cellAverage 𝒢) (1 - t) 0
      (vStarPair (mscBoundary E) (conj (mscBoundary E))) (traceGap g fun x => conj (g x)) := by
    unfold realT pairT
    rw [hΔ]
  refine ⟨?_, hv0, eT⟩
  rw [eT, transformT_sub_one _ (by linarith only [ht1]) hv0, norm_smul, norm_inv, inv_mul_le_iff₀ hvpos]
  rw [QD.Lib.Moment.matOpNorm_eq_norm] at hD
  linarith only [hD, hvS, hεv]

/-- **The conditions at a real energy hold eventually** where the distance and the relative error are strict at the limit. -/
theorem ev_realConds (hward : QD.WardPairClaim.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) (hΛ : IsBox Λ)
    {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M) (𝒢 : Finpartition Λ)
    {εd : ℝ} (hεd : 0 ≤ εd) {E : ℝ} (hE : E ^ 2 < 4) (hεv : 8 * εd ≤ (mscBoundary E).im)
    {α : Type*} {l : Filter α} {tk : α → ℝ} {t : ℝ} (ht : Tendsto tk l (𝓝 t)) (ht0 : 0 ≤ t) (ht1 : t < 1)
    (htk : ∀ᶠ k in l, 0 ≤ tk k) {Hk : α → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hHk : ∀ᶠ k in l, (Hk k).IsHermitian) (hH : H.IsHermitian) {gk : α → ℂ → Λ → ℂ} {g : ℂ → Λ → ℂ}
    (hg : Tendsto (fun k => gk k E) l (𝓝 (g E)))
    (hsolk : ∀ᶠ k in l, SolvesShifted (Hk k) (walkMatrix c Λ) (tk k) E (gk k E))
    (hsol : SolvesShifted H (walkMatrix c Λ) t E (g E))
    (hG : Tendsto (fun k => shiftedResolvent (Hk k) (walkMatrix c Λ) (tk k) E (gk k E)) l
      (𝓝 (shiftedResolvent H (walkMatrix c Λ) t E (g E))))
    (hR : RealConds (walkMatrix c Λ) (cellAverage 𝒢) εd εd t H g E)
    (hdlt : distFromWalk (walkMatrix c Λ) (cellAverage 𝒢) t E (conj (E : ℂ)) (mscOf E) (mscLowOf E) (g E)
      (fun x => conj (g E x)) (twoRes (shiftedResolvent H (walkMatrix c Λ) t E (g E))
        (shiftedResolvent H (walkMatrix c Λ) t E (g E))ᴴ) < ENNReal.ofReal εd)
    (hrlt : relError (walkMatrix c Λ) (1 - t) (realT (cellAverage 𝒢) t E (g E))
      (twoRes (shiftedResolvent H (walkMatrix c Λ) t E (g E)) (shiftedResolvent H (walkMatrix c Λ) t E (g E))ᴴ) <
        ENNReal.ofReal εd) :
    ∀ᶠ k in l, RealConds (walkMatrix c Λ) (cellAverage 𝒢) εd εd (tk k) (Hk k) (gk k) E := by
  have hnn : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  have hre : (E : ℂ).re = E := Complex.ofReal_re E
  obtain ⟨hd, hTu, hu, -⟩ := hR
  rw [hre] at hTu
  obtain ⟨hT1, hv0, eT⟩ := norm_realT_sub_one_le 𝒢 hεd hE hεv ht1 hd
  have hτ0 : 0 < 1 - t := by linarith only [ht1]
  have hτ : Tendsto (fun k => 1 - tk k) l (𝓝 (1 - t)) := tendsto_const_nhds.sub ht
  have hX := ((continuous_twoRes_adj (Λ := Λ) (M := M)).tendsto _).comp hG
  -- the transform converges
  have hre' : realT (cellAverage 𝒢) t E (g E) = transformT (cellAverage 𝒢) (1 - t) 0
      (vStarPair (mscBoundary E) (conj (mscBoundary E))) (traceGap (g E) fun x => conj (g E x)) := eT
  have eTk : ∀ k, realT (cellAverage 𝒢) (tk k) E (gk k E) = transformT (cellAverage 𝒢) (1 - tk k) 0
      (vStarPair (mscBoundary E) (conj (mscBoundary E))) (traceGap (gk k E) fun x => conj (gk k E x)) := fun k => by
    obtain ⟨-, -, -, -, hΔ, -, -⟩ := real_values (Λ := Λ) (Complex.ofReal_im E) (by rw [hre]; exact hE.le)
    unfold realT pairT
    rw [hΔ]
  have hv : Tendsto (fun k => traceGap (gk k E) fun x => conj (gk k E x)) l
      (𝓝 (traceGap (g E) fun x => conj (g E x))) := by
    unfold traceGap
    refine tendsto_pi_nhds.2 fun x => ?_
    refine Tendsto.div_const (Tendsto.sub ((continuous_apply x).tendsto _ |>.comp hg) ?_) _
    exact (Complex.continuous_conj.tendsto _).comp ((continuous_apply x).tendsto _ |>.comp hg)
  have hTk : Tendsto (fun k => realT (cellAverage 𝒢) (tk k) E (gk k E)) l
      (𝓝 (realT (cellAverage 𝒢) t E (g E))) := by
    simp only [eTk, hre']
    refine tendsto_transformT _ hτ ?_ hv
    rw [zero_add]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 hτ0.ne') hv0
  -- the inverse of the transfer converges
  have hUk : Tendsto (fun k => 1 + ((1 - tk k : ℝ) : ℂ) • (twoRes (shiftedResolvent (Hk k) (walkMatrix c Λ) (tk k) E
      (gk k E)) (shiftedResolvent (Hk k) (walkMatrix c Λ) (tk k) E (gk k E))ᴴ * (1 - cplx (walkMatrix c Λ)))) l
      (𝓝 (1 + ((1 - t : ℝ) : ℂ) • (twoRes (shiftedResolvent H (walkMatrix c Λ) t E (g E))
        (shiftedResolvent H (walkMatrix c Λ) t E (g E))ᴴ * (1 - cplx (walkMatrix c Λ))))) :=
    tendsto_const_nhds.add (((Complex.continuous_ofReal.tendsto _).comp hτ).smul (hX.mul tendsto_const_nhds))
  have huk := eventually_isUnit hUk hu
  -- the relative error
  have hL := (QD.Lib.Walk.walkMatrix_facts (Λ := Λ) hnn hdeg).choose_spec.2.2.2.2.1
  obtain ⟨B, hSB, hB, -, -⟩ := walk_facts (Λ := Λ) hnn hdeg
  have hKu := isUnit_refK_add (norm_cplx_le_one hSB hB) hT1 hτ0
  have hreal : (realT (cellAverage 𝒢) t E (g E))ᴴ = (realT (cellAverage 𝒢) t E (g E))ᵀ := by
    rw [hre']
    exact transformT_real (conj_cellAverage 𝒢) _ (conj_im_div _) fun x => conj_im_div _
  have hF := transfer_kills_T (walk_symm c) (cellAverage 𝒢) (QD.Lib.cellAverage_mulVec_one 𝒢) hτ0.ne' hv0
    (ward_data_real hward hc0 hc1 hΛ hc hdeg hM hH ht0 ht1.le hsol) hu
  rw [← hre'] at hF
  have hlt : ∀ᶠ k in l, tk k < 1 := ht.eventually (gt_mem_nhds ht1)
  have hFk : ∀ᶠ k in l, transfer (walkMatrix c Λ) (1 - tk k) (twoRes (shiftedResolvent (Hk k) (walkMatrix c Λ) (tk k) E
      (gk k E)) (shiftedResolvent (Hk k) (walkMatrix c Λ) (tk k) E (gk k E))ᴴ) *ᵥ
        (realT (cellAverage 𝒢) (tk k) E (gk k E) *ᵥ (1 : Λ → ℂ)) = 0 ∧
      (transfer (walkMatrix c Λ) (1 - tk k) (twoRes (shiftedResolvent (Hk k) (walkMatrix c Λ) (tk k) E (gk k E))
        (shiftedResolvent (Hk k) (walkMatrix c Λ) (tk k) E (gk k E))ᴴ))ᵀ *ᵥ
        (realT (cellAverage 𝒢) (tk k) E (gk k E) *ᵥ (1 : Λ → ℂ)) = 0 := by
    filter_upwards [htk, hlt, hHk, hsolk, huk] with k h0 h1 h2 h3 h4
    rw [eTk k]
    exact transfer_kills_T (walk_symm c) (cellAverage 𝒢) (QD.Lib.cellAverage_mulVec_one 𝒢)
      (by linarith only [h1]) hv0 (ward_data_real hward hc0 hc1 hΛ hc hdeg hM h2 h0 h1.le h3) h4
  have hrel := relError_eventually_lt hL (walk_mulVec_one c) (walk_symm c)
    (fun u hu => (QD.Lib.EnergyForm.walk_ker_iff hc0 hΛ hc hdeg u).1 hu) hτ hτ0 hTk hX hTu hreal hKu hu hF hFk hrlt
  -- the distance
  have hdist := distFromWalk_eventually_lt_real hward hc0 hc1 hΛ hc hdeg hM 𝒢 hE ht ht0 ht1 htk hHk hH hg hsolk hsol
    hG hdlt
  filter_upwards [hdist, eventually_isUnit hTk hTu, huk, hrel] with k a b d e
  exact ⟨a.le, b, d, e.le⟩

end QD.Propagation
