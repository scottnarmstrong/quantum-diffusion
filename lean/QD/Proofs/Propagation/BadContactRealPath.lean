module

public import QD.Proofs.Propagation.BadContactReal
public import QD.Proofs.Propagation.BadStartReal
public import QD.Proofs.Propagation.RealClosed
public import QD.Lib.EnergyForm
public import QD.Lib.Walk
public import QD.Lib.M8TailShared

/-!
# Proposition 11.1, Step 3: `distFromWalk` past a contact time at a real energy

  at a real parameter `z = E` (`η = 0`, `|E| < 2`, `t < 1`). The Ward pair of the data
`(Im g, 𝒳(G, G^*))` (`ward_data_real`) and of the reference `(v_* 𝟙, K_t)` (`ward_ref_real`) come from `WardPairClaim`; the
walk facts (`ker (1 - S)` = constants, `QD.Lib.EnergyForm.walk_ker_iff`) from (C3) on a box. Then
`distOpp_eventually_lt_real` gives the upper semicontinuity of `distFromWalk` along any filter on which the time, the trace
field and the resolvent converge and the trace field solves the equation (`distFromWalk_eventually_lt_real`).
-/

@[expose] public section

open Filter Topology
open scoped Matrix ComplexConjugate NNReal ENNReal

namespace QD.Propagation

open QD.Lib.BranchRegularity

open QD.Lib.M8TailShared

variable {M : ℕ} {Λ : Finset (Fin 3 → ℤ)}

lemma walk_mulVec_one (c : Cond) : cplx (walkMatrix c Λ) *ᵥ (1 : Λ → ℂ) = 1 := by
  funext x
  simp only [Matrix.mulVec, dotProduct, cplx, Matrix.map_apply, Pi.one_apply, mul_one]
  exact_mod_cast QD.Lib.Walk.walkMatrix_row_sum (cf := c) x

/-- The Ward pair of the data at a real energy, `Δ = 0` (`WardPairClaim` with the solutions `g`, `ḡ`).
-/
lemma ward_data_real (hward : QD.WardPairClaim.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hΛ : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {E : ℝ}
    {g : Λ → ℂ} (hsol : SolvesShifted H (walkMatrix c Λ) s E g) :
    WardPair (walkMatrix c Λ) (1 - s) 0 (traceGap g fun x => conj (g x))
      (twoRes (shiftedResolvent H (walkMatrix c Λ) s E g) (shiftedResolvent H (walkMatrix c Λ) s E g)ᴴ) := by
  obtain ⟨hsolc, hGc⟩ := solves_conj hH hsol
  have hw := ((hward cstar hc0 hc1 Λ hΛ c hc hdeg s hs0 hs1).1 M hM H hH E E _ _ hsol hsolc).1
  have e0 : specGap (E : ℂ) (E : ℂ) = 0 := by rw [specGap, sub_self, zero_div]
  rw [hGc, e0] at hw
  exact hw

/-- The Ward pair of the reference at a real energy, `Δ = 0` (`WardPairClaim`, the reference clause).
-/
lemma ward_ref_real (hward : QD.WardPairClaim.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hΛ : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {E : ℝ} (hE : E ^ 2 < 4)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    WardPair (walkMatrix c Λ) (1 - s) 0 (fun _ => vStarPair (mscBoundary E) (conj (mscBoundary E)))
      (walkKernel (walkMatrix c Λ) s (mscBoundary E) (conj (mscBoundary E))) := by
  have hE1 : -2 < E := by nlinarith
  have hE2 : E < 2 := by nlinarith
  have h := (hward cstar hc0 hc1 Λ hΛ c hc hdeg s hs0 hs1.le).2 E E 0 hE1 hE2 hE1 hE2 le_rfl zero_le_one
  have e0 : specGap (⟨E, 0⟩ : ℂ) ⟨E, -0⟩ = 0 := by
    rw [neg_zero, specGap, sub_self, zero_div]
  simp only [lt_irrefl, ite_false, e0, norm_zero, zero_add] at h
  exact (h (by linarith only [hs1])).2.2.2

/-- **Upper semicontinuity of `distFromWalk` at a real energy**, along any filter on which the time, the trace field and
the resolvent converge, the trace field solving the equation. -/
theorem distFromWalk_eventually_lt_real (hward : QD.WardPairClaim.Stmt) {cstar : ℝ} (hc0 : 0 < cstar)
    (hc1 : cstar ≤ 1 / 12) (hΛ : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    (hM : 0 < M) (𝒢 : Finpartition Λ) {E : ℝ} (hE : E ^ 2 < 4) {α : Type*} {l : Filter α} {tk : α → ℝ} {t : ℝ}
    (ht : Tendsto tk l (𝓝 t)) (ht0 : 0 ≤ t) (ht1 : t < 1) (htk : ∀ᶠ k in l, 0 ≤ tk k)
    {Hk : α → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hHk : ∀ᶠ k in l, (Hk k).IsHermitian) (hH : H.IsHermitian) {gk : α → Λ → ℂ} {g : Λ → ℂ}
    (hg : Tendsto gk l (𝓝 g)) (hsolk : ∀ᶠ k in l, SolvesShifted (Hk k) (walkMatrix c Λ) (tk k) E (gk k))
    (hsol : SolvesShifted H (walkMatrix c Λ) t E g)
    (hG : Tendsto (fun k => shiftedResolvent (Hk k) (walkMatrix c Λ) (tk k) E (gk k)) l
      (𝓝 (shiftedResolvent H (walkMatrix c Λ) t E g))) {y : ℝ≥0∞}
    (hy : distFromWalk (walkMatrix c Λ) (cellAverage 𝒢) t E (conj (E : ℂ)) (mscOf E) (mscLowOf E) g
      (fun x => conj (g x)) (twoRes (shiftedResolvent H (walkMatrix c Λ) t E g)
        (shiftedResolvent H (walkMatrix c Λ) t E g)ᴴ) < y) :
    ∀ᶠ k in l, distFromWalk (walkMatrix c Λ) (cellAverage 𝒢) (tk k) E (conj (E : ℂ)) (mscOf E) (mscLowOf E) (gk k)
      (fun x => conj (gk k x)) (twoRes (shiftedResolvent (Hk k) (walkMatrix c Λ) (tk k) E (gk k))
        (shiftedResolvent (Hk k) (walkMatrix c Λ) (tk k) E (gk k))ᴴ) < y := by
  have hnn : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  have hz : (E : ℂ).im = 0 := Complex.ofReal_im E
  have hre : (E : ℂ).re = E := Complex.ofReal_re E
  obtain ⟨hconj, -, hm, hml, hΔ, hvS, -⟩ := real_values (Λ := Λ) hz (by rw [hre]; exact hE.le)
  rw [hre] at hm hml hvS
  have hKc := (continuousAt_walkKernel_opp (Λ := Λ) hnn hdeg hz hz le_rfl ht0 ht1.le
    fun _ => ⟨rfl, by rw [hre]; exact hE.le, ht1⟩).tendsto.comp ht
  rw [hm, hml] at hKc
  obtain ⟨B, hSB, hB, -, -⟩ := walk_facts (Λ := Λ) hnn hdeg
  have hL := (QD.Lib.Walk.walkMatrix_facts (Λ := Λ) hnn hdeg).choose_spec.2.2.2.2.1
  have hv0 : vStarPair (mscBoundary E) (conj (mscBoundary E)) ≠ 0 := by
    have h4 : 0 < Real.sqrt (4 - E ^ 2) := Real.sqrt_pos.2 (by linarith only [hE])
    rw [mscBoundary_im] at hvS
    exact norm_pos_iff.1 (lt_of_lt_of_le (by linarith only [h4]) hvS)
  have hτ : Tendsto (fun k => 1 - tk k) l (𝓝 (1 - t)) := tendsto_const_nhds.sub ht
  have hv : Tendsto (fun k => traceGap (gk k) fun x => conj (gk k x)) l (𝓝 (traceGap g fun x => conj (g x))) := by
    unfold traceGap
    refine tendsto_pi_nhds.2 fun x => ?_
    refine Tendsto.div_const (Tendsto.sub ((continuous_apply x).tendsto _ |>.comp hg) ?_) _
    exact (Complex.continuous_conj.tendsto _).comp ((continuous_apply x).tendsto _ |>.comp hg)
  have hX := ((continuous_twoRes_adj (Λ := Λ) (M := M)).tendsto _).comp hG
  have hlt : ∀ᶠ k in l, tk k < 1 := ht.eventually (gt_mem_nhds ht1)
  have hWk : ∀ᶠ k in l, WardPair (walkMatrix c Λ) (1 - tk k) 0 (traceGap (gk k) fun x => conj (gk k x))
      (twoRes (shiftedResolvent (Hk k) (walkMatrix c Λ) (tk k) E (gk k))
        (shiftedResolvent (Hk k) (walkMatrix c Λ) (tk k) E (gk k))ᴴ) := by
    filter_upwards [htk, hlt, hHk, hsolk] with k h0 h1 h2 h3
    exact ward_data_real hward hc0 hc1 hΛ hc hdeg hM h2 h0 h1.le h3
  have hWKk : ∀ᶠ k in l, WardPair (walkMatrix c Λ) (1 - tk k) 0
      (fun _ => vStarPair (mscBoundary E) (conj (mscBoundary E)))
      (walkKernel (walkMatrix c Λ) (tk k) (mscBoundary E) (conj (mscBoundary E))) := by
    filter_upwards [htk, hlt] with k h0 h1
    exact ward_ref_real hward hc0 hc1 hΛ hc hdeg hE h0 h1
  unfold distFromWalk at hy ⊢
  rw [hconj, hm, hml, hΔ] at hy ⊢
  exact distOpp_eventually_lt_real hSB hB hL (walk_mulVec_one c) (walk_symm c)
    (fun u hu => (QD.Lib.EnergyForm.walk_ker_iff hc0 hΛ hc hdeg u).1 hu) (cellAverage 𝒢)
    (QD.Lib.cellAverage_mulVec_one 𝒢) hv0 hτ (by linarith only [ht1]) hv hX hKc
    (ward_data_real hward hc0 hc1 hΛ hc hdeg hM hH ht0 ht1.le hsol)
    (ward_ref_real hward hc0 hc1 hΛ hc hdeg hE ht0 ht1) hWk hWKk hy

end QD.Propagation
