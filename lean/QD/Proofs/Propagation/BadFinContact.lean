module

public import QD.Proofs.Propagation.BadContactNear
public import QD.Proofs.Propagation.BadContactRealEv
public import QD.Proofs.Propagation.BadContactPath
public import QD.Proofs.Propagation.BadFinStop
public import QD.Proofs.Propagation.BadEvent

/-!
# Proposition 11.1, Step 3: the state stays in the set of the stop just after a contact time (item C3)

proof of Proposition 11.1 ("Consequently every inequality that could cause an exit is strict, and the bounds ...
together with continuity give the assertion through `s_fin`"). Along a continuous Hermitian path tracked up to a time
`t ∈ [s_J, s_fin)`, with the thresholds `ε_d = εDist ≤ ε₂ ≤ 3`, `R = J^{ν₀}`, `R' = J^{10⁻¹⁶}`, every condition of the common
stop is strict at `t` (`ClauseT*.lean`, `BadContactStrict.lean`) and continuous just after `t` (`BadContactNear.lean`,
`BadContactRealEv.lean`, `distFromWalk_eventually_lt`), so the state stays in the set of the stop on `[t, t + δ)`:
`contact_eventually_mem`. This is `hcontact` of `exitNN_eq_sF_of_contact`; with Step 2 (`step2_disp`, taken by its
statement) it gives `σ = s_fin` almost surely on the paths that start in the set of the stop (`sigma_eq_sF`). The stop's `ε₂`
is any `ε₂ ≤ 3` strictly above Step 1's bound `C_dist μ + C J^{-0.1}` (`clauseT_evol`), e.g. `min εStop (2C'(μ + J^{-0.1}))`.
-/

@[expose] public section

open Filter Topology
open scoped Matrix ComplexConjugate NNReal Matrix.Norms.L2Operator

namespace QD.Propagation

open QD.Lib.BranchRegularity QD.Lib.RegularStop

variable {M : ℕ} {Λ : Finset (Fin 3 → ℤ)} {c : Cond} {U : List ℂ} {η : ℝ} {n : ℕ}
  {J ν₀ ε₂ μ : ℝ} {𝒢 : Finpartition Λ} {qStar : ℕ} {Cd : ℝ} {further : List (ℕ × ℝ)} {δ M₁ : ℝ → ℝ}
  {sJ sF : ℝ≥0} {H : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}

/-- `h(s) ≤ n` up to `s_fin` (`1 - s + η ≥ n^{-2}`). -/
lemma heightLength_le_n {B : Base} (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) {s : ℝ} (hs : s ≤ sF) :
    heightLength (1 - s) η ≤ n := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast hst.one_le_n
  have hp : (0 : ℝ) < (n : ℝ) ^ (-2 : ℝ) := Real.rpow_pos_of_pos (by linarith only [hn]) _
  have hF := hst.timeF
  have hlow : (n : ℝ) ^ (-2 : ℝ) ≤ 1 - s + η := by
    rcases hst.params with ⟨h0, -⟩ | ⟨hη, ⟨hlen, η', hn', -, hU, -⟩, hU'⟩
    · simp only [M7.finalTime, h0, ↓reduceIte] at hF
      rw [h0]
      linarith only [hF, hs]
    · simp only [M7.finalTime, hη.ne', ↓reduceIte] at hF
      obtain ⟨z, hz⟩ : ∃ z, z ∈ U := List.exists_mem_of_length_pos (by omega)
      have e : η' = η := by rw [← hU z hz, hU' z hz]
      rw [e] at hn'
      linarith only [hF, hs, hn']
  rw [heightLength]
  calc (1 - s + η) ^ (-(1 / 2 : ℝ)) ≤ ((n : ℝ) ^ (-2 : ℝ)) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hp hlow (by norm_num)
    _ = n := by
        rw [← Real.rpow_mul (by linarith only [hn])]
        norm_num

/-- The time facts just after `t`: `t ≤ u < s_fin`. -/
lemma ev_time {t : ℝ≥0} (htF : t < sF) : ∀ᶠ u in 𝓝[≥] t, t ≤ u ∧ u < sF :=
  (show ∀ᶠ u in 𝓝[≥] t, t ≤ u from self_mem_nhdsWithin).and (nhdsWithin_le_nhds (gt_mem_nhds htF))

/-- Step 1's bound `C_dist μ + C J^{-0.1}` is nonnegative. -/
lemma eps_nonneg (hy : Hyps) {B : Base} (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) (hμ0 : 0 ≤ μ) :
    0 ≤ cDist hy B * μ + cBig hy B qStar Cd ν₀ * J ^ (-0.1 : ℝ) :=
  add_nonneg (mul_nonneg (cDist_pos hy B).le hμ0)
    (mul_nonneg (cBig_pos hy B qStar Cd ν₀).le (Real.rpow_nonneg (by linarith only [hst.two_le]) _))

/-- **The branch, the bounds of Definition 8.9, the displacement errors and (8.10) just after a contact time.** -/
theorem contact_core [Nonempty Λ] (hy : Hyps) (hward : QD.WardPairClaim.Stmt) {B : Base}
    (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) (hM : 0 < M) {q₀ : ℕ}
    (hI : initAt (walkMatrix c Λ) B.Cpr ν₀ B.Cemp q₀ J μ 𝒢 η U (H sJ)) (hJ : jZero hy B qStar Cd q₀ further ν₀ ≤ J)
    (hμ0 : 0 ≤ μ) (hdε : cDist hy B * μ + cBig hy B qStar Cd ν₀ * J ^ (-0.1 : ℝ) < ε₂) (hε₃ : ε₂ ≤ 3)
    (hsmall : J ^ (-2 : ℝ) * (bulkC B)⁻¹ + ε₂ ≤ 1 / 2) (hH : Continuous H) (hHerm : ∀ u, (H u).IsHermitian)
    {t : ℝ≥0} (ht : sJ ≤ t) (htF : t < sF)
    (hT : Tracked c U η n J (J ^ ν₀) (J ^ (10 ^ (-16 : ℝ) : ℝ)) ε₂ (εDist hy B qStar Cd) μ 𝒢 qStar Cd further δ M₁ sJ t
      sF H) {z : ℂ} (hz : z ∈ U) :
    ∀ᶠ u : ℝ≥0 in 𝓝[≥] t,
      M4.IsStabilityBranch (H u) (walkMatrix c Λ) u z (branchOf (walkMatrix c Λ) (H u) u z) ∧
      M4.EvolutionCore (walkMatrix c Λ) u η (mscOf z) n (J ^ ν₀) ε₂ (resOf (walkMatrix c Λ) (H u) u z)
        (branchOf (walkMatrix c Λ) (H u) u z) ∧
      M4.MomentHyp (walkMatrix c Λ) u η (mscOf z) (resOf (walkMatrix c Λ) (H u) u z) ∧
      ∀ i : Fin 3, displacementError (1 - u) η i (twoRes (resOf (walkMatrix c Λ) (H u) u z)
        (resOf (walkMatrix c Λ) (H u) u z)ᴴ) (walkKernel (walkMatrix c Λ) u (mscOf z) (mscLowOf z)) ≤ 1 := by
  have hnn : ∀ x j, 0 ≤ c x j := fun x j => B.hc0.le.trans (hst.hc x j)
  have hε : 0 ≤ ε₂ := (eps_nonneg hy hst hμ0).trans hdε.le
  have hTF : t ≤ sF := htF.le
  obtain ⟨hg, hG, hbr⟩ := contact_tendsto hy hst hM hε hsmall hH hHerm ht htF (hT.1 t ht le_rfl) hz
  have hcoe := tendsto_coe_nhdsGE t
  have hpos : 0 < 1 - (t : ℝ) + η := hst.pos_of_le (NNReal.coe_le_coe.2 hTF)
  have ht0 : (0 : ℝ) ≤ t := t.2
  have ht1 : (t : ℝ) ≤ 1 := (NNReal.coe_le_coe.2 hTF).trans hst.sF_le_one
  have hre := hst.re_abs_le z hz
  have hlam : 1 / 2 < ‖(mscBoundary z.re * mscBoundary z.re)⁻¹ - 1 / 2‖ := by
    linarith only [half_add_bulkC_le hre, bulkC_pos B]
  obtain ⟨hK₁, hK₂⟩ := continuousAt_walkKernels (Λ := Λ) hnn hst.hdeg hst.eta_nonneg (sq_lt_four_of_abs_le hre).le hlam
    ht0 ht1 fun h0 => (NNReal.coe_lt_coe.2 htF).trans_le (hst.sF_lt_one h0).le |>.trans_le le_rfl
  rw [← mscOf_eq (hst.im_eq z hz)] at hK₁ hK₂
  obtain ⟨k1, k2, k3⟩ := clauseT_evol hy hward hst hM hI hTF hT (εDist_le_contR0 hy B qStar Cd)
    (cont_small hy B qStar Cd q₀ further ν₀ hJ hst) le_rfl hμ0 hdε hε₃ ht le_rfl hz
  have hn : ∀ᶠ u : ℝ≥0 in 𝓝[≥] t, heightLength (1 - (u : ℝ)) η ≤ n :=
    (ev_time htF).mono fun u hu => heightLength_le_n hst (NNReal.coe_le_coe.2 hu.2.le)
  have hev := ev_evolutionCore hcoe hpos hG hg hK₁ hK₂ hn
    (fun x y => clauseT_block hy hst hM hI hTF hT ht le_rfl hz x y)
    (fun x => clauseT_im hy hst hM hI hJ hTF hT ht le_rfl hz x) k3 k2 k1
  have hd := ev_disp hcoe hpos hG hK₂ fun i => by
    have := hT.2.2.1 t ht le_rfl z hz i
    simp only [mscLowOf_eq_conj] at this
    linarith only [this]
  filter_upwards [hbr, hev, hd, ev_time htF] with u a b d e
  have hu : 0 < 1 - (u : ℝ) + η := hst.pos_of_le (NNReal.coe_le_coe.2 e.2.le)
  refine ⟨a, b, momentHyp_of_disp hu d, fun i => ?_⟩
  rw [mscLowOf_eq_conj]
  exact d i

/-- **The basic bounds and the block change just after a contact time.** -/
theorem contact_basic [Nonempty Λ] (hy : Hyps) {B : Base} (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) (hM : 0 < M)
    {q₀ : ℕ} (hJ : jZero hy B qStar Cd q₀ further ν₀ ≤ J) (hε : 0 ≤ ε₂)
    (hsmall : J ^ (-2 : ℝ) * (bulkC B)⁻¹ + ε₂ ≤ 1 / 2) (hH : Continuous H) (hHerm : ∀ u, (H u).IsHermitian)
    {t : ℝ≥0} (ht : sJ ≤ t) (htF : t < sF)
    (hT : Tracked c U η n J (J ^ ν₀) (J ^ (10 ^ (-16 : ℝ) : ℝ)) ε₂ (εDist hy B qStar Cd) μ 𝒢 qStar Cd further δ M₁ sJ t
      sF H) {z : ℂ} (hz : z ∈ U) :
    ∀ᶠ u : ℝ≥0 in 𝓝[≥] t,
      M4.BasicBounds n J (J ^ ν₀) (heightLength (1 - (u : ℝ)) η) (resOf (walkMatrix c Λ) (H sJ) sJ z)
        (resOf (walkMatrix c Λ) (H u) u z) ∧
      M4.BasicBounds n J (J ^ (10 ^ (-16 : ℝ) : ℝ)) (heightLength (1 - (u : ℝ)) η) (resOf (walkMatrix c Λ) (H sJ) sJ z)
        (resOf (walkMatrix c Λ) (H u) u z) ∧
      M7.BlockChangeBound (J ^ (-(1 / 4 : ℝ))) (resOf (walkMatrix c Λ) (H sJ) sJ z) (resOf (walkMatrix c Λ) (H u) u z) := by
  have hTF : t ≤ sF := htF.le
  obtain ⟨-, hG, -⟩ := contact_tendsto hy hst hM hε hsmall hH hHerm ht htF (hT.1 t ht le_rfl) hz
  obtain ⟨-, -, g, g₀, eg, eg₀, -, -, hQ⟩ := mem_stopSet_branchOf hy hst hM hTF (hT.1 t ht le_rfl)
  have hb := hQ.1 z hz
  have hb' := hQ.2.1 z hz
  rw [eg z hz, eg₀ z hz] at hb hb'
  have hL : ∀ᶠ u : ℝ≥0 in 𝓝[≥] t, J / 2 ≤ heightLength (1 - (u : ℝ)) η :=
    (ev_time htF).mono fun u hu => (half_le_heightLength_sJ hst).trans
      (QD.Lib.DoublingScales.heightLength_le (NNReal.coe_le_coe.2 (ht.trans hu.1))
        (hst.pos_of_le (NNReal.coe_le_coe.2 hu.2.le)))
  have hd := fun x => contactT_diag hy hst hM hJ hTF hT ht le_rfl hz x
  exact (ev_basic hG hb hL fun x => (hd x).2).and ((ev_basic hG hb' hL fun x => (hd x).1).and
    (ev_blockChange hG fun x y => contactT_blockChange hy hst hM hJ hTF hT ht le_rfl hz x y))

/-- **The conditions at a real energy just after a contact time** (`η = 0`, `U = [E]`). -/
theorem contact_real [Nonempty Λ] (hy : Hyps) (hward : QD.WardPairClaim.Stmt) {B : Base}
    (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) (hM : 0 < M) {q₀ : ℕ}
    (hI : initAt (walkMatrix c Λ) B.Cpr ν₀ B.Cemp q₀ J μ 𝒢 η U (H sJ)) (hJ : jZero hy B qStar Cd q₀ further ν₀ ≤ J)
    (hμ0 : 0 ≤ μ) (hμ : μ ≤ mu0 hy B qStar Cd) (hε : 0 ≤ ε₂)
    (hsmall : J ^ (-2 : ℝ) * (bulkC B)⁻¹ + ε₂ ≤ 1 / 2) (hH : Continuous H) (hHerm : ∀ u, (H u).IsHermitian)
    {t : ℝ≥0} (ht : sJ ≤ t) (htF : t < sF)
    (hT : Tracked c U η n J (J ^ ν₀) (J ^ (10 ^ (-16 : ℝ) : ℝ)) ε₂ (εDist hy B qStar Cd) μ 𝒢 qStar Cd further δ M₁ sJ t
      sF H) (h0 : η = 0) {E : ℝ} (hUE : U = [(E : ℂ)]) :
    ∀ᶠ u : ℝ≥0 in 𝓝[≥] t,
      RealConds (walkMatrix c Λ) (cellAverage 𝒢) (εDist hy B qStar Cd) (εDist hy B qStar Cd) u (H u)
        (fun z => branchOf (walkMatrix c Λ) (H u) u z) E ∧
      ∀ Q ∈ 𝒢.parts,
        √(boxMean Q (fun x => ‖(branchOf (walkMatrix c Λ) (H u) u E x).im - (mscBoundary (E : ℂ).re).im‖ ^ 2)) ≤
          εDist hy B qStar Cd ∧
        rmsDeviation Q (branchOf (walkMatrix c Λ) (H u) u E) (mscBoundary (E : ℂ).re) ≤ εDist hy B qStar Cd := by
  have hE : (E : ℂ) ∈ U := by rw [hUE]; exact List.mem_singleton_self _
  have hTF : t ≤ sF := htF.le
  obtain ⟨hg, hG, hbr⟩ := contact_tendsto hy hst hM hε hsmall hH hHerm ht htF (hT.1 t ht le_rfl) hE
  obtain ⟨-, -, g, g₀, eg, -, hcore, -, hQ⟩ := mem_stopSet_branchOf hy hst hM hTF (hT.1 t ht le_rfl)
  have hR := hQ.2.2.2.2.2.2.1 h0 _ hE
  unfold RealConds at hR
  rw [eg _ hE] at hR
  have hbt : ∀ z ∈ U, M4.IsStabilityBranch (H t) (walkMatrix c Λ) t z (branchOf (walkMatrix c Λ) (H t) t z) :=
    fun z hz => eg z hz ▸ (hcore z hz).1
  have hdlt := (clauseT_dist hy hward hst hM hI hTF hT (εDist_le_contR0 hy B qStar Cd)
    (cont_small hy B qStar Cd q₀ further ν₀ hJ hst) le_rfl hJ hμ0 hμ t ht le_rfl _ hbt _ hE _ hE).1
  have hrlt := clauseT_relErr hy hward hst hM hI hTF hT le_rfl hJ hμ0 hμ t ht le_rfl h0 E hUE
  have hreE := hst.re_abs_le _ hE
  rw [Complex.ofReal_re] at hreE
  have ht1 : (t : ℝ) < 1 := (NNReal.coe_lt_coe.2 htF).trans (hst.sF_lt_one h0)
  have hreal := ev_realConds hward B.hc0 B.hc1 hst.isBox hst.hc hst.hdeg hM 𝒢 (εDist_pos hy B qStar Cd).le
    (sq_lt_four_of_abs_le hreE) (eight_mul_εDist_le qStar Cd hreE) (tendsto_coe_nhdsGE t) t.2 ht1
    (Eventually.of_forall fun u => u.2) (Hk := H) (Eventually.of_forall hHerm) (hHerm t)
    (gk := fun (u : ℝ≥0) z => branchOf (walkMatrix c Λ) (H u) u z) (g := fun z => branchOf (walkMatrix c Λ) (H t) t z)
    hg (hbr.mono fun u hu => solves_of_branch hu) (solves_of_branch (hbt _ hE)) hG hR hdlt hrlt
  have hcell := fun Q (hQ : Q ∈ 𝒢.parts) => ev_cells hg Q (mscBoundary (E : ℂ).re)
    (clauseT_rms hy hst hM hI hJ hμ hTF hT ht le_rfl h0 hE hQ).1 (clauseT_rms hy hst hM hI hJ hμ hTF hT ht le_rfl h0 hE hQ).2
  filter_upwards [hreal, (eventually_all_finset 𝒢.parts).2 hcell] with u a b
  exact ⟨a, b⟩

/-- **The distances just after a contact time**, for two parameters. -/
theorem contact_pair [Nonempty Λ] (hy : Hyps) (hward : QD.WardPairClaim.Stmt) {B : Base}
    (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) (hM : 0 < M) {q₀ : ℕ}
    (hI : initAt (walkMatrix c Λ) B.Cpr ν₀ B.Cemp q₀ J μ 𝒢 η U (H sJ)) (hJ : jZero hy B qStar Cd q₀ further ν₀ ≤ J)
    (hμ0 : 0 ≤ μ) (hμ : μ ≤ mu0 hy B qStar Cd) (hε : 0 ≤ ε₂)
    (hsmall : J ^ (-2 : ℝ) * (bulkC B)⁻¹ + ε₂ ≤ 1 / 2) (hH : Continuous H) (hHerm : ∀ u, (H u).IsHermitian)
    {t : ℝ≥0} (ht : sJ ≤ t) (htF : t < sF)
    (hT : Tracked c U η n J (J ^ ν₀) (J ^ (10 ^ (-16 : ℝ) : ℝ)) ε₂ (εDist hy B qStar Cd) μ 𝒢 qStar Cd further δ M₁ sJ t
      sF H) {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ U) (hz₂ : z₂ ∈ U) :
    ∀ᶠ u : ℝ≥0 in 𝓝[≥] t,
      distFromWalk (walkMatrix c Λ) (cellAverage 𝒢) u z₁ (conj z₂) (mscOf z₁) (mscLowOf z₂)
          (branchOf (walkMatrix c Λ) (H u) u z₁) (fun x => conj (branchOf (walkMatrix c Λ) (H u) u z₂ x))
          (twoRes (resOf (walkMatrix c Λ) (H u) u z₁) (resOf (walkMatrix c Λ) (H u) u z₂)ᴴ) ≤
        ENNReal.ofReal (εDist hy B qStar Cd) ∧
      distSame (1 - u) η (twoRes (resOf (walkMatrix c Λ) (H u) u z₁) (resOf (walkMatrix c Λ) (H u) u z₂))
          (walkKernel (walkMatrix c Λ) u (mscOf z₁) (mscOf z₂)) ≤ εDist hy B qStar Cd := by
  have hnn : ∀ x j, 0 ≤ c x j := fun x j => B.hc0.le.trans (hst.hc x j)
  have hTF : t ≤ sF := htF.le
  obtain ⟨hg₁, hG₁, hbr₁⟩ := contact_tendsto hy hst hM hε hsmall hH hHerm ht htF (hT.1 t ht le_rfl) hz₁
  obtain ⟨hg₂, hG₂, -⟩ := contact_tendsto hy hst hM hε hsmall hH hHerm ht htF (hT.1 t ht le_rfl) hz₂
  obtain ⟨-, -, g, -, eg, -, hcore, -, -⟩ := mem_stopSet_branchOf hy hst hM hTF (hT.1 t ht le_rfl)
  have hbt : ∀ z ∈ U, M4.IsStabilityBranch (H t) (walkMatrix c Λ) t z (branchOf (walkMatrix c Λ) (H t) t z) :=
    fun z hz => eg z hz ▸ (hcore z hz).1
  obtain ⟨hdo, hds⟩ := clauseT_dist hy hward hst hM hI hTF hT (εDist_le_contR0 hy B qStar Cd)
    (cont_small hy B qStar Cd q₀ further ν₀ hJ hst) le_rfl hJ hμ0 hμ t ht le_rfl _ hbt z₁ hz₁ z₂ hz₂
  have hcoe := tendsto_coe_nhdsGE t
  have ht1 : (t : ℝ) ≤ 1 := (NNReal.coe_le_coe.2 hTF).trans hst.sF_le_one
  have hXX := ((continuous_twoRes₂ (Λ := Λ) (M := M)).tendsto _).comp (hG₁.prodMk_nhds hG₂)
  rcases hst.params with ⟨h0, E, hUE⟩ | ⟨hη, -, -⟩
  · rw [hUE, List.mem_singleton] at hz₁ hz₂
    subst hz₁ hz₂
    have hE : (E : ℂ) ∈ U := by rw [hUE]; exact List.mem_singleton_self _
    have hreE := hst.re_abs_le _ hE
    have hlam : 1 / 2 < ‖(mscBoundary (E : ℂ).re * mscBoundary (E : ℂ).re)⁻¹ - 1 / 2‖ := by
      linarith only [half_add_bulkC_le hreE, bulkC_pos B]
    have ht1' : (t : ℝ) < 1 := (NNReal.coe_lt_coe.2 htF).trans (hst.sF_lt_one h0)
    obtain ⟨hK, -⟩ := continuousAt_walkKernels (Λ := Λ) hnn hst.hdeg hst.eta_nonneg (sq_lt_four_of_abs_le hreE).le
      hlam t.2 ht1 fun _ => ht1'
    rw [← mscOf_eq (hst.im_eq _ hE)] at hK
    rw [Complex.ofReal_re] at hreE
    have hG' : Tendsto (fun u : ℝ≥0 => shiftedResolvent (H u) (walkMatrix c Λ) u E
        (branchOf (walkMatrix c Λ) (H u) u E)) (𝓝[≥] t)
        (𝓝 (shiftedResolvent (H t) (walkMatrix c Λ) t E (branchOf (walkMatrix c Λ) (H t) t E))) := hG₁
    have hd := distFromWalk_eventually_lt_real hward B.hc0 B.hc1 hst.isBox hst.hc hst.hdeg hM 𝒢
      (sq_lt_four_of_abs_le hreE) hcoe t.2 ht1' (Eventually.of_forall fun u => u.2) (Hk := H)
      (Eventually.of_forall hHerm) (hHerm t) (gk := fun u : ℝ≥0 => branchOf (walkMatrix c Λ) (H u) u E) hg₁
      (hbr₁.mono fun u hu => solves_of_branch hu) (solves_of_branch (hbt _ hE)) hG' hdo
    have hs := ev_distSame (Xk := fun u : ℝ≥0 => twoRes (resOf (walkMatrix c Λ) (H u) u E)
      (resOf (walkMatrix c Λ) (H u) u E)) hcoe hXX hK hds
    filter_upwards [hd, hs] with u a b
    exact ⟨a.le, b⟩
  · have p₁ : 0 < z₁.im := by rw [hst.im_eq z₁ hz₁]; exact hη
    have p₂ : 0 < z₂.im := by rw [hst.im_eq z₂ hz₂]; exact hη
    have hd := distFromWalk_eventually_lt hnn hst.hdeg (cellAverage 𝒢) (hst.im_eq z₁ hz₁) (hst.im_eq z₂ hz₂) hη hcoe
      t.2 ht1 hg₁ hg₂ hG₁ hG₂ hdo
    have hs := ev_distSame (Xk := fun u : ℝ≥0 => twoRes (resOf (walkMatrix c Λ) (H u) u z₁)
      (resOf (walkMatrix c Λ) (H u) u z₂)) hcoe hXX (continuousAt_walkKernel_upper hnn hst.hdeg p₁ p₂ t.2 ht1) hds
    filter_upwards [hd, hs] with u a b
    exact ⟨a.le, b⟩

/-- **The state stays in the set of the common stop just after a contact time** (`hcontact` of
`exitNN_eq_sF_of_contact`): along a continuous Hermitian path tracked up to `t ∈ [s_J, s_fin)`, with `ε_d = εDist ≤ ε₂ ≤ 3`. -/
theorem contact_eventually_mem [Nonempty Λ] (hy : Hyps) (hward : QD.WardPairClaim.Stmt) {B : Base}
    (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) (hM : 0 < M) {q₀ : ℕ}
    (hI : initAt (walkMatrix c Λ) B.Cpr ν₀ B.Cemp q₀ J μ 𝒢 η U (H sJ)) (hJ : jZero hy B qStar Cd q₀ further ν₀ ≤ J)
    (hμ0 : 0 ≤ μ) (hμ : μ ≤ mu0 hy B qStar Cd)
    (hdε : cDist hy B * μ + cBig hy B qStar Cd ν₀ * J ^ (-0.1 : ℝ) < ε₂) (hε₃ : ε₂ ≤ 3)
    (hsmall : J ^ (-2 : ℝ) * (bulkC B)⁻¹ + ε₂ ≤ 1 / 2) (hH : Continuous H) (hHerm : ∀ u, (H u).IsHermitian)
    {t : ℝ≥0} (ht : sJ ≤ t) (htF : t < sF)
    (hT : Tracked c U η n J (J ^ ν₀) (J ^ (10 ^ (-16 : ℝ) : ℝ)) ε₂ (εDist hy B qStar Cd) μ 𝒢 qStar Cd further δ M₁ sJ t
      sF H) :
    ∀ᶠ u in 𝓝[≥] t, pathState sJ u H ∈
      stopSet (M := M) c U η n J (J ^ ν₀) (J ^ (10 ^ (-16 : ℝ) : ℝ)) ε₂ (εDist hy B qStar Cd) sJ sF 𝒢 := by
  have hε : 0 ≤ ε₂ := (eps_nonneg hy hst hμ0).trans hdε.le
  obtain ⟨-, hHJ, -, g₀, -, eg₀, -, hcore₀, -⟩ := mem_stopSet_branchOf hy hst hM htF.le (hT.1 t ht le_rfl)
  have hcore₀' : CoreAt (walkMatrix c Λ) U η n (J ^ ν₀) ε₂ sJ (H sJ)
      fun z => branchOf (walkMatrix c Λ) (H sJ) sJ z := fun z hz => by
    have h := hcore₀ z hz
    rw [eg₀ z hz] at h
    exact h
  have h1 := (eventually_all_finite U.finite_toSet).2 fun z hz =>
    contact_core hy hward hst hM hI hJ hμ0 hdε hε₃ hsmall hH hHerm ht htF hT hz
  have h2 := (eventually_all_finite U.finite_toSet).2 fun z hz =>
    contact_basic hy hst hM hJ hε hsmall hH hHerm ht htF hT hz
  have h3 := (eventually_all_finite U.finite_toSet).2 fun z₁ hz₁ => (eventually_all_finite U.finite_toSet).2
    fun z₂ hz₂ => contact_pair hy hward hst hM hI hJ hμ0 hμ hε hsmall hH hHerm ht htF hT hz₁ hz₂
  have h4 : ∀ᶠ u : ℝ≥0 in 𝓝[≥] t, η = 0 → ∀ z ∈ U,
      RealConds (walkMatrix c Λ) (cellAverage 𝒢) (εDist hy B qStar Cd) (εDist hy B qStar Cd) u (H u)
        (fun z => branchOf (walkMatrix c Λ) (H u) u z) z ∧
      ∀ Q ∈ 𝒢.parts,
        √(boxMean Q (fun x => ‖(branchOf (walkMatrix c Λ) (H u) u z x).im - (mscBoundary z.re).im‖ ^ 2)) ≤
          εDist hy B qStar Cd ∧
        rmsDeviation Q (branchOf (walkMatrix c Λ) (H u) u z) (mscBoundary z.re) ≤ εDist hy B qStar Cd := by
    by_cases h0 : η = 0
    · obtain ⟨E, hUE⟩ : ∃ E : ℝ, U = [(E : ℂ)] := (hst.params.resolve_right fun h => h.1.ne' h0).2
      filter_upwards [contact_real hy hward hst hM hI hJ hμ0 hμ hε hsmall hH hHerm ht htF hT h0 hUE] with u hu _ z hz
      rw [hUE, List.mem_singleton] at hz
      subst hz
      exact hu
    · exact Eventually.of_forall fun u h => absurd h h0
  have hHt : Tendsto H (𝓝[≥] t) (𝓝 (H t)) := (hH.tendsto t).mono_left nhdsWithin_le_nhds
  have h5 := ev_pathNorm hHt (contactT_pathNorm hst hT ht le_rfl).1
    (contactT_pathNorm hst hT ht le_rfl).2
  filter_upwards [ev_time htF, h1, h2, h3, h4, h5] with u hu a b d e f
  simp only [stopSet, region, Set.mem_ofPred_eq, pathState]
  exact ⟨NNReal.coe_le_coe.2 (ht.trans hu.1), NNReal.coe_le_coe.2 hu.2.le, hHerm u, hHJ,
    fun z => branchOf (walkMatrix c Λ) (H u) u z, fun z => branchOf (walkMatrix c Λ) (H sJ) sJ z,
    fun z hz => ⟨(a z hz).1, (a z hz).2.1⟩, hcore₀', fun z hz => (b z hz).1, fun z hz => (b z hz).2.1, f.2,
    fun z hz => (a z hz).2.2.1, fun z₁ hz₁ z₂ hz₂ => (d z₁ hz₁ z₂ hz₂).1, fun z₁ hz₁ z₂ hz₂ => (d z₁ hz₁ z₂ hz₂).2,
    fun h0 z hz => (e h0 z hz).1, fun h0 z hz => (e h0 z hz).2, f, fun z hz => (b z hz).2.2,
    fun z hz => (a z hz).2.2.2⟩

/-- **`σ = s_fin` (Step 3)**, almost surely on the paths that start in the set of the stop, from Step 2 (`step2_disp`, taken
here by its statement `hS2`) and the remaining tracked estimates up to the stop (`hTr`, given Step 2's conclusion): the
contact step is `contact_eventually_mem`, then `exitNN_eq_sF_of_contact`. The stop is at `ε_d = εDist` and an `ε₂ ≤ 3`
strictly above Step 1's bound (`hdε`; e.g. `ε₂ = min εStop (2C'(μ + J^{-0.1}))`, `C' ≥ cDist + cBig`). -/
theorem sigma_eq_sF [Nonempty Λ] (hy : Hyps) (hward : QD.WardPairClaim.Stmt) {B : Base}
    (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) (hM : 0 < M) {q₀ : ℕ} (hJ : jZero hy B qStar Cd q₀ further ν₀ ≤ J)
    (hμ0 : 0 ≤ μ) (hμ : μ ≤ mu0 hy B qStar Cd)
    (hdε : cDist hy B * μ + cBig hy B qStar Cd ν₀ * J ^ (-0.1 : ℝ) < ε₂) (hε₃ : ε₂ ≤ 3)
    (hsmall : J ^ (-2 : ℝ) * (bulkC B)⁻¹ + ε₂ ≤ 1 / 2) (hs : sJ ≤ sF)
    (hF : IsClosed (stopSet (M := M) c U η n J (J ^ ν₀) (J ^ (10 ^ (-16 : ℝ) : ℝ)) ε₂ (εDist hy B qStar Cd) sJ sF 𝒢))
    {Ω : Type} {mΩ : MeasurableSpace Ω} {P : MeasureTheory.Measure Ω} {H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hcont : ∀ ω, Continuous fun t => H' t ω) (hHerm : ∀ t ω, (H' t ω).IsHermitian) {N : Set Ω} {σ : Ω → ℝ≥0}
    {Y : ℕ → ℂ → Fin 3 → ℝ≥0 → Ω → Matrix Λ Λ ℂ}
    (hσN : ∀ ω, ω ∉ N →
      state sJ H' sJ ω ∈ stopSet (M := M) c U η n J (J ^ ν₀) (J ^ (10 ^ (-16 : ℝ) : ℝ)) ε₂ (εDist hy B qStar Cd) sJ sF 𝒢 →
      σ ω = exitNN sJ sF (stateFrom sJ H')
        (stopSet (M := M) c U η n J (J ^ ν₀) (J ^ (10 ^ (-16 : ℝ) : ℝ)) ε₂ (εDist hy B qStar Cd) sJ sF 𝒢) ω)
    (hS2 : ∀ᵐ ω ∂P, ω ∉ N →
      state sJ H' sJ ω ∈ stopSet (M := M) c U η n J (J ^ ν₀) (J ^ (10 ^ (-16 : ℝ) : ℝ)) ε₂ (εDist hy B qStar Cd) sJ sF 𝒢 →
      FCGood c U η J 𝒢 sJ sF H' σ Y ω →
      (∀ z ∈ U, ∀ i : Fin 3, displacementError (1 - sJ) η i
        (twoRes (resOf (walkMatrix c Λ) (H' sJ ω) sJ z) (resOf (walkMatrix c Λ) (H' sJ ω) sJ z)ᴴ)
        (walkKernel (walkMatrix c Λ) sJ (mscOf z) (mscLowOf z)) ≤ 1 / 4) →
      (∀ t : ℝ≥0, sJ ≤ t → t ≤ σ ω → ∀ z ∈ U, ∀ i : Fin 3, displacementError (1 - t) η i
        (twoRes (resOf (walkMatrix c Λ) (H' t ω) t z) (resOf (walkMatrix c Λ) (H' t ω) t z)ᴴ)
        (walkKernel (walkMatrix c Λ) t (mscOf z) (mscLowOf z)) < 1 / 2) ∧
      (∀ ε : ℝ, 0 < ε → μ ≤ deltaFn hy B qStar Cd ε → mOneFn hy B qStar Cd ε ≤ M → ∀ t : ℝ≥0, sJ ≤ t → t ≤ σ ω →
        J ^ (40 : ℝ) ≤ heightLength (1 - t) η → ∀ z ∈ U, ∀ i : Fin 3, displacementError (1 - t) η i
          (twoRes (resOf (walkMatrix c Λ) (H' t ω) t z) (resOf (walkMatrix c Λ) (H' t ω) t z)ᴴ)
          (walkKernel (walkMatrix c Λ) t (mscOf z) (mscLowOf z)) ≤ ε)) :
    ∀ᵐ ω ∂P, ω ∉ N → initAt (walkMatrix c Λ) B.Cpr ν₀ B.Cemp q₀ J μ 𝒢 η U (H' sJ ω) →
      state sJ H' sJ ω ∈ stopSet (M := M) c U η n J (J ^ ν₀) (J ^ (10 ^ (-16 : ℝ) : ℝ)) ε₂ (εDist hy B qStar Cd) sJ sF 𝒢 →
      FCGood c U η J 𝒢 sJ sF H' σ Y ω →
      (∀ z ∈ U, ∀ i : Fin 3, displacementError (1 - sJ) η i
        (twoRes (resOf (walkMatrix c Λ) (H' sJ ω) sJ z) (resOf (walkMatrix c Λ) (H' sJ ω) sJ z)ᴴ)
        (walkKernel (walkMatrix c Λ) sJ (mscOf z) (mscLowOf z)) ≤ 1 / 4) →
      (((∀ t : ℝ≥0, sJ ≤ t → t ≤ σ ω → ∀ z ∈ U, ∀ i : Fin 3, displacementError (1 - t) η i
        (twoRes (resOf (walkMatrix c Λ) (H' t ω) t z) (resOf (walkMatrix c Λ) (H' t ω) t z)ᴴ)
        (walkKernel (walkMatrix c Λ) t (mscOf z) (mscLowOf z)) < 1 / 2) ∧
      (∀ ε : ℝ, 0 < ε → μ ≤ deltaFn hy B qStar Cd ε → mOneFn hy B qStar Cd ε ≤ M → ∀ t : ℝ≥0, sJ ≤ t → t ≤ σ ω →
        J ^ (40 : ℝ) ≤ heightLength (1 - t) η → ∀ z ∈ U, ∀ i : Fin 3, displacementError (1 - t) η i
          (twoRes (resOf (walkMatrix c Λ) (H' t ω) t z) (resOf (walkMatrix c Λ) (H' t ω) t z)ᴴ)
          (walkKernel (walkMatrix c Λ) t (mscOf z) (mscLowOf z)) ≤ ε)) →
        Tracked c U η n J (J ^ ν₀) (J ^ (10 ^ (-16 : ℝ) : ℝ)) ε₂ (εDist hy B qStar Cd) μ 𝒢 qStar Cd further
          (deltaFn hy B qStar Cd) (mOneFn hy B qStar Cd) sJ (σ ω) sF fun t => H' t ω) →
      σ ω = sF := by
  filter_upwards [hS2] with ω h2 hω hI hstart hgood hd0 hTr
  have hT := hTr (h2 hω hstart hgood hd0)
  have e := hσN ω hω hstart
  rw [e] at hT ⊢
  exact exitNN_eq_sF_of_contact hs hF (hcont ω) hstart hT fun t ht htF hTt =>
    contact_eventually_mem hy hward hst hM hI hJ hμ0 hμ hdε hε₃ hsmall (hcont ω) (fun u => hHerm u ω) ht htF hTt

end QD.Propagation
