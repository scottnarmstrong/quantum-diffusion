module

public import QD.Proofs.FContinuation.OkPair
public import QD.Lib.BranchRegularity.ClosedTests
public import QD.Lib.BranchRegularity.ClosedBounds
public import QD.Defs.M4.Tests
public import QD.Lib.BranchMeasurable

/-!
# Proposition 11.5: the conditions at one parameter are closed

Source: ("let `σ ≤ s_ex` be a common stop up to which the distances ... and at a real parameter the
relative error and the cell root mean square of `Im g - Im msc 𝟙`, are at most `ε₂`"), Definition 8.10.
On a doubling interval, with the tests read with the final time `s_b` (`QD.FContinuation.doublingStart_closed`), the conditions
at one parameter `z = E + iη` — the branch at the start and at `t`, (8.3), (8.4), the conditions of the evolution,
the tests and at `η = 0` the relative error and the cell root mean squares — read on the trace fields selected on the branch,
pass to limits (`okZ_of_tendsto`). At `η = 0` the inverses in the relative error stay invertible at the limit by the first two
terms of the distance of the conjugate pair and `τ ≤ J^{-2}` (proof of Lemma 11.3): `QD.FContinuation.isUnit_one_add_transfer`.
-/

@[expose] public section

open Filter Topology
open scoped Matrix ComplexConjugate ENNReal

namespace QD.FContinuation

open QD.Lib.BranchRegularity QD.Lib.VStarConj

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The conditions at one parameter `z` at time `t`, for the input `H` and the start input `H₀` (at `s_J`), read on the trace
fields selected on the branch; the tests are read with the final time `s_b`. -/
def okZ (c : Cond) (n : ℕ) (J R ε₂ η : ℝ) (𝒢 : Finpartition Λ) (sJ sb : ℝ) (qStar : ℕ) (Cd : ℝ)
    (further : List (ℕ × ℝ)) (t : ℝ) (z : ℂ) (H H₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  (∃ g, M4.IsStabilityBranch H₀ (walkMatrix c Λ) sJ z g) ∧
    M4.EvolutionCore (walkMatrix c Λ) sJ η (mscF z) n R ε₂ (selR c sJ z H₀) (selF c sJ z H₀) ∧
    (∃ g, M4.IsStabilityBranch H (walkMatrix c Λ) t z g) ∧
    M4.BasicBounds n J R (heightLength (1 - t) η) (selR c sJ z H₀) (selR c t z H) ∧ M4.OffDiagonalBound R H ∧
    M4.EvolutionCore (walkMatrix c Λ) t η (mscF z) n R ε₂ (selR c t z H) (selF c t z H) ∧
    M4.ContinuationTests 1 (walkMatrix c Λ) (selF c sJ z H₀) (selR c sJ z H₀) (selR c t z H) n J η t sJ sb qStar Cd
      further ∧
    (η = 0 →
      relError (walkMatrix c Λ) (1 - t) (realT (cellAverage 𝒢) t z.re (selF c t z H))
        (twoRes (selR c t z H) (selR c t z H)ᴴ) ≤ ENNReal.ofReal ε₂ ∧
      ∀ Q ∈ 𝒢.parts, √(boxMean Q (fun x => ‖(selF c t z H x).im - (mscBoundary z.re).im‖ ^ 2)) ≤ ε₂)

/-- The selected data converge (`tendsto_branchSel` in the notation of this file). -/
theorem sel_tendsto (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    {E η δ ε₂ R : ℝ} (hR : 0 < R) (hη : 0 ≤ η) (hE : E ^ 2 ≤ 4) (hδ : 0 < δ)
    (hlam : 1 / 2 + δ ≤ ‖(mscBoundary E * mscBoundary E)⁻¹ - 1 / 2‖) (hε : 2 * ε₂ < δ) {n : ℕ} {q : ℕ → ℝ} {t : ℝ}
    (hq : Tendsto q atTop (𝓝 t)) (hq01 : ∀ k, 0 ≤ q k ∧ q k ≤ 1) (ht1 : η = 0 → t < 1)
    {Hn : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : Tendsto Hn atTop (𝓝 H))
    (hHerm : H.IsHermitian) (hbr : ∀ k, ∃ g, M4.IsStabilityBranch (Hn k) (walkMatrix c Λ) (q k) ⟨E, η⟩ g)
    (hev : ∀ k, M4.EvolutionCore (walkMatrix c Λ) (q k) η (mscF ⟨E, η⟩) n R ε₂ (selR c (q k) ⟨E, η⟩ (Hn k))
      (selF c (q k) ⟨E, η⟩ (Hn k))) :
    (∃ g, M4.IsStabilityBranch H (walkMatrix c Λ) t ⟨E, η⟩ g) ∧
      Tendsto (fun k => selF c (q k) ⟨E, η⟩ (Hn k)) atTop (𝓝 (selF c t ⟨E, η⟩ H)) ∧
      Tendsto (fun k => selR c (q k) ⟨E, η⟩ (Hn k)) atTop (𝓝 (selR c t ⟨E, η⟩ H)) :=
  tendsto_branchSel hstab hc0 hc1 hbox hc hdeg hM hR hη hE hδ hlam hε (fun h0 => by subst h0; exact mscF_zero E)
    hq hq01 ht1 hH hHerm hbr hev

/-- `Im g` read as the trace gap of the conjugate pair converges with `g`. -/
lemma tendsto_traceGap_conj {gk : ℕ → Λ → ℂ} {g : Λ → ℂ} (hg : Tendsto gk atTop (𝓝 g)) :
    Tendsto (fun k => traceGap (gk k) fun x => conj (gk k x)) atTop (𝓝 (traceGap g fun x => conj (g x))) := by
  unfold traceGap
  exact tendsto_pi_nhds.2 fun x => ((tendsto_pi_nhds.1 hg x).sub
    ((Complex.continuous_conj.tendsto _).comp (tendsto_pi_nhds.1 hg x))).div_const _

/-- The cell root mean square of `Im g - c` passes to limits. -/
lemma rms_le_of_tendsto (Q : Finset (Fin 3 → ℤ)) (a ε : ℝ) {gk : ℕ → Λ → ℂ} {g : Λ → ℂ}
    (hg : Tendsto gk atTop (𝓝 g)) (h : ∀ k, √(boxMean Q (fun x => ‖(gk k x).im - a‖ ^ 2)) ≤ ε) :
    √(boxMean Q (fun x => ‖(g x).im - a‖ ^ 2)) ≤ ε := by
  unfold boxMean at h ⊢
  have hgx : ∀ x, Tendsto (fun k => (gk k x).im) atTop (𝓝 (g x).im) := fun x =>
    (Complex.continuous_im.tendsto _).comp (tendsto_pi_nhds.1 hg x)
  refine le_of_tendsto' ((Real.continuous_sqrt.tendsto _).comp ((tendsto_finsetSum _ fun x _ =>
    (((hgx x).sub tendsto_const_nhds).norm.pow 2)).div_const _)) h

/-- At a real parameter the transform `T⁰` is the transform at `Δ = 0` of the conjugate pair. -/
lemma realT_eq (𝒬 : Matrix Λ Λ ℂ) (s E : ℝ) (g : Λ → ℂ) :
    realT 𝒬 s E g = transformT 𝒬 (1 - s) 0 (vStarPair (mscBoundary E) (conj (mscBoundary E)))
      (traceGap g fun x => conj (g x)) := by
  simp only [realT, pairT, specGap, sub_self, zero_div]

lemma conj_mk_zero (E : ℝ) : conj (⟨E, 0⟩ : ℂ) = ⟨E, 0⟩ := Complex.conj_eq_iff_im.2 rfl

/-- **At a real parameter the relative error and the cell root mean squares are closed.** The distance of the conjugate pair
at the limit (`okPair` at `(z, z)`) makes `T⁰`, `1 - S + τ(T⁰)ᵗT⁰` and `1 + τX(1 - S)` invertible there. -/
theorem real_of_tendsto {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (𝒢 : Finpartition Λ)
    {E ε₂ : ℝ} (hE : E ^ 2 < 4) (hε : 0 < ε₂) (h3 : 3 * ε₂ < (mscBoundary E).im) {tk : ℕ → ℝ} {t : ℝ}
    (ht : Tendsto tk atTop (𝓝 t)) (ht0 : 0 ≤ t) (ht1 : t < 1) (hsmall : ε₂ + 2 * (1 - t) < 1)
    {Hk : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hg : Tendsto (fun k => selF c (tk k) ⟨E, 0⟩ (Hk k)) atTop (𝓝 (selF c t ⟨E, 0⟩ H)))
    (hG : Tendsto (fun k => selR c (tk k) ⟨E, 0⟩ (Hk k)) atTop (𝓝 (selR c t ⟨E, 0⟩ H)))
    (hpair : okPair c (cellAverage 𝒢) 0 ε₂ t ⟨E, 0⟩ ⟨E, 0⟩ H)
    (h : ∀ k, relError (walkMatrix c Λ) (1 - tk k) (realT (cellAverage 𝒢) (tk k) E (selF c (tk k) ⟨E, 0⟩ (Hk k)))
        (twoRes (selR c (tk k) ⟨E, 0⟩ (Hk k)) (selR c (tk k) ⟨E, 0⟩ (Hk k))ᴴ) ≤ ENNReal.ofReal ε₂ ∧
      ∀ Q ∈ 𝒢.parts, √(boxMean Q (fun x => ‖(selF c (tk k) ⟨E, 0⟩ (Hk k) x).im - (mscBoundary E).im‖ ^ 2)) ≤ ε₂) :
    relError (walkMatrix c Λ) (1 - t) (realT (cellAverage 𝒢) t E (selF c t ⟨E, 0⟩ H))
        (twoRes (selR c t ⟨E, 0⟩ H) (selR c t ⟨E, 0⟩ H)ᴴ) ≤ ENNReal.ofReal ε₂ ∧
      ∀ Q ∈ 𝒢.parts, √(boxMean Q (fun x => ‖(selF c t ⟨E, 0⟩ H x).im - (mscBoundary E).im‖ ^ 2)) ≤ ε₂ := by
  set S := walkMatrix c Λ
  set 𝒬 := cellAverage 𝒢
  set m := mscBoundary E
  set g := selF c t ⟨E, 0⟩ H
  set X := twoRes (selR c t ⟨E, 0⟩ H) (selR c t ⟨E, 0⟩ H)ᴴ
  have hτ : 0 < 1 - t := by linarith
  have hm1 : ‖m‖ = 1 := norm_mscBoundary hE.le
  have hmim : 0 < m.im := by linarith
  have hv : vStarPair m (conj m) = ((m.im : ℝ) : ℂ) := vStarPair_conj m
  have hvn : ‖vStarPair m (conj m)‖ = m.im := by rw [hv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hmim]
  have hv0 : vStarPair m (conj m) ≠ 0 := by rw [← norm_pos_iff, hvn]; exact hmim
  -- the two first terms of the distance of the conjugate pair at the limit
  have hd := hpair.1
  rw [mscF_zero, mscLowF_zero, conj_mk_zero] at hd
  unfold distFromWalk at hd
  obtain ⟨hD, hXK⟩ := distOpp_parts hε.le hτ.le hd
  have hgap : specGap (⟨E, 0⟩ : ℂ) ⟨E, 0⟩ = 0 := by simp [specGap]
  rw [hgap, norm_zero, add_zero] at hXK
  have hK : walkKernel S t m (conj m) = ((1 : ℂ) • (1 : Matrix Λ Λ ℂ) - (t : ℂ) • cplx S)⁻¹ := by
    have e : walkLambda m (conj m) = 1 := by
      rw [walkLambda, Complex.mul_conj, Complex.normSq_eq_norm_sq, hm1]
      simp
    rw [walkKernel, e]
  rw [hK, matOpNorm_eq_norm] at hXK
  -- the transform at the limit is near the identity
  have hd3 : ε₂ / m.im < 1 / 3 := by
    rw [div_lt_iff₀ hmim]
    linarith
  have hTn := transformT_zero_near (𝒬 := 𝒬) hτ hv0 (v := traceGap g fun x => conj (g x)) (d := ε₂ / m.im)
    (by rw [hvn, div_mul_cancel₀ _ hmim.ne']; exact hD)
  have hTu := QD.Lib.PropagationShared.isUnit_of_norm_sub_one_le hTn (by linarith)
  have hKu := isUnit_refK_add hTu (isUnit_one_sub_add_formP hc hdeg hτ hTn hd3)
  have hFu := isUnit_one_add_transfer hc hdeg ht0 ht1 hXK hsmall
  -- the limits
  have hτk : Tendsto (fun k => 1 - tk k) atTop (𝓝 (1 - t)) := tendsto_const_nhds.sub ht
  have hT : Tendsto (fun k => transformT 𝒬 (1 - tk k) 0 (vStarPair m (conj m))
      (traceGap (selF c (tk k) ⟨E, 0⟩ (Hk k)) fun x => conj (selF c (tk k) ⟨E, 0⟩ (Hk k) x))) atTop
      (𝓝 (transformT 𝒬 (1 - t) 0 (vStarPair m (conj m)) (traceGap g fun x => conj (g x)))) := by
    refine tendsto_transformT 𝒬 0 _ hτk (tendsto_traceGap_conj hg) ?_
    rw [zero_add]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 hτ.ne') hv0
  refine ⟨?_, fun Q hQ => rms_le_of_tendsto Q _ _ hg fun k => (h k).2 Q hQ⟩
  rw [realT_eq]
  exact relError_le_of_tendsto S hτk hT (tendsto_twoRes hG (tendsto_conjTranspose hG)) hε.le hTu hKu hFu
    fun k => by rw [← realT_eq]; exact (h k).1

/-- **The conditions at one parameter are closed** along times `t_k → t` of `[s_J, s_b]` at which the doubling interval of the
boxes is that of `t`, inputs `H_k → H` and start inputs `H₀_k → H₀` (Hermitian limits); at `η = 0` given the distance of the
conjugate pair at the limit. -/
theorem okZ_of_tendsto (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    {n : ℕ} {J E η δ ε₂ R : ℝ} (hR : 0 < R) (hη : 0 ≤ η) (hE : E ^ 2 ≤ 4) (hδ : 0 < δ)
    (hlam : 1 / 2 + δ ≤ ‖(mscBoundary E * mscBoundary E)⁻¹ - 1 / 2‖) (hε : 2 * ε₂ < δ) (hε0 : 0 < ε₂)
    (𝒢 : Finpartition Λ) {sJ sb : ℝ} {qStar : ℕ} {Cd : ℝ} {further : List (ℕ × ℝ)} (hCd : 0 < Cd)
    (hfur : ∀ F ∈ further, 0 < F.2) (hsJ : 0 ≤ sJ) (hsb : sb ≤ 1) (hsbη : η = 0 → sb < 1)
    (hreal : η = 0 → E ^ 2 < 4 ∧ 3 * ε₂ < (mscBoundary E).im ∧ ε₂ + 2 * (1 - sJ) < 1)
    {tk : ℕ → ℝ} {t : ℝ} (ht : Tendsto tk atTop (𝓝 t)) (htk : ∀ k, sJ ≤ tk k ∧ tk k ≤ sb)
    (hdbl : ∀ᶠ k in atTop,
      M4.doublingStart (heightLength (1 - sJ) η) (heightLength (1 - sb) η) (heightLength (1 - tk k) η) =
        M4.doublingStart (heightLength (1 - sJ) η) (heightLength (1 - sb) η) (heightLength (1 - t) η))
    {Hk H₀k : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {H H₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hH : Tendsto Hk atTop (𝓝 H)) (hH₀ : Tendsto H₀k atTop (𝓝 H₀)) (hHerm : H.IsHermitian)
    (hH₀erm : H₀.IsHermitian) (hok : ∀ k, okZ c n J R ε₂ η 𝒢 sJ sb qStar Cd further (tk k) ⟨E, η⟩ (Hk k) (H₀k k))
    (hpair : η = 0 → okPair c (cellAverage 𝒢) η ε₂ t ⟨E, η⟩ ⟨E, η⟩ H) :
    okZ c n J R ε₂ η 𝒢 sJ sb qStar Cd further t ⟨E, η⟩ H H₀ := by
  have hc' : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  have hlo : sJ ≤ t := ge_of_tendsto' ht fun k => (htk k).1
  have hhi : t ≤ sb := le_of_tendsto' ht fun k => (htk k).2
  have ht1 : η = 0 → t < 1 := fun h0 => hhi.trans_lt (hsbη h0)
  have hsJ1 : η = 0 → sJ < 1 := fun h0 => hlo.trans_lt (ht1 h0)
  have hpos : 0 < 1 - t + η := by
    rcases hη.eq_or_lt with h0 | h0
    · rw [← h0]; linarith [ht1 h0.symm]
    · linarith
  have hpos0 : 0 < 1 - sJ + η := by linarith
  have hlam' : 1 / 2 < ‖(mscBoundary E * mscBoundary E)⁻¹ - 1 / 2‖ := by linarith
  have hq01 : ∀ k, 0 ≤ tk k ∧ tk k ≤ 1 := fun k => ⟨hsJ.trans (htk k).1, (htk k).2.trans hsb⟩
  -- the start
  obtain ⟨hb0, hg0, hG0⟩ := sel_tendsto hstab hc0 hc1 hbox hc hdeg hM hR hη hE hδ hlam hε (n := n)
    (tendsto_const_nhds (x := sJ)) (fun _ => ⟨hsJ, hlo.trans (hhi.trans hsb)⟩) hsJ1 hH₀ hH₀erm (fun k => (hok k).1)
    fun k => (hok k).2.1
  -- the current time
  obtain ⟨hbt, hgt, hGt⟩ := sel_tendsto hstab hc0 hc1 hbox hc hdeg hM hR hη hE hδ hlam hε (n := n) ht hq01 ht1 hH hHerm
    (fun k => (hok k).2.2.1) fun k => (hok k).2.2.2.2.2.1
  obtain ⟨hK0, hK0'⟩ := continuousAt_walkKernels (Λ := Λ) hc' hdeg hη hE hlam' hsJ (hlo.trans (hhi.trans hsb)) hsJ1
  obtain ⟨hKt, hKt'⟩ := continuousAt_walkKernels (Λ := Λ) hc' hdeg hη hE hlam' (hsJ.trans hlo) (hhi.trans hsb) ht1
  have hh : Tendsto (fun k => heightLength (1 - tk k) η) atTop (𝓝 (heightLength (1 - t) η)) :=
    (continuousAt_heightLength hpos).tendsto.comp ht
  refine ⟨hb0, evolutionCore_of_tendsto tendsto_const_nhds hG0 hg0 hpos0 hK0 hK0' fun k => (hok k).2.1, hbt,
    basicBounds_of_tendsto hh hG0 hGt fun k => (hok k).2.2.2.1,
    offDiagonalBound_of_tendsto hH fun k => (hok k).2.2.2.2.1,
    evolutionCore_of_tendsto ht hGt hgt hpos hKt hKt' fun k => (hok k).2.2.2.2.2.1,
    continuationTests_of_tendsto hCd hfur hpos ht hdbl hg0 hG0 hGt fun k => (hok k).2.2.2.2.2.2.1, fun h0 => ?_⟩
  subst h0
  obtain ⟨hE4, h3, hsm⟩ := hreal rfl
  exact real_of_tendsto hc' hdeg 𝒢 hE4 hε0 h3 ht (hsJ.trans hlo) (ht1 rfl) (by linarith) hgt hGt (hpair rfl)
    fun k => (hok k).2.2.2.2.2.2.2 rfl

/-- **The condition of the stop on a doubling interval**: the inputs are Hermitian, and at every parameter of `U` the
conditions of `okZ` hold, with the distances of every pair. -/
def okFC (c : Cond) (n : ℕ) (J R ε₂ η : ℝ) (U : List ℂ) (𝒢 : Finpartition Λ) (sJ sb : ℝ) (qStar : ℕ) (Cd : ℝ)
    (further : List (ℕ × ℝ)) (t : ℝ) (H H₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  H.IsHermitian ∧ H₀.IsHermitian ∧
    ∀ z ∈ U, okZ c n J R ε₂ η 𝒢 sJ sb qStar Cd further t z H H₀ ∧
      ∀ z₂ ∈ U, okPair c (cellAverage 𝒢) η ε₂ t z z₂ H

/-- **The condition of the stop is closed** along times of `[s_J, s_b]` at which the doubling interval of the boxes is that of
the limit. The parameters of `U` lie at height `η`, with the margin `δ > 2ε₂` of `branch_limit_eq`; at `η = 0` there is one
parameter `E` with `|E| < 2`, `3ε₂ < Im m_sc(E + i0)` and `ε₂ + 2(1 - s_J) < 1`. -/
theorem okFC_of_tendsto (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    {n : ℕ} {J η δ ε₂ R : ℝ} (hR : 0 < R) (hη : 0 ≤ η) (hδ : 0 < δ) (hε : 2 * ε₂ < δ) (hε0 : 0 < ε₂) {U : List ℂ}
    (hU : ∀ z ∈ U, z.im = η ∧ z.re ^ 2 ≤ 4 ∧ 1 / 2 + δ ≤ ‖(mscBoundary z.re * mscBoundary z.re)⁻¹ - 1 / 2‖ ∧
      (η = 0 → z.re ^ 2 < 4 ∧ 3 * ε₂ < (mscBoundary z.re).im))
    (hU0 : η = 0 → ∀ z ∈ U, ∀ z₂ ∈ U, z = z₂)
    (𝒢 : Finpartition Λ) {sJ sb : ℝ} {qStar : ℕ} {Cd : ℝ} {further : List (ℕ × ℝ)} (hCd : 0 < Cd)
    (hfur : ∀ F ∈ further, 0 < F.2) (hsJ : 0 ≤ sJ) (hsb : sb ≤ 1) (hsbη : η = 0 → sb < 1)
    (hsmall : η = 0 → ε₂ + 2 * (1 - sJ) < 1)
    {tk : ℕ → ℝ} {t : ℝ} (ht : Tendsto tk atTop (𝓝 t)) (htk : ∀ k, sJ ≤ tk k ∧ tk k ≤ sb)
    (hdbl : ∀ᶠ k in atTop,
      M4.doublingStart (heightLength (1 - sJ) η) (heightLength (1 - sb) η) (heightLength (1 - tk k) η) =
        M4.doublingStart (heightLength (1 - sJ) η) (heightLength (1 - sb) η) (heightLength (1 - t) η))
    {Hk H₀k : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {H H₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hH : Tendsto Hk atTop (𝓝 H)) (hH₀ : Tendsto H₀k atTop (𝓝 H₀))
    (hok : ∀ k, okFC c n J R ε₂ η U 𝒢 sJ sb qStar Cd further (tk k) (Hk k) (H₀k k)) :
    okFC c n J R ε₂ η U 𝒢 sJ sb qStar Cd further t H H₀ := by
  have hc' : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  have hHerm := QD.Lib.BranchMeasurable.isHermitian_of_tendsto hH fun k => (hok k).1
  have hH₀erm := QD.Lib.BranchMeasurable.isHermitian_of_tendsto hH₀ fun k => (hok k).2.1
  have hlo : sJ ≤ t := ge_of_tendsto' ht fun k => (htk k).1
  have hhi : t ≤ sb := le_of_tendsto' ht fun k => (htk k).2
  have ht1 : η = 0 → t < 1 := fun h0 => hhi.trans_lt (hsbη h0)
  have hq01 : ∀ k, 0 ≤ tk k ∧ tk k ≤ 1 := fun k => ⟨hsJ.trans (htk k).1, (htk k).2.trans hsb⟩
  have hmk : ∀ z ∈ U, z = ⟨z.re, η⟩ := fun z hz => Complex.ext rfl (hU z hz).1
  -- the selected data converge at every parameter
  have hconv : ∀ z ∈ U, Tendsto (fun k => selF c (tk k) z (Hk k)) atTop (𝓝 (selF c t z H)) ∧
      Tendsto (fun k => selR c (tk k) z (Hk k)) atTop (𝓝 (selR c t z H)) := by
    intro z hz
    obtain ⟨-, hE, hlam, -⟩ := hU z hz
    have e := hmk z hz
    have hokz : ∀ k, okZ c n J R ε₂ η 𝒢 sJ sb qStar Cd further (tk k) ⟨z.re, η⟩ (Hk k) (H₀k k) := fun k => by
      rw [← e]; exact ((hok k).2.2 z hz).1
    obtain ⟨-, h1, h2⟩ := sel_tendsto hstab hc0 hc1 hbox hc hdeg hM hR hη hE hδ hlam hε (n := n) ht hq01 ht1 hH hHerm
      (fun k => (hokz k).2.2.1) fun k => (hokz k).2.2.2.2.2.1
    rw [e]
    exact ⟨h1, h2⟩
  -- the pairs
  have hpairs : ∀ z ∈ U, ∀ z₂ ∈ U, okPair c (cellAverage 𝒢) η ε₂ t z z₂ H := by
    intro z hz z₂ hz₂
    obtain ⟨-, hE, hlam, hre⟩ := hU z hz
    have e := hmk z hz
    have e₂ := hmk z₂ hz₂
    have hreal : η = 0 → z.re = z₂.re ∧ z.re ^ 2 < 4 := fun h0 => ⟨by rw [hU0 h0 z hz z₂ hz₂], (hre h0).1⟩
    have h := okPair_of_tendsto (Λ := Λ) (M := M) hc' hdeg (cellAverage 𝒢) hη hε0.le hE (by linarith) hreal ht
      (fun k => (hq01 k).2) (hsJ.trans hlo) (hhi.trans hsb) ht1 (Hk := Hk) (H := H)
      (by rw [← e]; exact (hconv z hz).1) (by rw [← e₂]; exact (hconv z₂ hz₂).1)
      (by rw [← e]; exact (hconv z hz).2) (by rw [← e₂]; exact (hconv z₂ hz₂).2)
      fun k => by rw [← e, ← e₂]; exact ((hok k).2.2 z hz).2 z₂ hz₂
    rwa [← e, ← e₂] at h
  refine ⟨hHerm, hH₀erm, fun z hz => ⟨?_, hpairs z hz⟩⟩
  obtain ⟨-, hE, hlam, hre⟩ := hU z hz
  have e := hmk z hz
  have h := okZ_of_tendsto hstab hc0 hc1 hbox hc hdeg hM hR hη hE hδ hlam hε hε0 𝒢 hCd hfur hsJ hsb hsbη
    (fun h0 => ⟨(hre h0).1, (hre h0).2, hsmall h0⟩) ht htk hdbl hH hH₀ hHerm hH₀erm
    (fun k => by rw [← e]; exact ((hok k).2.2 z hz).1) (fun _ => by rw [← e]; exact hpairs z hz z hz)
  rwa [← e] at h

/-- The set of the stop on the doubling interval `[s_a, s_b]`, in the space of (time, input, start input). -/
def okSet (c : Cond) (n : ℕ) (J R ε₂ η : ℝ) (U : List ℂ) (𝒢 : Finpartition Λ) (sJ sa sb : ℝ) (qStar : ℕ) (Cd : ℝ)
    (further : List (ℕ × ℝ)) : Set (ℝ × (Λ × Fin M → Λ × Fin M → ℂ) × (Λ × Fin M → Λ × Fin M → ℂ)) :=
  {p | sa ≤ p.1 ∧ p.1 ≤ sb ∧ okFC c n J R ε₂ η U 𝒢 sJ sb qStar Cd further p.1 (Matrix.of p.2.1) (Matrix.of p.2.2)}

/-- **The set of the stop is closed**, on a doubling interval `[s_a, s_b]` on which the doubling interval of the boxes read with
the final time `s_b` does not change (`QD.FContinuation.doublingStart_closed`). -/
theorem isClosed_okSet (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    {n : ℕ} {J η δ ε₂ R : ℝ} (hR : 0 < R) (hη : 0 ≤ η) (hδ : 0 < δ) (hε : 2 * ε₂ < δ) (hε0 : 0 < ε₂) {U : List ℂ}
    (hU : ∀ z ∈ U, z.im = η ∧ z.re ^ 2 ≤ 4 ∧ 1 / 2 + δ ≤ ‖(mscBoundary z.re * mscBoundary z.re)⁻¹ - 1 / 2‖ ∧
      (η = 0 → z.re ^ 2 < 4 ∧ 3 * ε₂ < (mscBoundary z.re).im))
    (hU0 : η = 0 → ∀ z ∈ U, ∀ z₂ ∈ U, z = z₂)
    (𝒢 : Finpartition Λ) {sJ sa sb : ℝ} {qStar : ℕ} {Cd : ℝ} {further : List (ℕ × ℝ)} (hCd : 0 < Cd)
    (hfur : ∀ F ∈ further, 0 < F.2) (hsJ : 0 ≤ sJ) (hsa : sJ ≤ sa) (hsb : sb ≤ 1) (hsbη : η = 0 → sb < 1)
    (hsmall : η = 0 → ε₂ + 2 * (1 - sJ) < 1)
    (hconst : ∀ u, sa ≤ u → u ≤ sb →
      M4.doublingStart (heightLength (1 - sJ) η) (heightLength (1 - sb) η) (heightLength (1 - u) η) =
        M4.doublingStart (heightLength (1 - sJ) η) (heightLength (1 - sb) η) (heightLength (1 - sa) η)) :
    IsClosed (okSet (M := M) c n J R ε₂ η U 𝒢 sJ sa sb qStar Cd further) := by
  refine IsSeqClosed.isClosed fun x p hx hxp => ?_
  have h1 : Tendsto (fun k => (x k).1) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hxp
  have h2 : Tendsto (fun k => (Matrix.of (x k).2.1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) atTop
      (𝓝 (Matrix.of p.2.1)) := ((continuous_fst.comp continuous_snd).tendsto p).comp hxp
  have h3 : Tendsto (fun k => (Matrix.of (x k).2.2 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) atTop
      (𝓝 (Matrix.of p.2.2)) := ((continuous_snd.comp continuous_snd).tendsto p).comp hxp
  have hlo : sa ≤ p.1 := ge_of_tendsto' h1 fun k => (hx k).1
  have hhi : p.1 ≤ sb := le_of_tendsto' h1 fun k => (hx k).2.1
  refine ⟨hlo, hhi, okFC_of_tendsto hstab hc0 hc1 hbox hc hdeg hM hR hη hδ hε hε0 hU hU0 𝒢 hCd hfur hsJ hsb hsbη
    hsmall h1 (fun k => ⟨hsa.trans (hx k).1, (hx k).2.1⟩) ?_ h2 h3 fun k => (hx k).2.2⟩
  refine Eventually.of_forall fun k => ?_
  rw [hconst _ (hx k).1 (hx k).2.1, hconst _ hlo hhi]

end QD.FContinuation
