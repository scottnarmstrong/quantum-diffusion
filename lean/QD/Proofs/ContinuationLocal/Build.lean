module

public import QD.Proofs.ContinuationLocal.Assemble
public import QD.Lib.Eigenbasis
public import QD.Lib.MatrixBasics

/-!
# Lemma 11.3: band approximations of the inverses and of the state

Step 4 (proof of Lemma 11.3): from band approximations of `G₁`, `G₂` of width `w` and bounds `C` on the matrices
inverted in Step 2 and on their inverses, the truncated series give band approximations of `𝓘`, `𝓡`, `𝓡'` (`PairOK`), of the
undifferentiated factors of the transforms (`StateAp`) and of `(1 + τ'𝒴(1 - S))⁻¹`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator
open QD.Lib.Approx

namespace QD.ContinuationLocal

section Inverse

variable {Λ : Finset (Fin 3 → ℤ)} {n : Type*} [Fintype n] [DecidableEq n] {pos : n → Λ}

lemma pow_bound_aux {W C : ℝ} {N : ℕ} (hW4 : 4 ≤ W) (hC : 1 ≤ C) (hCW : C ≤ W) :
    2 * C ^ 2 * W ^ N + 4 * C + 1 ≤ W ^ (N + 4) := by
  have hW1 : 1 ≤ W := by linarith
  set P := W ^ (N + 2) with hP
  have hPW : W ≤ P := by
    calc W = W ^ 1 := (pow_one W).symm
      _ ≤ P := pow_le_pow_right₀ hW1 (by omega)
  have e1 : W ^ (N + 4) = W ^ 2 * P := by rw [hP, ← pow_add]; ring_nf
  have e2 : W ^ 2 * W ^ N = P := by rw [hP, ← pow_add]; ring_nf
  have hC2 : C ^ 2 ≤ W ^ 2 := pow_le_pow_left₀ (by linarith) hCW 2
  have h1 : 2 * C ^ 2 * W ^ N ≤ 2 * P := by
    rw [← e2]
    have := mul_le_mul_of_nonneg_right hC2 (pow_nonneg (by linarith : (0 : ℝ) ≤ W) N)
    linarith
  have h16 : (16 : ℝ) ≤ W ^ 2 := by nlinarith
  have hP0 : 0 ≤ P := by linarith
  rw [e1]
  nlinarith

/-- `ap_inv` with the exponent arithmetic done: a bounded inverse of a band matrix with bounded inverse. -/
lemma ap_inv_std {W δ w C U : ℝ} {N k : ℕ} {Z : Matrix n n ℂ} (hW4 : 4 ≤ W) (hδ : 0 ≤ δ) (hw : 0 ≤ w)
    (hZ : Ap W δ opn (Rng pos w) N Z) (hu : IsUnit Z) (hC : 1 ≤ C) (hCW : C ≤ W) (hZn : ‖Z‖ ≤ C) (hZi : ‖Z⁻¹‖ ≤ C)
    (hsmall : C * (W ^ N * δ) ≤ 1 / 2) (hk1 : 1 ≤ k) (hk : (1 - ((C + 1) ^ 2 * (2 * C) ^ 2)⁻¹) ^ k ≤ δ)
    (hU : (2 * (k : ℝ) + 1) * w ≤ U) : Ap W δ opn (Rng pos U) (N + 4) Z⁻¹ :=
  (ap_inv (by linarith) hδ hw hZ hu hC hZn hZi hsmall hk1 hk (pow_bound_aux hW4 hC hCW)).imp fun _ h => h.mono hU

end Inverse

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {W δ U U₂ w C : ℝ} {u k : ℕ} {S : Matrix Λ Λ ℝ} {s s' : ℝ}
  {G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}

/-- The numerical data of one level of approximation: the size `W ≥ 4`, the bound `C ≤ W` on the inverted matrices, the
accuracy `δ` small against `W^{12u}`, the number `k` of terms of the series and the widths `w ≤ U ≤ U₂`. -/
structure Level (M : ℕ) (W δ U U₂ w C : ℝ) (u k : ℕ) : Prop where
  sc : Scales M W δ U u
  hW4 : 4 ≤ W
  hC : 1 ≤ C
  hCW : C ≤ W
  hsmall : C * (W ^ (12 * u) * δ) ≤ 1 / 2
  hk1 : 1 ≤ k
  hk : (1 - ((C + 1) ^ 2 * (2 * C) ^ 2)⁻¹) ^ k ≤ δ
  hw : 0 ≤ w
  hwU : (2 * (k : ℝ) + 1) * (w + 1) ≤ U
  hU₂ : (2 * (k : ℝ) + 1) * (3 * U + 1) ≤ U₂

lemma Level.small (h : Level M W δ U U₂ w C u k) {N : ℕ} (hN : N ≤ 12 * u) : C * (W ^ N * δ) ≤ 1 / 2 := by
  refine le_trans ?_ h.hsmall
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith [h.hW4]) hN) h.sc.hδ) ?_
  linarith [h.hC]

lemma walk_ap1 (hS : WalkOK S) {W δ : ℝ} (hW : 2 ≤ W) (hδ : 0 ≤ δ) : Ap W δ opn (Rng id 1) 0 (cplx S) :=
  Ap.exact hW hδ hS.range (by rw [pow_zero]; exact hS.norm)

/-- The bounds of Step 2 on one matrix to be inverted. -/
def InvBound (C : ℝ) (Z : Matrix Λ Λ ℂ) : Prop :=
  IsUnit Z ∧ ‖Z‖ ≤ C ∧ ‖Z⁻¹‖ ≤ C

/-- The band approximation of `𝒳(G, G')`. -/
lemma ap_twoRes_of (h : Level M W δ U U₂ w C u k) {G G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hG : Ap W δ opn (Rng Prod.fst w) u G) (hG' : Ap W δ opn (Rng Prod.fst w) u G') :
    Ap W δ opn (Rng id w) (2 * u + 1) (twoRes G G') :=
  ap_twoRes_band h.sc.hM1 hG (hG'.imp fun _ _ => trivial) h.sc.hW h.sc.hδ (by omega)

/-- `1 - t X S` and `1 - t S X` have band approximations of width `w + 1`. -/
lemma ap_oneSub (h : Level M W δ U U₂ w C u k) (hS : WalkOK S) {X : Matrix Λ Λ ℂ}
    (hX : Ap W δ opn (Rng id w) (2 * u + 1) X) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Ap W δ opn (Rng id (w + 1)) (3 * u) (1 - (t : ℂ) • (X * cplx S)) ∧
    Ap W δ opn (Rng id (w + 1)) (3 * u) (1 - (t : ℂ) • (cplx S * X)) := by
  have hW := h.sc.hW
  have hδ := h.sc.hδ
  have hu := h.sc.hu
  have hS1 := walk_ap1 hS hW hδ
  have h1 : Ap W δ opn (Rng id (w + 1)) 0 (1 : Matrix Λ Λ ℂ) := ap_one hW hδ (by linarith [h.hw])
  have a1 := ap_band_mul (v := w + 1) hX hS1 hW hδ le_rfl (M := 2 * u + 2) (by omega)
  have a2 := ap_band_mul (v := w + 1) hS1 hX hW hδ (by linarith) (M := 2 * u + 2) (by omega)
  have b1 := ap_csmul a1 hW hδ opn_smul (norm_coe_le_pow (k := 0) hW ht0 ht1) (fun _ => Rng.smul _) (M := 2 * u + 2)
    (by omega)
  have b2 := ap_csmul a2 hW hδ opn_smul (norm_coe_le_pow (k := 0) hW ht0 ht1) (fun _ => Rng.smul _) (M := 2 * u + 2)
    (by omega)
  exact ⟨h1.sub b1 hW hδ (fun _ _ => Rng.add) (fun _ => Rng.neg) (by omega) (by omega),
    h1.sub b2 hW hδ (fun _ _ => Rng.add) (fun _ => Rng.neg) (by omega) (by omega)⟩

/-- The inverse of a matrix of `ap_oneSub`. -/
lemma ap_oneSub_inv (h : Level M W δ U U₂ w C u k) {Z : Matrix Λ Λ ℂ} (hZ : Ap W δ opn (Rng id (w + 1)) (3 * u) Z)
    (hb : InvBound C Z) : Ap W δ opn (Rng id (2 * U)) (7 * u) Z⁻¹ := by
  have hu := h.sc.hu
  have hU := h.sc.hU
  have h1 := ap_inv_std h.hW4 h.sc.hδ (by linarith [h.hw]) hZ hb.1 h.hC h.hCW hb.2.1 hb.2.2 (h.small (by omega)) h.hk1
    h.hk (U := 2 * U) (by linarith [h.hwU])
  exact h1.mono h.sc.hW h.sc.hδ (by omega)

/-- `PairOK` from band approximations of the resolvents and the bounds of Step 2. -/
theorem pairOK_of (h : Level M W δ U U₂ w C u k) (hS : WalkOK S) (hs0 : 0 ≤ 1 - s) (hs1 : 1 - s ≤ 1)
    (hss : 0 ≤ s' - s) (hss1 : s' - s ≤ 1)
    (hG₁ : Ap W δ opn (Rng Prod.fst w) u G₁) (hG₂ : Ap W δ opn (Rng Prod.fst w) u G₂)
    (hI₁ : InvBound C (1 - ((1 - s : ℝ) : ℂ) • (twoRes G₁ G₁ * cplx S)))
    (hI₂ : InvBound C (1 - ((1 - s : ℝ) : ℂ) • (twoRes G₂ G₂ * cplx S)))
    (hL : InvBound C (1 - ((s' - s : ℝ) : ℂ) • (twoRes G₁ G₂ * cplx S)))
    (hR : InvBound C (1 - ((s' - s : ℝ) : ℂ) • (cplx S * twoRes G₁ G₂))) :
    PairOK W δ U u S s s' G₁ G₂ := by
  have hW := h.sc.hW
  have hδ := h.sc.hδ
  have hU := h.sc.hU
  have hwU : w ≤ U := by
    have : (1 : ℝ) * (w + 1) ≤ (2 * (k : ℝ) + 1) * (w + 1) :=
      mul_le_mul_of_nonneg_right (by have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k); linarith) (by linarith [h.hw])
    linarith [h.hwU]
  have rG : ∀ {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}, Ap W δ opn (Rng Prod.fst w) u G →
      Ap W δ opn (Rng Prod.fst U) u G := fun hG => hG.imp fun _ hz => hz.mono hwU
  have hX := ap_twoRes_of h hG₁ hG₂
  refine ⟨⟨rG hG₁, ?_⟩, ⟨rG hG₂, ?_⟩, ?_, ?_⟩
  · exact ap_oneSub_inv h (ap_oneSub h hS (ap_twoRes_of h hG₁ hG₁) hs0 hs1).1 hI₁
  · exact ap_oneSub_inv h (ap_oneSub h hS (ap_twoRes_of h hG₂ hG₂) hs0 hs1).1 hI₂
  · exact ap_oneSub_inv h (ap_oneSub h hS hX hss hss1).1 hL
  · exact ap_oneSub_inv h (ap_oneSub h hS hX hss hss1).2 hR

/-- The continuation `𝒴 = 𝓡X` has a band approximation of width `3U`. -/
lemma ap_continuation (h : Level M W δ U U₂ w C u k) (hP : PairOK W δ U u S s s' G₁ G₂) :
    Ap W δ opn (Rng id (3 * U)) (9 * u + 2) (continuation S (s' - s) (twoRes G₁ G₂)) := by
  have hX := ap_twoRes_band h.sc.hM1 hP.left.band (hP.right.band.imp fun _ _ => trivial) h.sc.hW h.sc.hδ
    (K := 2 * u + 1) (by omega)
  exact ap_band_mul hP.contL hX h.sc.hW h.sc.hδ (by linarith) (by omega)

/-- The inverse of `1 + τ'𝒴(1 - S)` has a band approximation of width `U₂`. -/
theorem ap_transfer_inv (h : Level M W δ U U₂ w C u k) (hS : WalkOK S) (hP : PairOK W δ U u S s s' G₁ G₂) {τ : ℝ}
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hb : InvBound C (1 + (τ : ℂ) • (continuation S (s' - s) (twoRes G₁ G₂) * (1 - cplx S)))) :
    Ap W δ opn (Rng id U₂) (71 * u) (transferArg S τ (continuation S (s' - s) (twoRes G₁ G₂)))⁻¹ := by
  have hW := h.sc.hW
  have hδ := h.sc.hδ
  have hU := h.sc.hU
  have hu := h.sc.hu
  have hY := ap_continuation h hP
  have hS1 := walk_ap1 hS hW hδ
  have h1 : Ap W δ opn (Rng id 1) 0 (1 : Matrix Λ Λ ℂ) := ap_one hW hδ zero_le_one
  have h1S := h1.sub hS1 hW hδ (fun _ _ => Rng.add) (fun _ => Rng.neg) (M := 1) (by omega) (by omega)
  have a1 := ap_band_mul (v := 3 * U + 1) hY h1S hW hδ le_rfl (M := 9 * u + 4) (by omega)
  have a2 := ap_csmul a1 hW hδ opn_smul (norm_coe_le_pow (k := 0) hW hτ0 hτ1) (fun _ => Rng.smul _)
    (M := 9 * u + 4) (by omega)
  have a3 := (ap_one (pos := id) hW hδ (w := 3 * U + 1) (by linarith)).add a2 hW hδ (fun _ _ => Rng.add)
    (M := 12 * u) (by omega) (by omega)
  have h2 := ap_inv_std h.hW4 hδ (by linarith) a3 hb.1 h.hC h.hCW hb.2.1 hb.2.2 (h.small le_rfl) h.hk1 h.hk h.hU₂
  exact h2.mono hW hδ (by omega)

/-- `StateAp` from the band approximations of the state, the transform data and the bounds on the multipliers. -/
theorem stateAp_of (h : Level M W δ U U₂ w C u k) (hS : WalkOK S) (hSs : (cplx S)ᵀ = cplx S)
    (hP : PairOK W δ U u S s s' G₁ G₂) {𝒬 : Matrix Λ Λ ℂ} {wQ : ℝ} (hQs : 𝒬ᵀ = 𝒬) (hQr : Rng id wQ 𝒬) (hQn : ‖𝒬‖ ≤ 1)
    (hwQ0 : 0 ≤ wQ) (hwQ : wQ ≤ U₂) {τ : ℝ} {Δ vs : ℂ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hc : ‖(τ : ℂ) / (Δ + τ * vs)‖ ≤ W)
    (hα : ‖alphaTau τ Δ vs‖ ≤ W)
    (hv : ∀ x, ‖traceGap (siteTraces G₁) (siteTraces G₂) x - vs‖ ≤ W ^ (u + 1)) :
    StateAp W δ U₂ (71 * u) S 𝒬 τ Δ vs (M7.contPoint S s s' G₁ G₂) := by
  have hW := h.sc.hW
  have hδ := h.sc.hδ
  have hU := h.sc.hU
  have hu := h.sc.hu
  have hW1 : (1 : ℝ) ≤ W := by linarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h3U : 3 * U ≤ U₂ := by
    have : (1 : ℝ) * (3 * U + 1) ≤ (2 * (k : ℝ) + 1) * (3 * U + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith [h.hU₂]
  have hpa : ∀ {N : ℕ}, N ≤ 71 * u → W ^ N ≤ W ^ (71 * u) := fun hN => pow_le_pow_right₀ hW1 hN
  have hT : Rng id U₂ (transformT 𝒬 τ Δ vs (traceGap (siteTraces G₁) (siteTraces G₂))) := by
    refine ((Rng.one (by linarith)).add (((Rng.mul (w := 0) (w' := wQ) ?_ hQr (le_of_eq (zero_add wQ))).smul _))).mono
      (by linarith)
    intro i j hij
    have : i = j := by
      by_contra hne
      exact hij (Matrix.diagonal_apply_ne _ hne)
    subst this
    simp [QD.Lib.Walk.supDist_self]
  have hTn : ‖transformT 𝒬 τ Δ vs (traceGap (siteTraces G₁) (siteTraces G₂))‖ ≤ W ^ (71 * u) := by
    have hD : ‖Matrix.diagonal fun x => traceGap (siteTraces G₁) (siteTraces G₂) x - vs‖ ≤ W ^ (u + 1) :=
      QD.Lib.norm_diagonal_le (pow_nonneg (by linarith) _) hv
    have h1 : ‖((τ : ℂ) / (Δ + τ * vs)) • ((Matrix.diagonal fun x => traceGap (siteTraces G₁) (siteTraces G₂) x - vs) *
        𝒬)‖ ≤ W * W ^ (u + 1) := by
      refine (norm_smul_le _ _).trans (mul_le_mul hc ((norm_mul_le _ _).trans ?_) (norm_nonneg _) (by linarith))
      exact (mul_le_mul hD hQn (norm_nonneg _) (pow_nonneg (by linarith) _)).trans_eq (mul_one _)
    have h2 : W * W ^ (u + 1) + 1 ≤ W ^ (71 * u) := by
      have e : W * W ^ (u + 1) = W ^ (u + 2) := by rw [← pow_succ']
      rw [e]
      have : W ^ (u + 2) * 2 ≤ W ^ (u + 3) := by
        rw [pow_succ W (u + 2)]
        exact mul_le_mul_of_nonneg_left hW (pow_nonneg (by linarith) _)
      have h0 : 1 ≤ W ^ (u + 2) := one_le_pow₀ hW1
      exact le_trans (by linarith) (hpa (by omega))
    refine (norm_add_le _ _).trans ?_
    have := norm_one_le (n := Λ)
    linarith
  refine
    { hW := hW
      hδ := hδ
      hU := by linarith
      symS := hSs
      symQ := hQs
      apS := Ap.exact hW hδ (hS.range.mono (by linarith)) (hS.norm.trans (one_le_pow₀ hW1))
      apQ := Ap.exact hW hδ (hQr.mono hwQ) (hQn.trans (one_le_pow₀ hW1))
      apT := Ap.exact hW hδ hT hTn
      apTt := Ap.exact hW hδ hT.transpose ((QD.Lib.MatrixBasics.norm_transpose_le_self _).trans hTn)
      apY := ?_
      normC := hc.trans ((pow_one W).symm.le.trans (hpa (by omega)))
      normα := hα.trans ((pow_one W).symm.le.trans (hpa (by omega)))
      normτ := norm_coe_le_pow hW hτ0 hτ1 }
  simp only [M7.contPoint, Equiv.apply_symm_apply]
  exact ((ap_continuation h hP).imp fun _ hz => hz.mono h3U).mono hW hδ (by omega)

end QD.ContinuationLocal
