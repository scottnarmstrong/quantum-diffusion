module

public import QD.Proofs.M6DistanceClaim.Omega

/-!
# `M6DistanceClaim`: the bounds along one path

With at most `K ≤ C_b(1 + log M)` doubling times before `s` (`M6TraceClaim`), the chain gives
`dist ≤ C K C_q M^{-0.516} ≤ C_q' M^{-0.516}(1 + log M)` ((10.32)), and at `η = 0` the same bound for the relative error
(§10.4).
-/

@[expose] public section

open scoped Matrix ComplexConjugate ENNReal NNReal Matrix.Norms.L2Operator

namespace QD.M6DistanceClaim

open QD.Lib.VStarConj

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- `C (K + 1) e ≤ C_q P (1 + L)` for `K ≤ C_b (1 + L)`. -/
lemma chain_arith {C Cb L e Cq P : ℝ} {K : ℕ} (hC : 0 ≤ C) (hL : 0 ≤ L) (hK : (K : ℝ) ≤ Cb * (1 + L))
    (he : 0 ≤ e) (hCq : C * (Cb + 1) * e ≤ Cq * P) : C * ((K + 1) * e) ≤ Cq * P * (1 + L) := by
  have h1 : (K : ℝ) + 1 ≤ (Cb + 1) * (1 + L) := by nlinarith
  calc C * ((K + 1) * e) ≤ C * (((Cb + 1) * (1 + L)) * e) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 he) hC
    _ = (C * (Cb + 1) * e) * (1 + L) := by ring
    _ ≤ Cq * P * (1 + L) := mul_le_mul_of_nonneg_right hCq (by linarith)

/-- `0 < 1 - u + η` up to the stopping time. -/
lemma pos_of_live {S : Matrix Λ Λ ℝ} {Cpr q CH Cpos Cmom Cop b A : ℝ} {n : ℕ} {E η : ℝ} {m : ℂ}
    {H : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {gp : ℝ≥0 → Λ → ℂ} {s : ℝ≥0} (hη0 : 0 ≤ η)
    (hL : LiveAt S Cpr q CH Cpos Cmom Cop b A n E η m H gp s) {u : ℝ≥0} (hu : u ≤ s) : 0 < 1 - (u : ℝ) + η := by
  obtain ⟨h1, h2, -⟩ := hL u hu
  rcases hη0.eq_or_lt with h | h
  · have := h2 h.symm
    linarith
  · linarith

/-- The doubling times before `s`, and the comparisons at them. -/
lemma omega_steps {S : Matrix Λ Λ ℝ} {𝒬 : Matrix Λ Λ ℂ} {Cpr q CH Cpos Cmom Cop b A : ℝ} {n : ℕ} {E η : ℝ} {m : ℂ}
    {CqR Cb : ℝ} (hη0 : 0 ≤ η)
    (hCb : ∀ k : ℕ, heightLength 1 η * 2 ^ k ≤ (M : ℝ) ^ b → (k : ℝ) ≤ Cb * (1 + Real.log M))
    {H : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {gp : ℝ≥0 → Λ → ℂ}
    (hrel : RelF S 𝒬 Cpr q CH Cpos Cmom Cop b A n E η m CqR H gp) {s : ℝ≥0}
    (hL : LiveAt S Cpr q CH Cpos Cmom Cop b A n E η m H gp s) :
    ∃ K : ℕ, (K : ℝ) ≤ Cb * (1 + Real.log M) ∧ ndt η K ≤ s ∧ s ≤ ndt η (K + 1) ∧
      ∀ j ≤ K, ∀ u, ndt η j ≤ u → u ≤ s → u ≤ ndt η (j + 1) →
        IsUnit (1 - ((u - ndt η j : ℝ) : ℂ) • (xPlus S H ⟨E, η⟩ gp (ndt η j) * cplx S)) ∧
        M7.contErrorOpp S 𝒬 u (ndt η j) (specGap ⟨E, η⟩ (conj ⟨E, η⟩)) (vStarPair m (conj m)) (vGap gp u)
            (xPlus S H ⟨E, η⟩ gp u) (vGap gp (ndt η j)) (xPlus S H ⟨E, η⟩ gp (ndt η j)) ≤
          ENNReal.ofReal (CqR * (M : ℝ) ^ (-0.516 : ℝ)) ∧
        (η = 0 →
          relNorm (energyForm S (1 - u) 0)
              (comparisonC (transformT 𝒬 (1 - u) 0 (vStarPair m (conj m)) (vGap gp u))
                  (transfer S (1 - u) (xPlus S H ⟨E, η⟩ gp u)) -
                comparisonC (transformT 𝒬 (1 - u) 0 (vStarPair m (conj m)) (vGap gp (ndt η j)))
                  (transfer S (1 - u) (continuation S (u - ndt η j) (xPlus S H ⟨E, η⟩ gp (ndt η j))))) ≤
            ENNReal.ofReal (CqR * (M : ℝ) ^ (-0.516 : ℝ))) := by
  obtain ⟨-, -, hh, -⟩ := hL s le_rfl
  obtain ⟨K, hK, hKs, hsK⟩ := doubling_steps hη0 (pos_of_live hη0 hL le_rfl) (hh.trans (min_le_left _ _)) hCb
  refine ⟨K, hK, hKs, hsK, fun j _ u h1 h2 h3 => ?_⟩
  have := hrel u (liveAt_mono hL h2) (ndt η j) h1 ⟨j, by rw [height_ndt hη0, height_zero_time]⟩
    (height_le_two hη0 (pos_of_live hη0 hL h2) h3)
  exact ⟨this.1, this.2.1, fun h0 => (this.2.2 h0).2⟩

/-- The distance at `s` ((10.32)). -/
lemma omega_dist (hM : 0 < M) {S : Matrix Λ Λ ℝ} (hSnorm : ‖cplx S‖ ≤ 1) (hS0 : ∀ x y, 0 ≤ S x y)
    (hS1 : ∀ x, ∑ y, S x y = 1) {Cpr q CH Cpos Cmom Cop b A : ℝ} {n : ℕ} {E η : ℝ} {m : ℂ}
    {CT cT θ R₀ Cc CqR Cb Cq : ℝ} (hη0 : 0 ≤ η) (hm : ‖m‖ ≤ 1) (hm0 : m ≠ 0) (hcT : 0 < cT) (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) (hsmall : CT * ((1 - 0) ^ 2 * CT * (2 / cT) * (2 * θ)) < 1) (hθ : (M : ℝ) ^ (-0.49 : ℝ) ≤ θ)
    (hR : θ + CqR * (M : ℝ) ^ (-0.516 : ℝ) ≤ R₀) (hCqR : 0 ≤ CqR) (hCc : 0 ≤ Cc)
    (hCb : ∀ k : ℕ, heightLength 1 η * 2 ^ k ≤ (M : ℝ) ^ b → (k : ℝ) ≤ Cb * (1 + Real.log M))
    (hCq : Cc * (Cb + 1) * CqR ≤ Cq)
    (hC : ChainProp S (cellAverage (M6.singletonGrid Λ)) (specGap ⟨E, η⟩ (conj ⟨E, η⟩)) (vStarPair m (conj m)) (fun t => walkKernel S t m (conj m)) R₀ Cc)
    (hstop : StopF (M := M) S Cpr q CH Cpos Cmom Cop b A n E η m CT cT)
    (hstart : (if 0 < η then IsUpperSolution (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) S 0 ⟨E, η⟩ (fun _ => m)
        else IsPositiveBranch (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) S 0 E (fun _ => m)) ∧
      shiftedResolvent (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) S 0 ⟨E, η⟩ (fun _ => m) =
        m • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) ∧
      M6.StoppingBounds S Cpr q CH Cpos Cmom Cop 0 η ⟨E, η⟩ m (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (fun _ => m))
    (H : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (gp : ℝ≥0 → Λ → ℂ) (hH : ∀ u, (H u).IsHermitian ∧ IsRangeOne (H u))
    (hH0 : H 0 = 0) (hrel : RelF S (cellAverage (M6.singletonGrid Λ)) Cpr q CH Cpos Cmom Cop b A n E η m CqR H gp) (s : ℝ≥0)
    (hL : LiveAt S Cpr q CH Cpos Cmom Cop b A n E η m H gp s) :
    distFromWalk S (cellAverage (M6.singletonGrid Λ)) s ⟨E, η⟩ (conj ⟨E, η⟩) m (conj m) (gp s) (fun x => conj (gp s x)) (xPlus S H ⟨E, η⟩ gp s) ≤
      ENNReal.ofReal (Cq * (M : ℝ) ^ (-0.516 : ℝ) * (1 + Real.log M)) := by
  obtain ⟨hg0, hG0⟩ := omega_start hM hSnorm hS0 hS1 hη0 hm hcT hθ0 hθ1 hsmall hθ hstop hstart H gp hH0 hL
  obtain ⟨K, hK, hKs, hsK, hcmp⟩ := omega_steps (𝒬 := cellAverage (M6.singletonGrid Λ)) hη0 hCb hrel hL
  have hP : 0 ≤ (M : ℝ) ^ (-0.516 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hW : ∀ u ≤ s, WardPair S (1 - u) (η : ℂ) (fun x => ((gp u x).im : ℂ)) (xPlus S H ⟨E, η⟩ gp u) := by
    intro u hu
    obtain ⟨a1, a2, a3, a4, a5⟩ := hL u hu
    exact (hstop u (H u) (gp u) u.2 a1 a2 a3 (hH u).1 (hH u).2 a4 a5).2.2.1
  have hd : ∀ u ≤ s, distFromWalk S (cellAverage (M6.singletonGrid Λ)) u ⟨E, η⟩ (conj ⟨E, η⟩) m (conj m) (gp u) (fun x => conj (gp u x))
      (xPlus S H ⟨E, η⟩ gp u) ≤ ENNReal.ofReal θ := by
    intro u hu
    obtain ⟨-, -, -, -, a5⟩ := hL u hu
    exact a5.2.1.trans (ENNReal.ofReal_le_ofReal hθ)
  have hc : ∀ j ≤ K, ∀ u, ndt η j ≤ u → u ≤ s → u ≤ ndt η (j + 1) →
      IsUnit (1 - ((u - ndt η j : ℝ) : ℂ) • (xPlus S H ⟨E, η⟩ gp (ndt η j) * cplx S)) ∧
      M7.contErrorOpp S (cellAverage (M6.singletonGrid Λ)) u (ndt η j) (specGap ⟨E, η⟩ (conj ⟨E, η⟩)) (vStarPair m (conj m)) (vGap gp u)
        (xPlus S H ⟨E, η⟩ gp u) (vGap gp (ndt η j)) (xPlus S H ⟨E, η⟩ gp (ndt η j)) ≤
          ENNReal.ofReal (CqR * (M : ℝ) ^ (-0.516 : ℝ)) := fun j hj u h1 h2 h3 =>
    ⟨(hcmp j hj u h1 h2 h3).1, (hcmp j hj u h1 h2 h3).2.1⟩
  have hb := dist_live hM hη0 hm0 hC hCc hθ0 (mul_nonneg hCqR hP) hR H gp s K hKs hsK (hL s le_rfl).1
    (pos_of_live hη0 hL le_rfl) hg0 hG0 hW hd hc
  refine hb.trans (ENNReal.ofReal_le_ofReal ?_)
  refine chain_arith hCc (Real.log_nonneg (by exact_mod_cast hM)) hK (mul_nonneg hCqR hP) ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hCq hP

/-- `T⁰` of the statements is the transform at `Δ = 0` with `v_* = Im m`. -/
lemma realT_eq (Q : Matrix Λ Λ ℂ) (s E : ℝ) (g : Λ → ℂ) :
    realT Q s E g = transformT Q (1 - s) 0 ((mscBoundary E).im : ℂ) fun x => ((g x).im : ℂ) := by
  unfold realT pairT
  rw [traceGap_conj, vStarPair_conj]
  congr 1
  unfold specGap
  simp

/-- The relative error at `s` at `η = 0`. -/
lemma omega_rel (hM : 0 < M) {S : Matrix Λ Λ ℝ} (hSnorm : ‖cplx S‖ ≤ 1) (hS0 : ∀ x y, 0 ≤ S x y)
    (hS1 : ∀ x, ∑ y, S x y = 1) {Cpr q CH Cpos Cmom Cop b A : ℝ} {n : ℕ} {E η : ℝ} {m : ℂ}
    {CT cT θ κ c₀ Crc CqR Cb Cq : ℝ} (hη : η = 0) (hm : ‖m‖ ≤ 1) (hmE : m = mscBoundary E) (hmm : m * conj m = 1)
    (hκ : 0 < κ) (hvr : κ ≤ m.im) (hcT : 0 < cT) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hθκ : θ < κ) (hc₀ : θ + θ / κ ≤ c₀)
    (hsmall : CT * ((1 - 0) ^ 2 * CT * (2 / cT) * (2 * θ)) < 1) (hθ : (M : ℝ) ^ (-0.49 : ℝ) ≤ θ) (hCqR : 0 ≤ CqR)
    (hCrc : 0 ≤ Crc)
    (hCb : ∀ k : ℕ, heightLength 1 η * 2 ^ k ≤ (M : ℝ) ^ b → (k : ℝ) ≤ Cb * (1 + Real.log M))
    (hCq : Crc * (Cb + 1) * (CqR * (1 + 1 / κ)) ≤ Cq)
    (hRC : RealChainProp S (cellAverage (M6.singletonGrid Λ)) (vStarReal E : ℂ) c₀ Crc) (hE : EProp S (cellAverage (M6.singletonGrid Λ)) (vStarReal E : ℂ))
    (hstop : StopF (M := M) S Cpr q CH Cpos Cmom Cop b A n E η m CT cT)
    (hstart : (if 0 < η then IsUpperSolution (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) S 0 ⟨E, η⟩ (fun _ => m)
        else IsPositiveBranch (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) S 0 E (fun _ => m)) ∧
      shiftedResolvent (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) S 0 ⟨E, η⟩ (fun _ => m) =
        m • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) ∧
      M6.StoppingBounds S Cpr q CH Cpos Cmom Cop 0 η ⟨E, η⟩ m (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (fun _ => m))
    (H : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (gp : ℝ≥0 → Λ → ℂ) (hH : ∀ u, (H u).IsHermitian ∧ IsRangeOne (H u))
    (hH0 : H 0 = 0) (hrel : RelF S (cellAverage (M6.singletonGrid Λ)) Cpr q CH Cpos Cmom Cop b A n E η m CqR H gp) (s : ℝ≥0)
    (hL : LiveAt S Cpr q CH Cpos Cmom Cop b A n E η m H gp s) :
    relError S (1 - s) (realT (cellAverage (M6.singletonGrid Λ)) s E (gp s)) (xPlus S H ⟨E, η⟩ gp s) ≤
      ENNReal.ofReal (Cq * (M : ℝ) ^ (-0.516 : ℝ) * (1 + Real.log M)) := by
  subst hη
  obtain ⟨hg0, hG0⟩ := omega_start hM hSnorm hS0 hS1 le_rfl hm hcT hθ0 hθ1 hsmall hθ hstop hstart H gp hH0 hL
  obtain ⟨K, hK, hKs, hsK, hcmp⟩ := omega_steps (𝒬 := cellAverage (M6.singletonGrid Λ)) le_rfl hCb hrel hL
  have hvr' : vStarReal E = m.im := by rw [hmE]; rfl
  rw [hvr'] at hRC hE
  have hP : 0 ≤ (M : ℝ) ^ (-0.516 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hb := rel_live hRC hE hCrc hκ hvr hθ0 hθ1 (mul_nonneg hCqR hP) hc₀ hθκ hmm hM H gp s K hKs hsK
    ((hL s le_rfl).2.1 rfl) hg0 hG0
    (fun u hu => by
      obtain ⟨a1, a2, a3, a4, a5⟩ := hL u hu
      exact (hstop u (H u) (gp u) u.2 a1 a2 a3 (hH u).1 (hH u).2 a4 a5).2.2.1)
    (fun u hu x => ((hL u hu).2.2.2.2.2.2.2.1 x).trans hθ)
    (fun u hu => (hL u hu).2.2.2.2.2.1.trans (ENNReal.ofReal_le_ofReal hθ))
    (fun u hu => ⟨((hL u hu).2.2.2.2.2.2.1 rfl).1,
      ((hL u hu).2.2.2.2.2.2.1 rfl).2.trans (ENNReal.ofReal_le_ofReal hθ)⟩)
    (fun j hj u h1 h2 h3 => ⟨(hcmp j hj u h1 h2 h3).2.1, (hcmp j hj u h1 h2 h3).2.2 rfl⟩)
  rw [realT_eq, ← hmE]
  refine hb.trans (ENNReal.ofReal_le_ofReal ?_)
  have e : CqR * (M : ℝ) ^ (-0.516 : ℝ) + CqR * (M : ℝ) ^ (-0.516 : ℝ) / κ =
      (CqR * (1 + 1 / κ)) * (M : ℝ) ^ (-0.516 : ℝ) := by ring
  rw [e]
  refine chain_arith hCrc (Real.log_nonneg (by exact_mod_cast hM)) hK
    (mul_nonneg (mul_nonneg hCqR (by positivity)) hP) ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hCq hP

end QD.M6DistanceClaim
