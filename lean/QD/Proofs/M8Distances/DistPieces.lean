module

public import QD.Proofs.M8Distances.DistTools
public import QD.Proofs.M8Distances.DistLink
public import QD.Proofs.M8Distances.MeshNext
public import QD.Proofs.M8Distances.RightBlock

/-!
# Lemma 13.8, the strict-bounds step: the end points and the jumps of the distance chain (proof of Lemma 13.8)

* `isCorrectionTime_le_finTime`, `le_finTime_of_mem_meshHorizons`: correction times and horizons are `≤ s_fin`.
* `start_dist_le`: at the left side of `s₀` both distances are `≤ μ₀` (Definition 13.1, uniqueness of the upper
  solution).
* `plus_dist_le`: at a right side `t⁺` the distances are `≤ K + ε_J` if they are `≤ K` at `t⁻`: off the correction times
  `t⁺ = t⁻`, at a correction time by the jump bound against the walk's reference.
* `jump_link_of`: a jump bound against every reference gives the chain's jump link (reference `X⁻`, `distOpp_comm`).
-/

@[expose] public section

open scoped Matrix ComplexConjugate ENNReal Matrix.Norms.L2Operator

namespace QD.M8Distances

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- Correction times are `≤ s_fin`. -/
lemma isCorrectionTime_le_finTime {ℓ ℓin s : ℝ} (hL : 1 ≤ ℓin) (hLℓ : ℓin ≤ ℓ) (h : M8.IsCorrectionTime ℓ ℓin s) :
    s ≤ M8.finTime ℓ := by
  rcases h with rfl | ⟨i, -, hi, rfl⟩ | rfl
  · unfold M8.startTime M8.finTime
    linarith [Real.rpow_le_rpow_of_nonpos (by linarith : (0 : ℝ) < ℓin) hLℓ (by norm_num : (-2 : ℝ) ≤ 0)]
  · unfold M8.finTime
    have h0 : (0 : ℝ) < 2 ^ i * ℓin := by positivity
    linarith [Real.rpow_le_rpow_of_nonpos h0 hi.le (by norm_num : (-2 : ℝ) ≤ 0)]
  · exact le_rfl

/-- Horizons are `≤ s_fin`. -/
lemma le_finTime_of_mem_meshHorizons {ℓ ℓin s : ℝ} {Cm : ℕ} (hL : 1 ≤ ℓin) (hLℓ : ℓin ≤ ℓ)
    (h : s ∈ meshHorizons ℓ ℓin Cm) : s ≤ M8.finTime ℓ := by
  rcases h with ⟨-, h⟩ | h
  · exact h
  · exact isCorrectionTime_le_finTime hL hLℓ h

/-- **The start of the chain**: both distances at the left side of `s₀` are `≤ μ₀`. -/
lemma start_dist_le (hM : 0 < M) {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    {𝒢 : Finpartition Λ} {Cpr qin μ₀ E ℓ ℓin : ℝ} {Λobs : Finset (Fin 3 → ℤ)}
    {Hhat Ytilde : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hL : 1 ≤ ℓin) (hLℓ : ℓin ≤ ℓ)
    (hH : (Hhat (M8.startTime ℓin)).IsHermitian) (hs0 : 0 ≤ M8.startTime ℓin) (hs1 : M8.startTime ℓin ≤ 1)
    (hinit : M8.InitialEstimate (walkMatrix c Λ) (cellAverage 𝒢) Cpr qin μ₀ E ℓ ℓin Λobs (Hhat (M8.startTime ℓin)))
    {j : ℕ} (hj : j ≤ M8.jFin ℓ ℓin) {g : Λ → ℂ}
    (hg : IsUpperSolution (M8.comparisonPathLeft ℓ ℓin Hhat Ytilde (M8.startTime ℓin)) (walkMatrix c Λ)
      (M8.startTime ℓin) (M8.param E ℓ j) g) :
    dW c Λ 𝒢 (M8.param E ℓ j) (M8.startTime ℓin) (traceGap g (fun x => conj (g x)))
        (twoRes (shiftedResolvent (M8.comparisonPathLeft ℓ ℓin Hhat Ytilde (M8.startTime ℓin)) (walkMatrix c Λ)
          (M8.startTime ℓin) (M8.param E ℓ j) g)
          (shiftedResolvent (M8.comparisonPathLeft ℓ ℓin Hhat Ytilde (M8.startTime ℓin)) (walkMatrix c Λ)
          (M8.startTime ℓin) (M8.param E ℓ j) g)ᴴ) ≤ ENNReal.ofReal μ₀ ∧
      sW c Λ (M8.param E ℓ j) (M8.startTime ℓin)
        (twoRes (shiftedResolvent (M8.comparisonPathLeft ℓ ℓin Hhat Ytilde (M8.startTime ℓin)) (walkMatrix c Λ)
          (M8.startTime ℓin) (M8.param E ℓ j) g)
          (shiftedResolvent (M8.comparisonPathLeft ℓ ℓin Hhat Ytilde (M8.startTime ℓin)) (walkMatrix c Λ)
          (M8.startTime ℓin) (M8.param E ℓ j) g)) ≤ μ₀ := by
  rw [QD.Lib.M8Path.comparisonPathLeft_startTime hL hLℓ] at hg ⊢
  obtain ⟨g', hg', hcl⟩ := hinit.2 j hj
  obtain rfl : g = g' := QD.Lib.UpperUniqueHermitian.upperSolution_unique hM hH hc hdeg hs0 hs1 hg hg'
  exact ⟨hcl.2.1, hcl.2.2.1⟩

/-- **The right side from the left side.** -/
lemma plus_dist_le {c : Cond} {𝒢 : Finpartition Λ} {ℓ ℓin K εJ t : ℝ} {z : ℂ}
    {Hhat Ytilde : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hL : 1 ≤ ℓin) (hK : 0 ≤ K) (hεJ : 0 ≤ εJ)
    (hex : M8.IsCorrectionTime ℓ ℓin t →
      ∃ gl, IsUpperSolution (M8.comparisonPathLeft ℓ ℓin Hhat Ytilde t) (walkMatrix c Λ) t z gl)
    (hJ : M8.IsCorrectionTime ℓ ℓin t →
      ∀ gl, IsUpperSolution (M8.comparisonPathLeft ℓ ℓin Hhat Ytilde t) (walkMatrix c Λ) t z gl →
      ∀ gr, IsUpperSolution (M8.comparisonPath ℓ ℓin Hhat Ytilde t) (walkMatrix c Λ) t z gr →
        (∀ (w : Λ → ℂ) (K' : Matrix Λ Λ ℂ),
          distOpp (walkMatrix c Λ) (cellAverage 𝒢) (1 - t) (specGap z (conj z))
              (vStarPair (scStieltjes z) (scStieltjes (conj z))) (traceGap gr (fun x => conj (gr x)))
              (twoRes (shiftedResolvent (M8.comparisonPath ℓ ℓin Hhat Ytilde t) (walkMatrix c Λ) t z gr)
                (shiftedResolvent (M8.comparisonPath ℓ ℓin Hhat Ytilde t) (walkMatrix c Λ) t z gr)ᴴ) w K' ≤
            distOpp (walkMatrix c Λ) (cellAverage 𝒢) (1 - t) (specGap z (conj z))
              (vStarPair (scStieltjes z) (scStieltjes (conj z))) (traceGap gl (fun x => conj (gl x)))
              (twoRes (shiftedResolvent (M8.comparisonPathLeft ℓ ℓin Hhat Ytilde t) (walkMatrix c Λ) t z gl)
                (shiftedResolvent (M8.comparisonPathLeft ℓ ℓin Hhat Ytilde t) (walkMatrix c Λ) t z gl)ᴴ) w K' +
              ENNReal.ofReal εJ) ∧
        ∀ K' : Matrix Λ Λ ℂ,
          distSame (1 - t) z.im (twoRes (shiftedResolvent (M8.comparisonPath ℓ ℓin Hhat Ytilde t) (walkMatrix c Λ) t z gr)
              (shiftedResolvent (M8.comparisonPath ℓ ℓin Hhat Ytilde t) (walkMatrix c Λ) t z gr)) K' ≤
            distSame (1 - t) z.im
              (twoRes (shiftedResolvent (M8.comparisonPathLeft ℓ ℓin Hhat Ytilde t) (walkMatrix c Λ) t z gl)
                (shiftedResolvent (M8.comparisonPathLeft ℓ ℓin Hhat Ytilde t) (walkMatrix c Λ) t z gl)) K' + εJ)
    (hleft : ∀ gl, IsUpperSolution (M8.comparisonPathLeft ℓ ℓin Hhat Ytilde t) (walkMatrix c Λ) t z gl →
      dW c Λ 𝒢 z t (traceGap gl (fun x => conj (gl x)))
          (twoRes (shiftedResolvent (M8.comparisonPathLeft ℓ ℓin Hhat Ytilde t) (walkMatrix c Λ) t z gl)
            (shiftedResolvent (M8.comparisonPathLeft ℓ ℓin Hhat Ytilde t) (walkMatrix c Λ) t z gl)ᴴ) ≤
          ENNReal.ofReal K ∧
        sW c Λ z t (twoRes (shiftedResolvent (M8.comparisonPathLeft ℓ ℓin Hhat Ytilde t) (walkMatrix c Λ) t z gl)
          (shiftedResolvent (M8.comparisonPathLeft ℓ ℓin Hhat Ytilde t) (walkMatrix c Λ) t z gl)) ≤ K)
    {g : Λ → ℂ} (hg : IsUpperSolution (M8.comparisonPath ℓ ℓin Hhat Ytilde t) (walkMatrix c Λ) t z g) :
    dW c Λ 𝒢 z t (traceGap g (fun x => conj (g x)))
        (twoRes (shiftedResolvent (M8.comparisonPath ℓ ℓin Hhat Ytilde t) (walkMatrix c Λ) t z g)
          (shiftedResolvent (M8.comparisonPath ℓ ℓin Hhat Ytilde t) (walkMatrix c Λ) t z g)ᴴ) ≤
        ENNReal.ofReal (K + εJ) ∧
      sW c Λ z t (twoRes (shiftedResolvent (M8.comparisonPath ℓ ℓin Hhat Ytilde t) (walkMatrix c Λ) t z g)
        (shiftedResolvent (M8.comparisonPath ℓ ℓin Hhat Ytilde t) (walkMatrix c Λ) t z g)) ≤ K + εJ := by
  by_cases ht : M8.IsCorrectionTime ℓ ℓin t
  · obtain ⟨gl, hgl⟩ := hex ht
    obtain ⟨h1, h2⟩ := hJ ht gl hgl g hg
    obtain ⟨k1, k2⟩ := hleft gl hgl
    refine ⟨(h1 _ _).trans ?_, (h2 _).trans (by unfold sW at k2; linarith)⟩
    rw [ENNReal.ofReal_add hK hεJ]
    exact add_le_add k1 le_rfl
  · rw [QD.Lib.M8Path.comparisonPath_of_not hL ht] at hg ⊢
    obtain ⟨k1, k2⟩ := hleft g hg
    exact ⟨k1.trans (ENNReal.ofReal_le_ofReal (by linarith)), by linarith⟩

/-- **The jump link** from a jump bound against every reference. -/
lemma jump_link_of {n : Type*} [Fintype n] [DecidableEq n] {S : Matrix n n ℝ} {𝒬 : Matrix n n ℂ} {τ η εJ : ℝ}
    {Δ vs : ℂ} {vl vr : n → ℂ} {Xl Xr Yl Yr : Matrix n n ℂ}
    (h1 : ∀ (w : n → ℂ) (K' : Matrix n n ℂ),
      distOpp S 𝒬 τ Δ vs vr Xr w K' ≤ distOpp S 𝒬 τ Δ vs vl Xl w K' + ENNReal.ofReal εJ)
    (h2 : ∀ K' : Matrix n n ℂ, distSame τ η Yr K' ≤ distSame τ η Yl K' + εJ) :
    distOpp S 𝒬 τ Δ vs vl Xl vr Xr ≤ ENNReal.ofReal εJ ∧ distSame τ η Yl Yr ≤ εJ := by
  refine ⟨?_, ?_⟩
  · have h := h1 vl Xl
    rw [QD.Lib.distOpp_self, zero_add] at h
    rwa [QD.Lib.distOpp_comm]
  · have h := h2 Yl
    have e0 : distSame τ η Yl Yl = 0 := by
      simp only [distSame, sub_self]
      exact mul_eq_zero_of_right _ (norm_zero (E := Matrix n n ℂ))
    have e1 : distSame τ η Yl Yr = distSame τ η Yr Yl := by
      have hm : ∀ A : Matrix n n ℂ, matOpNorm A = ‖A‖ := fun _ => rfl
      simp only [distSame, hm]
      rw [norm_sub_rev]
    rw [e0, zero_add] at h
    rwa [e1]

end QD.M8Distances
