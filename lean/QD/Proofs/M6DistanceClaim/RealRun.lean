module

public import QD.Proofs.M6DistanceClaim.Chain
public import QD.Defs.M1.Shifted
public import QD.Lib.Transforms
public import QD.Lib.Cplx

/-!
# `M6DistanceClaim`: the relative error along the chain at `η = 0`

At `η = 0` the data are real conjugate pairs. Corollary 5.12 at the doubling times bounds the relative error at the
end by its value at zero, which vanishes, plus the comparisons of Lemma 10.7 and the differences of the transforms at the
junctions; its hypotheses hold by the bounds on the distance and the relative error and clause (E) of Proposition 5.9
(§10.4).
-/

@[expose] public section

open scoped Matrix ENNReal Matrix.Norms.L2Operator

namespace QD.M6DistanceClaim

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- The good data of Corollary 5.12 at the time `t`: the transfer is defined and `ε + ‖T - 1‖ ≤ c₀`. -/
def RGood (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (vs : ℂ) (c₀ t : ℝ) (w : Λ → ℂ) (Z : Matrix Λ Λ ℂ) : Prop :=
  IsUnit (1 + ((1 - t : ℝ) : ℂ) • (Z * (1 - cplx S))) ∧
    relError S (1 - t) (transformT 𝒬 (1 - t) 0 vs w) Z + ENNReal.ofReal (matOpNorm (transformT 𝒬 (1 - t) 0 vs w - 1)) ≤
      ENNReal.ofReal c₀

/-- Corollary 5.12 for fixed `S`, `𝒬`, `v_*`. -/
def RealChainProp (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (vs : ℂ) (c₀ C : ℝ) : Prop :=
  ∀ (k : ℕ) (ss : ℕ → ℝ) (v : ℕ → Λ → ℝ) (X : ℕ → Matrix Λ Λ ℝ),
    0 ≤ ss 0 → (∀ j < k, ss j ≤ ss (j + 1)) → ss k < 1 →
    (∀ j ≤ k, (∀ x, 0 < v j x) ∧ (∀ x y, 0 ≤ X j x y) ∧
      WardPair S (1 - ss j) 0 (fun x => (v j x : ℂ)) (cplx (X j))) →
    RGood S 𝒬 vs c₀ (ss 0) (fun x => (v 0 x : ℂ)) (cplx (X 0)) →
    (∀ j, 1 ≤ j → j ≤ k → RGood S 𝒬 vs c₀ (ss j) (fun x => (v j x : ℂ)) (cplx (X j)) ∧
      RGood S 𝒬 vs c₀ (ss j) (fun x => (v (j - 1) x : ℂ)) (continuation S (ss j - ss (j - 1)) (cplx (X (j - 1))))) →
    relError S (1 - ss k) (transformT 𝒬 (1 - ss k) 0 vs fun x => (v k x : ℂ)) (cplx (X k)) ≤
      relError S (1 - ss 0) (transformT 𝒬 (1 - ss 0) 0 vs fun x => (v 0 x : ℂ)) (cplx (X 0)) +
        ENNReal.ofReal C * ∑ j ∈ Finset.Icc 1 k,
          (relNorm (energyForm S (1 - ss j) 0)
              (comparisonC (transformT 𝒬 (1 - ss j) 0 vs fun x => (v j x : ℂ)) (transfer S (1 - ss j) (cplx (X j))) -
                comparisonC (transformT 𝒬 (1 - ss j) 0 vs fun x => (v (j - 1) x : ℂ))
                  (transfer S (1 - ss j) (continuation S (ss j - ss (j - 1)) (cplx (X (j - 1)))))) +
            ENNReal.ofReal (matOpNorm ((transformT 𝒬 (1 - ss j) 0 vs fun x => (v j x : ℂ)) -
              transformT 𝒬 (1 - ss j) 0 vs fun x => (v (j - 1) x : ℂ))))

/-- Clause (E) of Proposition 5.9 for fixed `S`, `𝒬`, `v_*` (its first, second and last conclusions). -/
def EProp (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (vs : ℂ) : Prop :=
  ∀ s s' : ℝ, 0 ≤ s → s ≤ s' → s' < 1 → ∀ (v : Λ → ℝ) (X : Matrix Λ Λ ℝ), (∀ x, 0 < v x) → (∀ x y, 0 ≤ X x y) →
    WardPair S (1 - s) 0 (fun x => (v x : ℂ)) (cplx X) →
    IsUnit (1 + ((1 - s : ℝ) : ℂ) • (cplx X * (1 - cplx S))) →
    relError S (1 - s) (transformT 𝒬 (1 - s) 0 vs fun x => (v x : ℂ)) (cplx X) ≤ 1 →
    IsUnit (1 + ((1 - s' : ℝ) : ℂ) • (continuation S (s' - s) (cplx X) * (1 - cplx S))) ∧
      relError S (1 - s') (transformT 𝒬 (1 - s') 0 vs fun x => (v x : ℂ)) (continuation S (s' - s) (cplx X)) ≤
        relError S (1 - s) (transformT 𝒬 (1 - s) 0 vs fun x => (v x : ℂ)) (cplx X)

/-- The transform of the constant `v_*` is the identity. -/
lemma transformT_const (𝒬 : Matrix Λ Λ ℂ) (τ : ℝ) (vs : ℂ) : transformT 𝒬 τ 0 vs (fun _ => vs) = 1 := by
  unfold transformT
  simp

/-- Two transforms at `Δ = 0` differ by `v_*⁻¹ diag(w - w') 𝒬`. -/
lemma transformT_sub {τ : ℝ} (hτ : τ ≠ 0) {vs : ℂ} (hv : vs ≠ 0) (𝒬 : Matrix Λ Λ ℂ) (w w' : Λ → ℂ) :
    transformT 𝒬 τ 0 vs w - transformT 𝒬 τ 0 vs w' = vs⁻¹ • (Matrix.diagonal (fun x => w x - w' x) * 𝒬) := by
  unfold transformT
  have hc : (τ : ℂ) / (0 + τ * vs) = vs⁻¹ := by
    have : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hτ
    rw [zero_add]
    field_simp
  rw [hc, add_sub_add_left_eq_sub, ← smul_sub, ← Matrix.sub_mul, Matrix.diagonal_sub]
  congr 3
  funext x
  ring

/-- The difference of two transforms at `Δ = 0` is bounded by `‖diag(w - w') 𝒬‖ / κ` for `v_* ≥ κ > 0`. -/
lemma norm_transformT_sub_le {τ : ℝ} (hτ : τ ≠ 0) {vr κ δ : ℝ} (hκ : 0 < κ) (hvr : κ ≤ vr) (𝒬 : Matrix Λ Λ ℂ)
    (w w' : Λ → ℂ) (h : matOpNorm (Matrix.diagonal (fun x => w x - w' x) * 𝒬) ≤ δ) :
    matOpNorm (transformT 𝒬 τ 0 (vr : ℂ) w - transformT 𝒬 τ 0 (vr : ℂ) w') ≤ δ / κ := by
  have hv : (vr : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hκ.trans_le hvr).ne'
  have hm : ∀ A : Matrix Λ Λ ℂ, matOpNorm A = ‖A‖ := fun _ => rfl
  rw [transformT_sub hτ hv, hm, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (hκ.trans_le hvr), inv_mul_eq_div]
  rw [hm] at h
  have hδ : 0 ≤ δ := (norm_nonneg _).trans h
  exact div_le_div₀ hδ h hκ hvr

/-- The relative error of `(v_* 𝟙, Id)` at `τ = 1` vanishes. -/
lemma relError_one (S : Matrix Λ Λ ℝ) (h : IsUnit (1 + ((1 : ℝ) : ℂ) • ((1 : Matrix Λ Λ ℂ) * (1 - cplx S)))) :
    relError S 1 1 1 = 0 := by
  unfold relError refU refF refK comparisonC transfer
  simp only [Complex.ofReal_one, one_smul, one_mul, Matrix.transpose_one, inv_one, mul_one] at h ⊢
  have hB : IsUnit (1 + (1 - cplx S)).det := (Matrix.isUnit_iff_isUnit_det _).1 h
  have e : (1 - cplx S) * (1 - cplx S + 1)⁻¹ = 1 - (1 + (1 - cplx S))⁻¹ := by
    rw [add_comm (1 - cplx S) 1]
    calc (1 - cplx S) * (1 + (1 - cplx S))⁻¹ = (1 + (1 - cplx S) - 1) * (1 + (1 - cplx S))⁻¹ := by
          rw [add_sub_cancel_left]
      _ = _ := by rw [Matrix.sub_mul, Matrix.mul_nonsing_inv _ hB, one_mul]
  rw [e, sub_self]
  exact QD.Lib.Transforms.relNorm_zero _

/-- The data of a step are good: the relative error is at most `δ` and `‖diag(v - v_*) 𝒬‖ ≤ δ`. -/
lemma rgood_of {S : Matrix Λ Λ ℝ} {𝒬 : Matrix Λ Λ ℂ} {vr κ δ c₀ t : ℝ} (hκ : 0 < κ) (hvr : κ ≤ vr) (ht : t < 1)
    (hδ0 : 0 ≤ δ) (hc₀ : δ + δ / κ ≤ c₀) {w : Λ → ℂ} {Z : Matrix Λ Λ ℂ}
    (hU : IsUnit (1 + ((1 - t : ℝ) : ℂ) • (Z * (1 - cplx S))))
    (hrel : relError S (1 - t) (transformT 𝒬 (1 - t) 0 (vr : ℂ) w) Z ≤ ENNReal.ofReal δ)
    (hdiag : matOpNorm (Matrix.diagonal (fun x => w x - (vr : ℂ)) * 𝒬) ≤ δ) :
    RGood S 𝒬 (vr : ℂ) c₀ t w Z := by
  refine ⟨hU, ?_⟩
  have hT : matOpNorm (transformT 𝒬 (1 - t) 0 (vr : ℂ) w - 1) ≤ δ / κ := by
    rw [← transformT_const 𝒬 (1 - t) (vr : ℂ)]
    exact norm_transformT_sub_le (by linarith) hκ hvr 𝒬 w _ hdiag
  calc _ ≤ ENNReal.ofReal δ + ENNReal.ofReal (δ / κ) := add_le_add hrel (ENNReal.ofReal_le_ofReal hT)
    _ = ENNReal.ofReal (δ + δ / κ) := (ENNReal.ofReal_add hδ0 (div_nonneg hδ0 hκ.le)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hc₀

/-- The relative error at the end of the chain, from Corollary 5.12 and clause (E) of Proposition 5.9. -/
lemma real_run {S : Matrix Λ Λ ℝ} {𝒬 : Matrix Λ Λ ℂ} {vr κ c₀ C δ ε : ℝ}
    (hRC : RealChainProp S 𝒬 (vr : ℂ) c₀ C) (hE : EProp S 𝒬 (vr : ℂ)) (hC0 : 0 ≤ C) (hκ : 0 < κ) (hvr : κ ≤ vr)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hε : 0 ≤ ε) (hc₀ : δ + δ / κ ≤ c₀)
    (k : ℕ) (ss : ℕ → ℝ) (v : ℕ → Λ → ℝ) (X : ℕ → Matrix Λ Λ ℝ) (h0 : ss 0 = 0)
    (hmono : ∀ j < k, ss j ≤ ss (j + 1)) (hnn : ∀ j ≤ k, 0 ≤ ss j) (hlt : ∀ j ≤ k, ss j < 1)
    (hdata : ∀ j ≤ k, (∀ x, 0 < v j x) ∧ (∀ x y, 0 ≤ X j x y) ∧
      WardPair S (1 - ss j) 0 (fun x => (v j x : ℂ)) (cplx (X j)))
    (hv0 : v 0 = fun _ => vr) (hX0 : X 0 = 1)
    (hnear : ∀ j ≤ k, IsUnit (1 + ((1 - ss j : ℝ) : ℂ) • (cplx (X j) * (1 - cplx S))) ∧
      relError S (1 - ss j) (transformT 𝒬 (1 - ss j) 0 (vr : ℂ) fun x => (v j x : ℂ)) (cplx (X j)) ≤
        ENNReal.ofReal δ ∧
      matOpNorm (Matrix.diagonal (fun x => (v j x : ℂ) - (vr : ℂ)) * 𝒬) ≤ δ)
    (hcmp : ∀ j, 1 ≤ j → j ≤ k →
      relNorm (energyForm S (1 - ss j) 0)
          (comparisonC (transformT 𝒬 (1 - ss j) 0 (vr : ℂ) fun x => (v j x : ℂ)) (transfer S (1 - ss j) (cplx (X j))) -
            comparisonC (transformT 𝒬 (1 - ss j) 0 (vr : ℂ) fun x => (v (j - 1) x : ℂ))
              (transfer S (1 - ss j) (continuation S (ss j - ss (j - 1)) (cplx (X (j - 1)))))) ≤ ENNReal.ofReal ε ∧
      matOpNorm (Matrix.diagonal (fun x => (v j x : ℂ) - (v (j - 1) x : ℂ)) * 𝒬) ≤ ε) :
    relError S (1 - ss k) (transformT 𝒬 (1 - ss k) 0 (vr : ℂ) fun x => (v k x : ℂ)) (cplx (X k)) ≤
      ENNReal.ofReal (C * (k * (ε + ε / κ))) := by
  have hgood : ∀ j ≤ k, RGood S 𝒬 (vr : ℂ) c₀ (ss j) (fun x => (v j x : ℂ)) (cplx (X j)) := fun j hj =>
    rgood_of hκ hvr (hlt j hj) hδ0 hc₀ (hnear j hj).1 (hnear j hj).2.1 (hnear j hj).2.2
  have key := hRC k ss v X (h0 ▸ le_rfl) hmono (hlt k le_rfl) hdata (hgood 0 (Nat.zero_le _)) fun j hj1 hjk => by
    refine ⟨hgood j hjk, ?_⟩
    have hj' : j - 1 ≤ k := by omega
    have hle : ss (j - 1) ≤ ss j := by
      have := hmono (j - 1) (by omega)
      rwa [Nat.sub_add_cancel hj1] at this
    obtain ⟨d1, d2, d3⟩ := hdata (j - 1) hj'
    obtain ⟨hU, hrel, hdiag⟩ := hnear (j - 1) hj'
    obtain ⟨hU', hrel'⟩ := hE (ss (j - 1)) (ss j) (hnn _ hj') hle (hlt j hjk) (v (j - 1)) (X (j - 1)) d1 d2 d3 hU
      (hrel.trans (ENNReal.ofReal_le_ofReal hδ1 |>.trans_eq ENNReal.ofReal_one))
    exact rgood_of hκ hvr (hlt j hjk) hδ0 hc₀ hU' (hrel'.trans hrel) hdiag
  have h1 : (1 : ℝ) - ss 0 = 1 := by rw [h0, sub_zero]
  have hz : relError S (1 - ss 0) (transformT 𝒬 (1 - ss 0) 0 (vr : ℂ) fun x => (v 0 x : ℂ)) (cplx (X 0)) = 0 := by
    have hU := (hnear 0 (Nat.zero_le _)).1
    rw [hX0] at hU
    rw [hv0, hX0]
    rw [h1] at hU ⊢
    have e : cplx (1 : Matrix Λ Λ ℝ) = 1 := QD.Lib.Cplx.cplx_one
    rw [e] at hU ⊢
    rw [transformT_const]
    exact relError_one S hU
  rw [hz, zero_add] at key
  refine key.trans ?_
  rw [ENNReal.ofReal_mul hC0]
  refine mul_le_mul_right ?_ _
  refine sum_Icc_le fun j hj1 hjk => ?_
  have hT := norm_transformT_sub_le (τ := 1 - ss j) (by linarith [hlt j hjk]) hκ hvr 𝒬 _ _ (hcmp j hj1 hjk).2
  rw [ENNReal.ofReal_add hε (div_nonneg hε hκ.le)]
  exact add_le_add (hcmp j hj1 hjk).1 (ENNReal.ofReal_le_ofReal hT)

end QD.M6DistanceClaim
