module

public import QD.Proofs.Schatten.Forcing
public import QD.Lib.BlockTools
public import QD.Defs.M3.Families
public import QD.Defs.M2.Ito

/-!
# Small facts connecting the inputs of Lemma 8.18 to the helpers

The orientation `G^*` of the noise and of the bracket, the duality for the linear term, the denominators with jumps, the lengths
`R = L^{ν₀}` and `h(t) = (1 - t + η)^{-1/2}`, and a sum over the orders of the families.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace QD.Schatten

open QD.Lib.SchattenNorm

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma ori_neg_mul (adj : Bool) (G V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    (if adj then (-(G * V * G))ᴴ else -(G * V * G)) =
      -((if adj then Gᴴ else G) * (if adj then Vᴴ else V) * (if adj then Gᴴ else G)) := by
  cases adj
  · simp
  · simp [conjTranspose_mul, Matrix.mul_assoc]

lemma displace_conj_sandwich (γ : ℕ → ℝ) (j : Fin 3 → ℕ) (X Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    orbDisplaceNorm γ j Xᴴ * Z * (orbDisplaceNorm γ j Xᴴ)ᴴ = (orbDisplaceNorm γ j X)ᴴ * Z * orbDisplaceNorm γ j X ∧
      (orbDisplaceNorm γ j Xᴴ)ᴴ * Z * orbDisplaceNorm γ j Xᴴ = orbDisplaceNorm γ j X * Z * (orbDisplaceNorm γ j X)ᴴ := by
  rw [QD.Lib.orbDisplaceNorm_conjTranspose]
  have hs : star ((-1 : ℂ) ^ multiIndexAbs j) * (-1) ^ multiIndexAbs j = 1 := by
    rw [star_pow, star_neg, star_one, ← mul_pow]
    simp
  have hs' : (-1 : ℂ) ^ multiIndexAbs j * star ((-1 : ℂ) ^ multiIndexAbs j) = 1 := by
    rw [mul_comm, hs]
  simp only [conjTranspose_smul, conjTranspose_conjTranspose, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs, hs',
    one_smul, and_self]

/-- The bracket of Lemma 6.5 in the orientation `G^*`: the two orders are exchanged. -/
lemma bracket_ori {ι : Type} [Fintype ι] (adj : Bool) (S : Matrix Λ Λ ℝ) (γ : ℕ → ℝ) (C : ℝ)
    (V : ι → Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (hV : ∀ j : Fin 3 → ℕ, ∀ Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, Z.PosSemidef →
      (((C * (γ (multiIndexAbs j) ^ 2)⁻¹ : ℝ) : ℂ) • orbDiag (cplx S *ᵥ siteTraces Z) -
        ∑ i, orbDisplaceNorm γ j (V i) * Z * (orbDisplaceNorm γ j (V i))ᴴ).PosSemidef ∧
      (((C * (γ (multiIndexAbs j) ^ 2)⁻¹ : ℝ) : ℂ) • orbDiag (cplx S *ᵥ siteTraces Z) -
        ∑ i, (orbDisplaceNorm γ j (V i))ᴴ * Z * orbDisplaceNorm γ j (V i)).PosSemidef)
    (j : Fin 3 → ℕ) (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (hZ : Z.PosSemidef) :
    (((C * (γ (multiIndexAbs j) ^ 2)⁻¹ : ℝ) : ℂ) • orbDiag (cplx S *ᵥ siteTraces Z) -
        ∑ i, orbDisplaceNorm γ j (if adj then (V i)ᴴ else V i) * Z *
          (orbDisplaceNorm γ j (if adj then (V i)ᴴ else V i))ᴴ).PosSemidef ∧
      (((C * (γ (multiIndexAbs j) ^ 2)⁻¹ : ℝ) : ℂ) • orbDiag (cplx S *ᵥ siteTraces Z) -
        ∑ i, (orbDisplaceNorm γ j (if adj then (V i)ᴴ else V i))ᴴ * Z *
          orbDisplaceNorm γ j (if adj then (V i)ᴴ else V i)).PosSemidef := by
  cases adj
  · simpa using hV j Z hZ
  · simp only [ite_true, fun i => (displace_conj_sandwich γ j (V i) Z).1, fun i => (displace_conj_sandwich γ j (V i) Z).2]
    exact ⟨(hV j Z hZ).2, (hV j Z hZ).1⟩

/-- The linear term by duality: `Re Tr(Γ^* X) ≤ ‖Γ‖₁ ‖X‖`. -/
lemma re_trace_le (hSI : QD.SchattenInequalities.Stmt) (Γ X : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    (Γᴴ * X).trace.re ≤ schattenNorm 1 Γ * ‖X‖ := by
  have h5 := (hSI (Λ × Fin M) (Λ × Fin M) (Λ × Fin M)).2.2.2.2.1 Γᴴ X
  rw [(hSI (Λ × Fin M) (Λ × Fin M) (Λ × Fin M)).2.1 1 le_rfl Γ] at h5
  exact (Complex.re_le_norm _).trans h5

lemma proj_left_eq (Λ' : Finset (Fin 3 → ℤ)) (left : Bool) :
    (if left then orbProjSet M Λ' else 1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) = orbProjSet M (if left then Λ' else Λ) := by
  cases left
  · simp [orbProjSet_self]
  · simp

lemma proj_right_eq (Λ' : Finset (Fin 3 → ℤ)) (left : Bool) :
    (if left then 1 else orbProjSet M Λ' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) = orbProjSet M (if left then Λ else Λ') := by
  cases left
  · simp
  · simp [orbProjSet_self]

/-- The denominators with jumps are at least `h̃` from the order one on. -/
lemma le_jumpDenominators {L ht : ℝ} {qstar n : ℕ} (hL : 1 ≤ L) (hht : 1 ≤ ht) (hn : 1 ≤ n) :
    ht ≤ M3.jumpDenominators L ht qstar n := by
  unfold M3.jumpDenominators
  have h1 : ht ≤ ht ^ n := by
    calc ht = ht ^ 1 := (pow_one _).symm
      _ ≤ ht ^ n := pow_le_pow_right₀ hht hn
  have h2 : 1 ≤ L ^ (2 / 10 ^ 8 * (n : ℝ) + 10 * ((n - qstar : ℕ) : ℝ)) := Real.one_le_rpow hL (by positivity)
  have h3 : 1 ≤ ((n.factorial : ℝ) ^ (if qstar < n then 2 else 0)) :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero n))
  have h0 : 0 ≤ ht ^ n := by positivity
  calc ht ≤ ht ^ n := h1
    _ ≤ ht ^ n * L ^ (2 / 10 ^ 8 * (n : ℝ) + 10 * ((n - qstar : ℕ) : ℝ)) := le_mul_of_one_le_right h0 h2
    _ ≤ _ := le_mul_of_one_le_right (by positivity) h3

lemma le_familyDenominators {h hd : ℝ} (hh : 1 ≤ h) (hhd : h ≤ hd) {n : ℕ} (hn : 1 ≤ n) :
    h ≤ M3.familyDenominators hd n := by
  unfold M3.familyDenominators
  calc h ≤ hd := hhd
    _ = hd ^ 1 := (pow_one _).symm
    _ ≤ hd ^ n := pow_le_pow_right₀ (hh.trans hhd) hn

lemma lengthR_facts {L ν₀ : ℝ} (hL : 1 ≤ L) (hν : 0 < ν₀) (hν' : ν₀ ≤ 1 / 10 ^ 16) :
    1 ≤ M3.lengthR L ν₀ ∧ M3.lengthR L ν₀ ^ 4 ≤ L ∧ M3.lengthR L ν₀ ^ 2 ≤ L := by
  have h1 : 1 ≤ M3.lengthR L ν₀ := Real.one_le_rpow hL hν.le
  have h4 : M3.lengthR L ν₀ ^ 4 ≤ L := by
    unfold M3.lengthR
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    calc L ^ (ν₀ * ((4 : ℕ) : ℝ)) ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by push_cast; nlinarith)
      _ = L := Real.rpow_one L
  refine ⟨h1, h4, le_trans ?_ h4⟩
  exact pow_le_pow_right₀ h1 (by norm_num)

lemma heightLength_pos {τ η : ℝ} (h : 0 < τ + η) : 0 < heightLength τ η :=
  Real.rpow_pos_of_pos h _

lemma heightLength_mono {τ τ' η : ℝ} (hpos : 0 < τ' + η) (hle : τ' ≤ τ) : heightLength τ η ≤ heightLength τ' η :=
  Real.rpow_le_rpow_of_nonpos hpos (by linarith) (by norm_num)

lemma heightLength_le_zero {τ η : ℝ} (hτ : 0 < τ) (hη : 0 ≤ η) : heightLength τ η ≤ heightLength τ 0 :=
  Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)

lemma le_sum_map_of_mem {g : ℕ → ℝ} (hg : ∀ q, 0 ≤ g q) {l : List ℕ} {q : ℕ} (hq : q ∈ l) : g q ≤ (l.map g).sum := by
  induction l with
  | nil => simp at hq
  | cons a t ih =>
    rw [List.map_cons, List.sum_cons]
    have ht0 : 0 ≤ (t.map g).sum := List.sum_nonneg (by simpa using fun x _ => hg x)
    rcases List.mem_cons.1 hq with e | e
    · rw [e]
      linarith
    · have := ih e
      linarith [hg a]

lemma weightBound_le {Cw' Cw ht h : ℝ} {q : ℕ} (j : Fin 3 → ℕ) (hq : 1 ≤ q) (hCw' : 0 ≤ Cw') (hCw : Cw' ≤ Cw)
    (hh : 0 < h) (hht : h ≤ ht) :
    0 ≤ M4.weightBound Cw' ht h q j ∧ M4.weightBound Cw' ht h q j ≤ 24 * (1 + Cw) * ht ^ 2 ∧
      (q ≤ multiIndexAbs j → M4.weightBound Cw' ht h q j ≤ 24 * (1 + Cw) * h ^ 2) := by
  unfold M4.weightBound
  set θ := M4.thetaIndex q j with hθ
  have hθ0 : 0 ≤ θ := le_min (by positivity) zero_le_one
  have hht0 : 0 < ht := hh.trans_le hht
  have hP0 : 0 ≤ (ht ^ 2) ^ (1 - θ) * (h ^ 2) ^ θ := by positivity
  have hP : (ht ^ 2) ^ (1 - θ) * (h ^ 2) ^ θ ≤ ht ^ 2 := by
    calc (ht ^ 2) ^ (1 - θ) * (h ^ 2) ^ θ ≤ (ht ^ 2) ^ (1 - θ) * (ht ^ 2) ^ θ :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (pow_le_pow_left₀ hh.le hht 2) hθ0)
            (by positivity)
      _ = ht ^ 2 := by rw [← Real.rpow_add (by positivity)]; simp
  have hc : 0 ≤ 24 * (1 + Cw') := by linarith
  refine ⟨mul_nonneg hc hP0, ?_, fun hqj => ?_⟩
  · calc 24 * (1 + Cw') * ((ht ^ 2) ^ (1 - θ) * (h ^ 2) ^ θ) ≤ 24 * (1 + Cw') * ht ^ 2 :=
          mul_le_mul_of_nonneg_left hP hc
      _ ≤ 24 * (1 + Cw) * ht ^ 2 := by nlinarith [sq_nonneg ht]
  · have h1 : θ = 1 := by
      rw [hθ, M4.thetaIndex]
      apply min_eq_right
      rw [le_div_iff₀ (by positivity), one_mul]
      exact_mod_cast hqj
    rw [h1, sub_self, Real.rpow_zero, Real.rpow_one, one_mul]
    nlinarith [sq_nonneg h]

lemma norm_wdisp_le {Wf : Λ → ℝ} {R : ℝ} (hR : 0 ≤ R) (hW : ∀ x, Wf x ≤ R) (γ : ℕ → ℝ) (j : Fin 3 → ℕ)
    (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : ‖wdisp Wf γ j A‖ ≤ R * ‖orbDisplaceNorm γ j A‖ := by
  unfold wdisp
  have h1 := norm_whalf_le (M := M) hW
  calc ‖whalf Wf * orbDisplaceNorm γ j A * whalf Wf‖ ≤ ‖whalf (M := M) Wf‖ * ‖orbDisplaceNorm γ j A‖ * ‖whalf (M := M) Wf‖ := by
        refine (Matrix.l2_opNorm_mul _ _).trans ?_
        exact mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ √R * ‖orbDisplaceNorm γ j A‖ * √R := by gcongr
    _ = R * ‖orbDisplaceNorm γ j A‖ := by
        rw [mul_comm, ← mul_assoc, Real.mul_self_sqrt hR]

lemma norm_displace_ori (adj : Bool) (γ : ℕ → ℝ) (k : Fin 3 → ℕ) (X : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    ‖orbDisplaceNorm γ k (if adj then Xᴴ else X)‖ = ‖orbDisplaceNorm γ k X‖ := by
  cases adj
  · rfl
  · simp only [ite_true]
    rw [QD.Lib.orbDisplaceNorm_conjTranspose, norm_smul, Matrix.l2_opNorm_conjTranspose]
    simp

lemma sqrt_sum_smul {n ι : Type} [Fintype n] [Fintype ι] (c : ℂ) (X : ι → Matrix n n ℂ) (u v : n → ℂ) :
    √(∑ i, ‖star u ⬝ᵥ ((c • X i) *ᵥ v)‖ ^ 2) = ‖c‖ * √(∑ i, ‖star u ⬝ᵥ (X i *ᵥ v)‖ ^ 2) := by
  have e : ∀ i, ‖star u ⬝ᵥ ((c • X i) *ᵥ v)‖ ^ 2 = ‖c‖ ^ 2 * ‖star u ⬝ᵥ (X i *ᵥ v)‖ ^ 2 := by
    intro i
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, norm_mul, mul_pow]
  rw [Finset.sum_congr rfl fun i _ => e i, ← Finset.mul_sum, Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]

end QD.Schatten
