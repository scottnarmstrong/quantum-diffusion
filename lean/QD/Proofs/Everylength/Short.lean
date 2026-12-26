module

public import QD.Proofs.Everylength.Facts
public import QD.Lib.SiteFacts

/-!
# From the bounds of Proposition 10.1, Proposition 10.3 and (10.3) at one time to the data

Paper: proof of Proposition 12.4 (Step 1), used again at `s_{L_0}` in Step 2.
-/

@[expose] public section

open scoped Matrix ComplexConjugate ENNReal ComplexOrder

namespace QD.Everylength

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- What Proposition 10.1 and Proposition 10.3 give for one branch solution `g` at the time `s`, with
`h = h(s)`. -/
structure Raw (S : Matrix Λ Λ ℝ) (Cpr q Cq C₂ c₁ C₁ s E η : ℝ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (g : Λ → ℂ) : Prop where
  trval : ∀ x, g x = siteTrace (shiftedResolvent H S s ⟨E, η⟩ g) x
  norm : matOpNorm H ≤ C₂
  blk : ∀ x y, matOpNorm (block (shiftedResolvent H S s ⟨E, η⟩ g) x y) ≤
    Cq * profile Cpr q (heightLength (1 - s) η) x.1 y.1
  trace : ∀ x, ‖g x - mc E η‖ ≤ Cq * (M : ℝ) ^ (-0.5 : ℝ)
  opp : distFromWalk S (cellAverage (M6.singletonGrid Λ)) s ⟨E, η⟩ (conj (⟨E, η⟩ : ℂ)) (mc E η) (conj (mc E η)) g
      (fun x => conj (g x))
      (twoRes (shiftedResolvent H S s ⟨E, η⟩ g) (shiftedResolvent H S s ⟨E, η⟩ g)ᴴ) ≤
    ENNReal.ofReal ((M : ℝ) ^ (-0.49 : ℝ))
  xx : ∀ x y, ‖(twoRes (shiftedResolvent H S s ⟨E, η⟩ g) (shiftedResolvent H S s ⟨E, η⟩ g) -
      walkKernel S s (mc E η) (mc E η)) x y‖ ≤
    Cq * (M : ℝ) ^ (-0.5 : ℝ) * M6.sqProfile Cpr q (heightLength (1 - s) η) x.1 y.1
  disp : ∀ i : Fin 3, displacementError (1 - s) η i
      (twoRes (shiftedResolvent H S s ⟨E, η⟩ g) (shiftedResolvent H S s ⟨E, η⟩ g)ᴴ)
      (walkKernel S s (mc E η) (conj (mc E η))) ≤ (M : ℝ) ^ (-0.47 : ℝ)
  rel : η = 0 → IsUnit (1 + ((1 - s : ℝ) : ℂ) •
        (twoRes (shiftedResolvent H S s ⟨E, η⟩ g) (shiftedResolvent H S s ⟨E, η⟩ g)ᴴ * (1 - cplx S))) ∧
      relError S (1 - s) (realT (cellAverage (M6.singletonGrid Λ)) s E g)
          (twoRes (shiftedResolvent H S s ⟨E, η⟩ g) (shiftedResolvent H S s ⟨E, η⟩ g)ᴴ) ≤
        ENNReal.ofReal ((M : ℝ) ^ (-0.49 : ℝ))
  diag : ∀ x,
    (matImPart (block (shiftedResolvent H S s ⟨E, η⟩ g) x x) - ((c₁ : ℝ) : ℂ) • 1).PosSemidef ∧
    (((C₁ : ℝ) : ℂ) • 1 - matImPart (block (shiftedResolvent H S s ⟨E, η⟩ g) x x)).PosSemidef ∧
    matOpNorm (block (shiftedResolvent H S s ⟨E, η⟩ g) x x) ≤ C₁

/-- A lower Loewner bound may be decreased. -/
lemma posSemidef_sub_smul_mono {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} {c r : ℝ}
    (h : (A - (c : ℂ) • 1).PosSemidef) (hr : r ≤ c) : (A - (r : ℂ) • 1).PosSemidef := by
  have h1 : ((((c - r : ℝ)) : ℂ) • (1 : Matrix n n ℂ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (Complex.zero_le_real.2 (sub_nonneg.2 hr))
  have e : A - (r : ℂ) • 1 = (A - (c : ℂ) • 1) + (((c - r : ℝ)) : ℂ) • 1 := by
    push_cast
    module
  rw [e]
  exact h.add h1

/-- An upper Loewner bound may be increased. -/
lemma posSemidef_smul_sub_mono {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} {C R : ℝ}
    (h : ((C : ℂ) • 1 - A).PosSemidef) (hR : C ≤ R) : ((R : ℂ) • 1 - A).PosSemidef := by
  have h1 : ((((R - C : ℝ)) : ℂ) • (1 : Matrix n n ℂ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (Complex.zero_le_real.2 (sub_nonneg.2 hR))
  have e : (R : ℂ) • 1 - A = ((C : ℂ) • 1 - A) + (((R - C : ℝ)) : ℂ) • 1 := by
    push_cast
    module
  rw [e]
  exact h.add h1

/-- Loewner bounds on a diagonal block give the bounds on `Im g` and its inverse. -/
lemma inv_im_of_loewner (hM : 1 ≤ M) {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : Λ → ℂ}
    (hg : ∀ x, g x = siteTrace G x) {a b C : ℝ} (ha : C⁻¹ ≤ a) (hb : b ≤ C) (hC : 0 < C) (x : Λ)
    (h1 : (matImPart (block G x x) - ((a : ℝ) : ℂ) • 1).PosSemidef)
    (h2 : (((b : ℝ) : ℂ) • 1 - matImPart (block G x x)).PosSemidef) : 0 < (g x).im ∧ ((g x).im)⁻¹ ≤ C := by
  have h := QD.Lib.SiteFacts.im_siteTrace_bounds hM (R := C) (block G x x) (posSemidef_sub_smul_mono h1 ha)
    (posSemidef_smul_sub_mono h2 hb)
  have hgx : g x = (M : ℂ)⁻¹ * ∑ a, block G x x a a := hg x
  rw [← hgx] at h
  have h0 : 0 < (g x).im := (inv_pos.2 hC).trans_le h.1
  exact ⟨h0, (inv_le_comm₀ h0 hC).2 h.1⟩

variable {S : Matrix Λ Λ ℝ} {Cpr q Cq C₂ c₁ C₁ s E η : ℝ} {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : Λ → ℂ}

/-- The numerical conditions under which the bounds at the time `s` are data at the length `J` with error `μ`. -/
structure Fits (M : ℕ) (Cpr q Cq C₂ c₁ C₁ s η ν₀ Cemp J μ : ℝ) : Prop where
  J1 : 1 ≤ J
  ν : 0 ≤ ν₀
  M1 : 1 ≤ M
  Cpr1 : 1 ≤ Cpr
  q4 : 4 ≤ q
  base : 0 < 1 - s + η
  h1 : 1 ≤ heightLength (1 - s) η
  hJ : heightLength (1 - s) η ≤ J
  c1 : 0 < c₁
  Cq0 : 0 ≤ Cq
  C2 : C₂ ≤ J ^ ν₀
  Cq2 : Cq ≤ J ^ (ν₀ / 2)
  emp1 : c₁⁻¹ ≤ Cemp
  emp2 : C₁ ≤ Cemp
  emp0 : 0 < Cemp
  big1 : c₁⁻¹ ≤ J ^ ν₀
  big2 : C₁ ≤ J ^ ν₀
  err1 : Cq * (M : ℝ) ^ (-0.5 : ℝ) ≤ μ
  err2 : 54 * (Cpr * q) ^ 2 * (Cq * (M : ℝ) ^ (-0.5 : ℝ)) ≤ μ
  err3 : (M : ℝ) ^ (-0.49 : ℝ) ≤ μ
  err4 : (M : ℝ) ^ (-0.47 : ℝ) ≤ 1 / 6

lemma Raw.pt (R : Raw S Cpr q Cq C₂ c₁ C₁ s E η H g) {ν₀ Cemp J μ : ℝ}
    (F : Fits M Cpr q Cq C₂ c₁ C₁ s η ν₀ Cemp J μ) : Pt S Cpr q ν₀ Cemp J μ s E η H g := by
  have hJ0 : 0 < J := one_pos.trans_le F.J1
  have hh0 : 0 < heightLength (1 - s) η := one_pos.trans_le F.h1
  have hC0 : 0 < Cpr := one_pos.trans_le F.Cpr1
  have hq0 : 0 < q := by linarith [F.q4]
  have hR0 : 0 < J ^ ν₀ := Real.rpow_pos_of_pos hJ0 _
  have hinv : (J ^ ν₀)⁻¹ ≤ c₁ := inv_le_of_inv_le₀ F.c1 F.big1
  have hμ : 0 ≤ μ := (Real.rpow_nonneg (Nat.cast_nonneg M) _).trans F.err3
  have hL : 1 ≤ Cpr * q * heightLength (1 - s) η := by
    have h4 : (1 : ℝ) ≤ q := by linarith [F.q4]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le F.Cpr1 h4) F.h1
  refine ⟨R.norm.trans F.C2, fun x => ⟨?_, ?_⟩, fun x y => (R.blk x y).trans ?_,
    fun x => (R.diag x).2.2.trans F.emp2, fun x => ?_, fun x => (R.trace x).trans F.err1,
    R.opp.trans (ENNReal.ofReal_le_ofReal F.err3), ?_, fun i => (R.disp i).trans F.err4, fun h => ?_⟩
  · exact posSemidef_sub_smul_mono (R.diag x).1 hinv
  · exact posSemidef_smul_sub_mono (R.diag x).2.1 F.big2
  · exact mul_le_mul F.Cq2 (profile_mono_length hC0 hq0 hh0 F.hJ _ _)
      (profile_nonneg' hC0.le hq0.le hh0.le _ _) (Real.rpow_nonneg hJ0.le _)
  · exact inv_im_of_loewner F.M1 R.trval (inv_le_of_inv_le₀ F.c1 F.emp1) F.emp2 F.emp0 x (R.diag x).1 (R.diag x).2.1
  · exact (distSame_le_of_sqProfile F.base hL (by linarith [F.q4])
      (mul_nonneg F.Cq0 (Real.rpow_nonneg (Nat.cast_nonneg M) _)) _ _ R.xx).trans F.err2
  · exact ⟨(R.rel h).1, (R.rel h).2.trans (ENNReal.ofReal_le_ofReal F.err3)⟩

end QD.Everylength
