module

public import QD.Proofs.Everylength.Assembly

/-!
# The union bound of Proposition 12.4: the data at `s_J` outside an event of probability `(n+M)^{-D}`

Paper: proof of Proposition 12.4. Below the length `L_0^{100/ν₀}` the short bounds are applied at `s_J`; above it they are
applied at `s_{L_0}` and continued to `s_J`.
-/

public section

open MeasureTheory
open scoped Matrix ComplexConjugate NNReal ENNReal

namespace QD.Everylength

variable {Λ : Finset (Fin 3 → ℤ)} {M n : ℕ} {S : Matrix Λ Λ ℝ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {H : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {bexp ν₀ Cpr q D Cq C₂ c₁ C₁ K Cdist C μ₀ Cg c₀ Cm CN cN e : ℝ}
  {Cemp J E η : ℝ} {sJ : ℝ≥0}

/-- The data at `s_J` for all branch solutions, and existence of one. -/
@[expose] def Data (S : Matrix Λ Λ ℝ) (Cpr q ν₀ Cemp J s E η : ℝ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  (∃ g, Br H S s E η g) ∧ ∀ g, Br H S s E η g → Pt S Cpr q ν₀ Cemp J ((M : ℝ) ^ (-0.475 : ℝ)) s E η H g

/-- The initial estimate at the length `L₀`, from the short bounds at `s_{L₀}`. -/
lemma init_of_raw {δ : ℝ} (L : Large M bexp ν₀ Cpr q D Cq C₂ c₁ C₁ K Cdist C μ₀ δ e Cg c₀ Cm CN)
    (hν : 0 < ν₀) (hCpr : 1 ≤ Cpr) (hq : 4 ≤ q) (hCq : 0 < Cq) (hc₁ : 0 < c₁)
    (hemp : C₁ + 1 ≤ Cemp) (hemp' : 2 * c₁⁻¹ ≤ Cemp) (hη : 0 ≤ η)
    (hηL : η ≤ ((M : ℝ) ^ bexp) ^ (-10 : ℝ)) {s : ℝ} (hs : s = timeOf ((M : ℝ) ^ bexp))
    {A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hA : A.IsHermitian) (hr : IsRangeOne A) {g : Λ → ℂ} (hg : Br A S s E η g)
    (R : Raw S Cpr q Cq C₂ c₁ C₁ s E η A g) :
    Init S Cpr ν₀ Cemp q ((M : ℝ) ^ bexp) ((M : ℝ) ^ (-0.48 : ℝ)) E η A := by
  subst hs
  have F := fits_of_large L hν hCpr hq hCq hc₁ hemp hemp' le_rfl hη hηL
    (le_refl ((M : ℝ) ^ (-0.48 : ℝ)))
  have Pd := R.pt F
  have hμ : (0 : ℝ) ≤ (M : ℝ) ^ (-0.48 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hC : 0 ≤ Cpr := zero_le_one.trans hCpr
  have hq0 : 0 ≤ q := by linarith
  unfold Init
  split_ifs with h0
  · subst h0
    unfold Br at hg
    rw [ite_eq_right (lt_irrefl _)] at hg
    have hrel := (Pd.rel rfl).2
    rw [one_sub_timeOf] at hrel
    exact Pd.real hA hr hg F.J1 hν.le hC hq0 le_rfl hμ _ hrel
  · have h : 0 < η := lt_of_le_of_ne hη (Ne.symm h0)
    unfold Br at hg
    rw [ite_eq_left h] at hg
    exact Pd.upper hA hr h hg F.J1 hν.le hC hq0 le_rfl hμ

/-- The union bound. -/
theorem data_prob {δ M₁ : ℝ → ℝ} (hH : ∀ s ω, (H s ω).IsHermitian) (hr : ∀ s ω, IsRangeOne (H s ω))
    (L : Large M bexp ν₀ Cpr q D Cq C₂ c₁ C₁ K Cdist C μ₀ (δ (1 / 6)) e Cg c₀ Cm CN)
    (hb : 1000 ≤ bexp) (h3 : 1 ≤ bexp * (0.00003 : ℝ)) (hν : 0 < ν₀) (hν1 : ν₀ ≤ 1) (hCpr : 1 ≤ Cpr) (hq : 4 ≤ q)
    (hD : 0 < D) (hCq : 0 < Cq) (hc₁ : 0 < c₁) (hC : 0 < C) (hCN : 0 < CN) (hK : cN * K ^ 2 = CN + 1)
    (hemp : C₁ + 1 ≤ Cemp) (hemp' : 2 * c₁⁻¹ ≤ Cemp) (hM₁ : M₁ (1 / 6) ≤ M)
    (hn : Real.log ((n : ℝ) + 1) ≤ (M : ℝ) ^ (0.95 : ℝ)) (hJ : (M : ℝ) ^ bexp ≤ J) (hJn : J ≤ n)
    (hsJ : (sJ : ℝ) = timeOf J) (hη : η = 0 ∨ ((n : ℝ) ^ (-2 : ℝ) ≤ η ∧ η ≤ J ^ (-10 : ℝ)))
    (hshort : ∀ (l : ℝ) (sl : ℝ≥0), (M : ℝ) ^ bexp ≤ l → l ≤ J → l ≤ (M : ℝ) ^ (100 * bexp / ν₀ + 1) →
      (sl : ℝ) = timeOf l →
      P {ω | ¬ ((∃ g, Br (H sl ω) S sl E η g) ∧
          ∀ g, Br (H sl ω) S sl E η g → Raw S Cpr q Cq C₂ c₁ C₁ sl E η (H sl ω) g)} ≤
        ENNReal.ofReal (((n : ℝ) + M) ^ (-(D + 1))) + ENNReal.ofReal (((n : ℝ) + M) ^ (-(D + 1))))
    (hlong : ∀ s₀ : ℝ≥0, (s₀ : ℝ) = timeOf ((M : ℝ) ^ bexp) → s₀ ≤ sJ →
      P {ω | Init S Cpr ν₀ Cemp q ((M : ℝ) ^ bexp) ((M : ℝ) ^ (-0.48 : ℝ)) E η (H s₀ ω) ∧
          ¬ ((∃ g, Br (H sJ ω) S sJ E η g) ∧ ∀ g₀ g, Br (H s₀ ω) S s₀ E η g₀ → Br (H sJ ω) S sJ E η g →
            Run S Cpr q ((M : ℝ) ^ bexp) s₀ sJ E η Cdist C ((M : ℝ) ^ (-0.48 : ℝ)) δ M₁ (H s₀ ω) (H sJ ω) g₀ g)} ≤
        ENNReal.ofReal (Real.exp (-(((M : ℝ) ^ bexp) ^ (0.00003 : ℝ)))))
    (hnorm : P {ω | ¬ matOpNorm (H sJ ω) ≤ 27 * K} ≤
      ENNReal.ofReal (CN * (n : ℝ) ^ 3 * Real.exp (CN * M - cN * M * K ^ 2))) :
    P {ω | ¬ Data S Cpr q ν₀ Cemp J sJ E η (H sJ ω)} ≤ ENNReal.ofReal (((n : ℝ) + M) ^ (-D)) := by
  have hM5 : 5 ≤ M := L.M5
  have hM1 : 1 ≤ M := le_trans (by norm_num) hM5
  have hM1' : (1 : ℝ) ≤ M := Nat.one_le_cast.2 hM1
  have hL2 := L.L2
  have hJ2 : 2 ≤ J := hL2.trans hJ
  have hJ0 : 0 < J := by linarith
  have hn2 : (2 : ℝ) ≤ n := hJ2.trans hJn
  have hn1 : 1 ≤ n := by
    have : (1 : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have hx4 : (4 : ℝ) ≤ (n : ℝ) + M := by
    have : (5 : ℝ) ≤ M := by exact_mod_cast hM5
    linarith
  set x : ℝ := ((n : ℝ) + M) ^ (-(D + 1)) with hx
  have hx0 : 0 ≤ x := Real.rpow_nonneg (by linarith) _
  have hfour : ENNReal.ofReal x + ENNReal.ofReal x + ENNReal.ofReal x + ENNReal.ofReal x ≤
      ENNReal.ofReal (((n : ℝ) + M) ^ (-D)) := by
    rw [← ENNReal.ofReal_add hx0 hx0, ← ENNReal.ofReal_add (add_nonneg hx0 hx0) hx0,
      ← ENNReal.ofReal_add (add_nonneg (add_nonneg hx0 hx0) hx0) hx0]
    refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (four_mul_rpow_le hx4))
    rw [← hx]
    ring
  have hηJ : η ≤ J ^ (-10 : ℝ) := hη.elim (fun h => h ▸ Real.rpow_nonneg hJ0.le _) And.right
  have hη0 : 0 ≤ η := hη.elim (fun h => h.ge) fun h => (Real.rpow_nonneg (Nat.cast_nonneg _) _).trans h.1
  have hbig : J ≤ (M : ℝ) ^ (100 * bexp / ν₀ + 1) → P {ω | ¬ Data S Cpr q ν₀ Cemp J sJ E η (H sJ ω)} ≤
      ENNReal.ofReal x + ENNReal.ofReal x := by
    intro h
    refine (measure_mono ?_).trans (hshort J sJ hJ le_rfl h hsJ)
    intro ω hω hraw
    refine hω ⟨hraw.1, fun g hg => ?_⟩
    have F := fits_of_large L hν hCpr hq hCq hc₁ hemp hemp' hJ hη0 hηJ
      (show (M : ℝ) ^ (-0.48 : ℝ) ≤ (M : ℝ) ^ (-0.475 : ℝ) from
        Real.rpow_le_rpow_of_exponent_le hM1' (by norm_num))
    rw [← hsJ] at F
    exact (hraw.2 g hg).pt F
  set l : ℝ := (M : ℝ) ^ bexp with hl
  have hl0 : 0 < l := by linarith
  have hl1 : 1 ≤ l := by linarith
  have hpow : l ^ (100 / ν₀) = (M : ℝ) ^ (100 * bexp / ν₀) := by
    rw [hl, ← Real.rpow_mul (Nat.cast_nonneg _)]
    congr 1
    ring
  by_cases hcase : J < l ^ (100 / ν₀)
  · refine (hbig (hcase.le.trans ?_)).trans (le_trans ?_ hfour)
    · rw [hpow]
      exact Real.rpow_le_rpow_of_exponent_le hM1' (by linarith)
    · rw [add_assoc (ENNReal.ofReal x + ENNReal.ofReal x)]
      exact le_self_add
  have hfar : l ^ (100 / ν₀) ≤ J := le_of_not_gt hcase
  have htl : 0 ≤ timeOf l := by
    have : l ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hl1 (by norm_num)
    unfold timeOf
    linarith
  set s₀ : ℝ≥0 := ⟨timeOf l, htl⟩ with hs₀def
  have hs₀ : (s₀ : ℝ) = timeOf l := rfl
  have hs₀J : s₀ ≤ sJ := by
    rw [← NNReal.coe_le_coe, hs₀, hsJ]
    have : J ^ (-2 : ℝ) ≤ l ^ (-2 : ℝ) := Real.rpow_le_rpow_of_nonpos hl0 hJ (by norm_num)
    unfold timeOf
    linarith
  have hηl : η ≤ l ^ (-10 : ℝ) := hηJ.trans (Real.rpow_le_rpow_of_nonpos hl0 hJ (by norm_num))
  have hlbig : l ≤ (M : ℝ) ^ (100 * bexp / ν₀ + 1) := by
    refine Real.rpow_le_rpow_of_exponent_le hM1' ?_
    have : bexp ≤ 100 * bexp / ν₀ := (le_div_iff₀ hν).2 (by nlinarith)
    linarith
  have h1 := hshort l s₀ le_rfl hJ hlbig hs₀
  have h2 := hlong s₀ hs₀ hs₀J
  have h3' : ENNReal.ofReal (Real.exp (-(l ^ (0.00003 : ℝ)))) ≤ ENNReal.ofReal x := by
    refine ENNReal.ofReal_le_ofReal (exp_le_rpow hM1 hD.le hn L.p1 ?_)
    rw [hl, ← Real.rpow_mul (Nat.cast_nonneg _)]
    exact (Real.rpow_one _).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hM1' h3)
  have h4 : P {ω | ¬ matOpNorm (H sJ ω) ≤ 27 * K} ≤ ENNReal.ofReal x :=
    hnorm.trans (ENNReal.ofReal_le_ofReal (nets_le_rpow hM1 hD.le hn1 hCN hK hn L.p2))
  refine le_trans ?_ hfour
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
    (add_le_add h1 (h2.trans h3'))) h4))
  intro ω hω
  by_contra hnot
  simp only [Set.mem_union, not_or] at hnot
  obtain ⟨⟨hraw, hrun⟩, hnm⟩ := hnot
  have hraw' := not_not.1 hraw
  have hnm' := not_not.1 hnm
  obtain ⟨g₀, hg₀⟩ := hraw'.1
  have R₀ := hraw'.2 g₀ hg₀
  have hInit := init_of_raw L hν hCpr hq hCq hc₁ hemp hemp' hη0 hηl hs₀ (hH s₀ ω) (hr s₀ ω) hg₀ R₀
  have hgood := not_not.1 fun h => hrun ⟨hInit, h⟩
  refine hω ⟨hgood.1, fun g hg => ?_⟩
  exact pt_of_run L hb hν hν1 hCpr hq hC hc₁ hemp hemp' hJ hfar hsJ hη0 hηJ L.dlt hM₁ R₀ hg hnm'
    (hgood.2 g₀ g hg₀ hg)

end QD.Everylength
