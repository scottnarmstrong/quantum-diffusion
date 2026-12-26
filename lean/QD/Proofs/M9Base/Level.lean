module

public import QD.Proofs.M9Base.Endpoint
public import QD.Proofs.M9Base.Transport

/-!
# One datum of level `0`: the union bound of Lemma 14.21

Outside the failure events of Proposition 12.4 at `J = J_0` and at `J_-`, of
Proposition 11.6 started at `J_-` and of Lemma 14.12, the positive branch exists and the conclusions hold.
-/

public section

open MeasureTheory
open scoped Matrix ComplexConjugate ENNReal NNReal Matrix.Norms.L2Operator

namespace QD.M9Base

open QD.Lib.BranchRegularity

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The exponent `4γ₃` is at most `γ₂` and at most `1/(10B)`. -/
lemma gamma3_bounds (p : M9.Params) (hγ2 : 0 < p.γ₂) (hB : 0 < p.B) :
    4 * p.γ₃ ≤ p.γ₂ ∧ 4 * p.γ₃ ≤ p.B⁻¹ * 0.1 := by
  have e : p.γ₃ = 1 / 10 * min p.γ₂ (min (1 / (10 * p.B)) 0.1) := rfl
  have h1 := min_le_left p.γ₂ (min (1 / (10 * p.B)) 0.1)
  have h2 := (min_le_right p.γ₂ (min (1 / (10 * p.B)) 0.1)).trans (min_le_left _ _)
  have e2 : 1 / (10 * p.B) = p.B⁻¹ * 0.1 := by
    rw [show (0.1 : ℝ) = 10⁻¹ by norm_num, one_div, mul_inv, mul_comm]
  have h3 : 0 ≤ p.B⁻¹ * 0.1 := mul_nonneg (inv_nonneg.2 hB.le) (by norm_num)
  rw [e]
  exact ⟨by linarith, by linarith⟩

/-- The union bound for the four failure events. -/
lemma measure_four_le {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) {B1 B2 B3 B4 bad : Set Ω} {u : ℝ} (hu : 0 ≤ u)
    (hsub : bad ⊆ B1 ∪ B2 ∪ B3 ∪ B4) (h1 : P B1 ≤ ENNReal.ofReal u) (h2 : P B2 ≤ ENNReal.ofReal u)
    (h3 : P B3 ≤ ENNReal.ofReal u) (h4 : P B4 ≤ ENNReal.ofReal u) : P bad ≤ ENNReal.ofReal (4 * u) := by
  have e : ENNReal.ofReal (4 * u) = ENNReal.ofReal u + ENNReal.ofReal u + ENNReal.ofReal u + ENNReal.ofReal u := by
    rw [← ENNReal.ofReal_add hu hu, ← ENNReal.ofReal_add (by positivity) hu, ← ENNReal.ofReal_add (by positivity) hu]
    congr 1
    ring
  rw [e]
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add ?_ h4))
  refine (measure_union_le _ _).trans (add_le_add ?_ h3)
  exact (measure_union_le _ _).trans (add_le_add h1 h2)

/-- The antisymmetric part at `J_0` from the continuation error and the antisymmetric part of the continuation. -/
lemma antisym_combine {F Fc : Matrix Λ Λ ℂ} {C J Jm γ₂ g B : ℝ} (hC : 0 ≤ C) (hJm : 1 ≤ Jm) (hB : 0 < B) (hJ : J = Jm ^ B)
    (hga : 4 * g ≤ γ₂) (hgb : 4 * g ≤ B⁻¹ * 0.1) (herr : matOpNorm (F - Fc) ≤ C * Jm ^ (-0.1 : ℝ))
    (hFc : matOpNorm (Fc - Fcᵀ) ≤ J ^ (-γ₂)) : matOpNorm (F - Fᵀ) ≤ (2 * C + 1) * J ^ (-(4 * g)) := by
  have hJm0 : 0 ≤ Jm := by linarith
  have hJ1 : 1 ≤ J := by
    rw [hJ]
    exact Real.one_le_rpow hJm hB.le
  have h1 : ‖F - Fc‖ ≤ C * Jm ^ (-0.1 : ℝ) := by
    rw [← matOpNorm_eq_norm]
    exact herr
  have h2 : ‖Fc - Fcᵀ‖ ≤ J ^ (-γ₂) := by
    rw [← matOpNorm_eq_norm]
    exact hFc
  have h3 : ‖(Fc - F)ᵀ‖ ≤ C * Jm ^ (-0.1 : ℝ) :=
    (QD.Lib.MatrixBasics.norm_transpose_le_self _).trans (by rwa [norm_sub_rev])
  have e : F - Fᵀ = (F - Fc) + (Fc - Fcᵀ) + (Fc - F)ᵀ := by
    rw [Matrix.transpose_sub]
    abel
  have h4 : J ^ (-γ₂) ≤ J ^ (-(4 * g)) := Real.rpow_le_rpow_of_exponent_le hJ1 (neg_le_neg hga)
  have h5 : Jm ^ (-0.1 : ℝ) ≤ J ^ (-(4 * g)) := by
    rw [hJ, ← Real.rpow_mul hJm0]
    refine Real.rpow_le_rpow_of_exponent_le hJm ?_
    have h := mul_le_mul_of_nonneg_left hgb hB.le
    rw [mul_inv_cancel_left₀ hB.ne'] at h
    linarith
  have h6 := mul_le_mul_of_nonneg_left h5 hC
  rw [matOpNorm_eq_norm, e]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  linarith

/-- **The clauses at `J_0`** from the real estimates at `J_0` and `J_-`, the event of Proposition 11.6 and the antisymmetric
part
of the continuation. -/
lemma clauses_of_events {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) [Nonempty Λ]
    (𝒢 𝒢' : Finpartition Λ) (p : M9.Params) {Cpr Cemp J Jm E A μ ε N a C B₃ : ℝ} {n q₁ : ℕ} {Disp : ℝ → Prop}
    (H Hm : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (hΛ : Fintype.card Λ = n ^ 3) (hn : 1 ≤ n)
    (hE : |E| ≤ A) (hA : A < 2) (hμ0 : 0 ≤ μ) (hμv : μ / (√(4 - A ^ 2) / 2) ≤ 1 / 2) (hμa : μ ≤ a)
    (hμs : μ ≤ (M : ℝ) ^ (-Numbers.sameSignExp)) (hCpr : 1 ≤ Cpr) (hq₀ : 0 ≤ p.q₀) (hq₁ : 1 ≤ q₁) (hJm : 1 ≤ Jm)
    (hJmJ : Jm ≤ J) (hν0 : 0 < p.ν₀) (hν8 : 2 * p.ν₀ ≤ 1 / 4) (h2 : 2 ≤ Jm ^ p.ν₀) (hB : 4 ≤ p.B) (hJ : J = Jm ^ p.B)
    (hγ2 : 0 < p.γ₂) (hC : 0 ≤ C) (hN : 0 ≤ N) (hnJ : (n : ℝ) ≤ J ^ B₃)
    (hbig : (Cpr * q₁) ^ ((q₁ : ℝ) / 2) ≤ J) (hq₁big : 8 * (B₃ * (N + 3) + 26) ≤ p.γ₄ * q₁)
    (hCemp : 2 / (√(4 - A ^ 2) / 2) ≤ Cemp) (hDisp : Disp ε)
    (hG : GoodReal (walkMatrix c Λ) Cpr p.ν₀ Cemp p.q₀ J μ 𝒢 E H)
    (hGm : GoodReal (walkMatrix c Λ) Cpr p.ν₀ (Cemp - 1) p.q₀ Jm μ 𝒢' E Hm)
    (hMv : Moved (walkMatrix c Λ) Cpr q₁ p.ν₀ J Jm C E Disp Hm H)
    (hanti : ∀ g : Λ → ℂ, IsPositiveBranch Hm (walkMatrix c Λ) (timeOf Jm) E g →
      matOpNorm
          (continuedTransfer (walkMatrix c Λ) Jm J
              (twoRes (shiftedResolvent Hm (walkMatrix c Λ) (timeOf Jm) (E : ℂ) g)
                (shiftedResolvent Hm (walkMatrix c Λ) (timeOf Jm) (E : ℂ) g)ᴴ) -
            (continuedTransfer (walkMatrix c Λ) Jm J
              (twoRes (shiftedResolvent Hm (walkMatrix c Λ) (timeOf Jm) (E : ℂ) g)
                (shiftedResolvent Hm (walkMatrix c Λ) (timeOf Jm) (E : ℂ) g)ᴴ))ᵀ) ≤ J ^ (-p.γ₂)) :
    ∃ g : Λ → ℂ, IsPositiveBranch H (walkMatrix c Λ) (timeOf J) E g ∧
      M9BaseClauses (walkMatrix c Λ) p Cpr Cemp J n E 𝒢 a a (4 * (2 * C + 1)) ε N H g := by
  obtain ⟨⟨-, -, g, hbr, -, -, hsame, hfac, hrel, -, -⟩, hExtra⟩ := hG
  obtain ⟨htr, hdisp5, hblk⟩ := hExtra g hbr
  obtain ⟨⟨-, -, gm, hbrm, hcrm, hexm, -⟩, -⟩ := hGm
  obtain ⟨hpath, hfar, hdisp, herr⟩ := hMv gm g hbrm hbr
  have hFc := hanti gm hbrm
  have hB0 : 0 < p.B := by linarith
  have hJm0 : 0 < Jm := by linarith
  have hJmpow : ∀ y : ℝ, J ^ y = Jm ^ (p.B * y) := fun y => by rw [hJ, ← Real.rpow_mul hJm0.le]
  have hJ1 : 1 ≤ J := hJm.trans hJmJ
  have hJ0 : 0 < J := by linarith
  obtain ⟨hγ3a, hγ3b⟩ := gamma3_bounds p hγ2 hB0
  have hJB : Jm ^ (2 * p.ν₀) ≤ J ^ (p.ν₀ / 2) := by
    rw [hJmpow]
    refine Real.rpow_le_rpow_of_exponent_le hJm ?_
    have := mul_le_mul_of_nonneg_right hB hν0.le
    linarith
  have hJJm : Jm ≤ J ^ (0.6 : ℝ) := by
    rw [hJmpow]
    have := Real.rpow_le_rpow_of_exponent_le hJm (show (1 : ℝ) ≤ p.B * 0.6 by linarith)
    rwa [Real.rpow_one] at this
  have hanti' := antisym_combine (B := p.B) hC hJm hB0 hJ hγ3a hγ3b herr hFc
  have htail := tails_of_far (B₃ := B₃) (N := N) (γ₄ := p.γ₄) (q₁ := q₁) (Cpr := Cpr) (J := J) (Jm := Jm) (n := n)
    (G := shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g) hΛ hn hCpr hq₁ hJ1 hJm0.le hJmJ hN hnJ hbig hq₁big
    (fun y z => (hfar y z).2)
  refine ⟨g, hbr, ?_⟩
  exact endpoint hc hdeg 𝒢 p H (shiftedResolvent Hm (walkMatrix c Λ) (timeOf Jm) (E : ℂ) gm) g hE hA hμ0 hμv hμa hμs (by linarith)
    hq₀ hJ1 hJm hν0 hν8 h2 hJB hJJm hCemp htr hdisp5 hblk hsame hfac hrel hpath (fun y => (hcrm.2.1 y).1)
    (fun Q hQ hbox => (hexm Q hQ hbox).1) (fun y z => (hfar y z).1) hanti' (le_of_eq (by ring)) htail
    (hdisp ε hDisp)

/-- **The failure probability of the clauses at `J_0`**: four times the common bound of the four events. -/
lemma level_bound {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) (W : LatticeDirection M → ℝ≥0 → Ω → ℝ)
    {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) [Nonempty Λ]
    (𝒢 𝒢' : Finpartition Λ) (p : M9.Params) {Cpr Cemp J Jm E A μ ε N a C B₃ u : ℝ} {n q₁ kq : ℕ} {Disp : ℝ → Prop}
    (hΛ : Fintype.card Λ = n ^ 3) (hn : 1 ≤ n)
    (hE : |E| ≤ A) (hA : A < 2) (hμ0 : 0 ≤ μ) (hμv : μ / (√(4 - A ^ 2) / 2) ≤ 1 / 2) (hμa : μ ≤ a)
    (hμs : μ ≤ (M : ℝ) ^ (-Numbers.sameSignExp)) (hCpr : 1 ≤ Cpr) (hkq : p.q₀ = kq) (hq₁ : 1 ≤ q₁) (hJm : 1 ≤ Jm)
    (hJmJ : Jm ≤ J) (hν0 : 0 < p.ν₀) (hν8 : 2 * p.ν₀ ≤ 1 / 4) (h2 : 2 ≤ Jm ^ p.ν₀) (hB : 4 ≤ p.B) (hJ : J = Jm ^ p.B)
    (hγ2 : 0 < p.γ₂) (hC : 0 ≤ C) (hN : 0 ≤ N) (hnJ : (n : ℝ) ≤ J ^ B₃)
    (hbig : (Cpr * q₁) ^ ((q₁ : ℝ) / 2) ≤ J) (hq₁big : 8 * (B₃ * (N + 3) + 26) ≤ p.γ₄ * q₁)
    (hCemp : 2 / (√(4 - A ^ 2) / 2) ≤ Cemp) (hDisp : Disp ε) (hu : 0 ≤ u)
    (hA1 : P {ω | ¬ GoodReal (walkMatrix c Λ) Cpr p.ν₀ Cemp p.q₀ J μ 𝒢 E
      (hermitianBM (walkMatrix c Λ) W (timeOf J).toNNReal ω)} ≤ ENNReal.ofReal u)
    (hA2 : P {ω | ¬ GoodReal (walkMatrix c Λ) Cpr p.ν₀ (Cemp - 1) p.q₀ Jm μ 𝒢' E
      (hermitianBM (walkMatrix c Λ) W (timeOf Jm).toNNReal ω)} ≤ ENNReal.ofReal u)
    (hA3 : P {ω | M6.InitialEstimateReal (walkMatrix c Λ) Cpr p.ν₀ (Cemp - 1) kq Jm μ 𝒢' E
          (hermitianBM (walkMatrix c Λ) W (timeOf Jm).toNNReal ω) ∧
        ¬ Moved (walkMatrix c Λ) Cpr q₁ p.ν₀ J Jm C E Disp
          (hermitianBM (walkMatrix c Λ) W (timeOf Jm).toNNReal ω)
          (hermitianBM (walkMatrix c Λ) W (timeOf J).toNNReal ω)} ≤ ENNReal.ofReal u)
    (hA4 : P {ω | ¬ ∀ g : Λ → ℂ, IsPositiveBranch (hermitianBM (walkMatrix c Λ) W (timeOf Jm).toNNReal ω)
            (walkMatrix c Λ) (timeOf Jm) E g →
          matOpNorm
              (continuedTransfer (walkMatrix c Λ) Jm J
                  (twoRes (shiftedResolvent (hermitianBM (walkMatrix c Λ) W (timeOf Jm).toNNReal ω) (walkMatrix c Λ)
                      (timeOf Jm) (E : ℂ) g)
                    (shiftedResolvent (hermitianBM (walkMatrix c Λ) W (timeOf Jm).toNNReal ω) (walkMatrix c Λ)
                      (timeOf Jm) (E : ℂ) g)ᴴ) -
                (continuedTransfer (walkMatrix c Λ) Jm J
                  (twoRes (shiftedResolvent (hermitianBM (walkMatrix c Λ) W (timeOf Jm).toNNReal ω) (walkMatrix c Λ)
                      (timeOf Jm) (E : ℂ) g)
                    (shiftedResolvent (hermitianBM (walkMatrix c Λ) W (timeOf Jm).toNNReal ω) (walkMatrix c Λ)
                      (timeOf Jm) (E : ℂ) g)ᴴ))ᵀ) ≤ J ^ (-p.γ₂)} ≤ ENNReal.ofReal u) :
    P {ω | ¬ ∃ g : Λ → ℂ, IsPositiveBranch (hermitianBM (walkMatrix c Λ) W (timeOf J).toNNReal ω) (walkMatrix c Λ)
          (timeOf J) E g ∧
        M9BaseClauses (walkMatrix c Λ) p Cpr Cemp J n E 𝒢 a a (4 * (2 * C + 1)) ε N
          (hermitianBM (walkMatrix c Λ) W (timeOf J).toNNReal ω) g} ≤ ENNReal.ofReal (4 * u) := by
  refine measure_four_le P hu (fun ω hω => ?_) hA1 hA2 hA3 hA4
  by_contra hcon
  simp only [Set.mem_union, not_or] at hcon
  obtain ⟨⟨⟨h1, h2'⟩, h3⟩, h4⟩ := hcon
  refine Set.mem_ofPred.1 hω ?_
  have hG1 := not_not.1 (mt Set.mem_ofPred.2 h1)
  have hG2 := not_not.1 (mt Set.mem_ofPred.2 h2')
  have hMv := not_not.1 fun h => h3 (Set.mem_ofPred.2 ⟨by rw [← hkq]; exact hG2.1, h⟩)
  have hFc := not_not.1 (mt Set.mem_ofPred.2 h4)
  have hq00 : 0 ≤ p.q₀ := by rw [hkq]; exact Nat.cast_nonneg _
  exact clauses_of_events hc hdeg 𝒢 𝒢' p _ _ hΛ hn hE hA hμ0 hμv hμa hμs hCpr hq00 hq₁ hJm hJmJ hν0 hν8 h2 hB hJ hγ2 hC
    hN hnJ hbig hq₁big hCemp hDisp hG1 hG2 hMv hFc

end QD.M9Base
