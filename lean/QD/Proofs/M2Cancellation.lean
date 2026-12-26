module

public import QD.Statements.M2.M2Cancellation
public import QD.Statements.M1.M1Sums
public import QD.Statements.M1.M1TransfersumsClaim
public import QD.Statements.M1.Stability
public import QD.Statements.M1.ResidualClaim
public import QD.Statements.M2.M2Continuation
public import QD.Statements.M2.M2Ito
public import QD.Statements.M2.M2InverseClaim
public import QD.Statements.Background.ItoFormula
public import QD.Proofs.M2Cancellation.Good
public import QD.Proofs.M2Cancellation.Transforms
public import QD.Lib.TransformLine
public import QD.Lib.Semicircle
public import QD.Lib.CellAverage
public import QD.Lib.Box
public import QD.Lib.SolvesConj
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Proof of Lemma 6.3: cancellation at each root

Paper proof. Step 1: along the family `𝒮₀ = τS - rS_b`, `𝒮₁ = (s'-s)S - rS_b` the pair
`(v, 𝒴)` satisfies the Ward identities at `τ'` (`ResidualClaim`), so `C°_{τ'}` (Lemma 5.8) and `𝒞_{τ'} - α diag(Tᵗ𝟙)`
(`M1TransfersumsClaim`) have zero sums identically; `𝒰_{τ'}𝟙 = 0` follows from `S𝟙 = 𝟙`. Step 2: the identities are differentiated
in `r` and in the input, and the generator `∂_r + ½∑_{ι∈b}∂²_{V_ι}` gives the drift of the root `b`. The uniqueness of the positive
branch (Proposition 5.1) makes the datum of a real conjugate pair real, so that `1 - S + τ'TᵗT` is positive definite.
-/

public section

open Filter MeasureTheory
open scoped Topology Matrix ComplexConjugate ComplexOrder NNReal Matrix.Norms.Operator

namespace QD.M2Cancellation

open QD.Lib.TraceCalculus QD.Lib.SolvesConj

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

theorem proof : QD.M1Sums.Stmt → QD.M2Continuation.Stmt → QD.M2Ito.Stmt → QD.Stability.Stmt →
    QD.M1TransfersumsClaim.Stmt → QD.M2InverseClaim.Stmt → QD.ResidualClaim.Stmt → QD.ItoFormula.Stmt →
    QD.M2Cancellation.Stmt := by
  intro hsums _ _ hst htr _ hres _ cstar hc0 hc12 a b ha hab hb n Λ hΛ c hc hdeg M hM 𝒢 z₁ w₂ hz₁ hw₂ hη0 hη1 hη2
    t s' H g₁ h₂ ht hts hs1 hH S η Gup hbr z₂ G₁ G₂ X hXu R R' Y m₁ m₂ Δ vs v τ' 𝒬 hpos Tf p₀ i2 qv qY q d e Good
  have hM0 : 0 < M := hM
  have hτ'0 : 0 ≤ τ' := sub_nonneg.2 hs1
  have ht1 : t ≤ 1 := hts.trans hs1
  have hcnn : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  have hSnn : ∀ x y, 0 ≤ S x y := QD.Lib.Walk.walkMatrix_nonneg hcnn hdeg
  have hSsym : ∀ x y, S x y = S y x := fun x y => QD.Lib.Walk.walkMatrix_symm x y
  have hSsymm : S.IsSymm := Matrix.IsSymm.ext fun x y => hSsym y x
  have hS1 : cplx S *ᵥ (fun _ => 1) = fun _ => 1 := by
    funext x
    have h := congrArg (fun r : ℝ => (r : ℂ)) (QD.Lib.Walk.walkMatrix_row_sum (cf := c) x)
    simpa [S, Matrix.mulVec, dotProduct, cplx] using h
  -- the two branches
  have hsolve : ∀ zg ∈ [(z₁, g₁), (w₂, h₂)], zg.1.im = η →
      IsUnit (shiftedArg H S t zg.1 zg.2) ∧ zg.2 = siteTraces (shiftedResolvent H S t zg.1 zg.2) ∧
        IsUnit (1 - ((1 - t : ℝ) : ℂ) •
          (twoRes (shiftedResolvent H S t zg.1 zg.2) (shiftedResolvent H S t zg.1 zg.2) * cplx S)) := by
    intro zg hzg him
    obtain ⟨h1, h2⟩ := hbr zg hzg
    have hS' : SolvesShifted H S t zg.1 zg.2 := by
      by_cases h0 : 0 < η
      · rw [ite_eq_left h0] at h1
        exact h1.2.1
      · rw [ite_eq_right h0] at h1
        have hz : ((zg.1.re : ℝ) : ℂ) = zg.1 :=
          Complex.ext rfl (by rw [Complex.ofReal_im, him]; exact (le_antisymm (not_lt.1 h0) hη0).symm)
        rw [← hz]
        exact h1.2.1
    exact ⟨hS'.1, funext hS'.2, h2⟩
  obtain ⟨hA₁, hfix₁, hJ₁⟩ := hsolve (z₁, g₁) (by simp) rfl
  obtain ⟨hA₂', hfix₂', hJ₂'⟩ := hsolve (w₂, h₂) (by simp) hη2
  obtain ⟨hA₂, hfix₂, hJ₂⟩ := solves_conj S t H hH w₂ h₂ hA₂' hfix₂' hJ₂'
  change IsUnit (shiftedArg H S t z₂ (fun x => conj (h₂ x))) at hA₂
  change (fun x => conj (h₂ x)) = siteTraces G₂ at hfix₂
  change IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes G₂ G₂ * cplx S)) at hJ₂
  change g₁ = siteTraces G₁ at hfix₁
  change GoodAt (dataP S t s' G₁ G₂ g₁ (fun x => conj (h₂ x))) (dataQ S t s' G₁ G₂) (dataD S t s' G₁ G₂)
      (dataE S t s' G₁ G₂) (fun p => Matrix.of.symm (centredCirc S τ' Δ vs (Matrix.of p.2) (Tf p.1))) ∧
    (IsUnit (1 + (τ' : ℂ) • (Y * (1 - cplx S))) →
      GoodAt (dataP S t s' G₁ G₂ g₁ (fun x => conj (h₂ x))) (dataQ S t s' G₁ G₂) (dataD S t s' G₁ G₂)
        (dataE S t s' G₁ G₂) (fun p => Matrix.of.symm (comparisonC (Tf p.1) (transfer S τ' (Matrix.of p.2)) -
          alphaTau τ' Δ vs • Matrix.diagonal ((Tf p.1)ᵀ *ᵥ fun _ => 1)))) ∧
    (η = 0 → z₁.re = w₂.re → 0 < τ' → IsUnit (Tf v) →
      IsUnit (1 - cplx S + (τ' : ℂ) • ((Tf v)ᵀ * Tf v)) ∧
      GoodAt (dataP S t s' G₁ G₂ g₁ (fun x => conj (h₂ x))) (dataQ S t s' G₁ G₂) (dataD S t s' G₁ G₂)
        (dataE S t s' G₁ G₂) (fun p => Matrix.of.symm (formU S τ' (Tf p.1))))
  rcases isEmpty_or_nonempty Λ with hempty | hne
  · have hG : ∀ Φ, GoodAt (dataP S t s' G₁ G₂ g₁ (fun x => conj (h₂ x))) (dataQ S t s' G₁ G₂) (dataD S t s' G₁ G₂)
        (dataE S t s' G₁ G₂) Φ := fun Φ =>
      ⟨(empty_good Φ p₀).2 _, (empty_good Φ _).1, fun _ => (empty_good Φ p₀).2 _,
        fun _ => (empty_good Φ p₀).2 _, fun _ _ => (empty_good Φ p₀).2 _⟩
    exact ⟨hG _, fun _ => hG _, fun _ _ _ _ => ⟨isUnit_of_subsingleton _, hG _⟩⟩
  -- the cube is a box
  have hbox : IsBox Λ := by
    obtain ⟨a0, ha0⟩ := hΛ
    obtain ⟨x, hx⟩ := hne
    refine ⟨_, _, ?_, ha0⟩
    rw [ha0] at hx
    have h := (QD.Lib.Box.mem_box_iff _ _ _).1 hx
    exact fun i => (h i).1.trans (h i).2
  have hGood : ∀ Φ : (Λ → ℂ) × (Λ → Λ → ℂ) → Λ → Λ → ℂ, ContDiffAt ℝ 2 Φ p₀ →
      (∀ᶠ p in 𝓝 p₀, WardPair S τ' Δ p.1 (Matrix.of p.2) → HasZeroSums (Matrix.of (Φ p))) →
      GoodAt (dataP S t s' G₁ G₂ g₁ (fun x => conj (h₂ x))) (dataQ S t s' G₁ G₂) (dataD S t s' G₁ G₂)
        (dataE S t s' G₁ G₂) Φ := by
    intro Φ hC2 hz
    exact good_of_wardPair hres hc0 hc12 hbox c hc hdeg hM0 S rfl t s' H hH z₁ z₂ g₁ (fun x => conj (h₂ x)) G₁ G₂
      rfl rfl hA₁ hfix₁ hJ₁ hA₂ hfix₂ hJ₂ hXu Φ hC2 hz
  -- the data of §6.2
  have hE₁ : |z₁.re| < 2 := abs_lt.2 ⟨lt_of_lt_of_le ha hz₁.1, lt_of_le_of_lt hz₁.2 hb⟩
  have hE₂ : |w₂.re| < 2 := abs_lt.2 ⟨lt_of_lt_of_le ha hw₂.1, lt_of_le_of_lt hw₂.2 hb⟩
  have ez₂ : (⟨w₂.re, -η⟩ : ℂ) = z₂ := by
    refine Complex.ext rfl ?_
    change -η = -w₂.im
    rw [hη2]
  have hm₁ : 0 < m₁.im :=
    (QD.Lib.Semicircle.param_root hE₁ hη0 true z₁ m₁ rfl rfl).2.2.2
  have hm₂ : m₂.im < 0 :=
    (QD.Lib.Semicircle.param_root hE₂ hη0 false z₂ m₂ ez₂.symm rfl).2.2.2
  have hQ1 : 𝒬 *ᵥ (fun _ => 1) = fun _ => 1 := QD.Lib.cellAverage_mulVec_one (𝒢 := 𝒢)
  have hΔre : Δ.re = η := by
    change ((z₁ - conj w₂) / (2 * Complex.I)).re = z₁.im
    rw [show (z₁ - conj w₂) / (2 * Complex.I) = -(Complex.I / 2) * (z₁ - conj w₂) by
      rw [div_eq_inv_mul, mul_inv, Complex.inv_I]
      ring]
    simp [Complex.mul_re, hη2]
    ring
  have hvre : vs.re = (m₁.im - m₂.im) / 2 := by
    change ((m₁ - m₂) / (2 * Complex.I)).re = _
    rw [show (m₁ - m₂) / (2 * Complex.I) = -(Complex.I / 2) * (m₁ - m₂) by
      rw [div_eq_inv_mul, mul_inv, Complex.inv_I]
      ring]
    simp [Complex.mul_re]
    ring
  have hden : Δ + τ' * vs ≠ 0 := by
    rcases hτ'0.eq_or_lt with h0 | h0
    · rw [← h0, Complex.ofReal_zero, zero_mul, add_zero]
      intro h
      rw [← h0, h, norm_zero, add_zero] at hpos
      exact lt_irrefl _ hpos
    · intro h
      have h1 := congrArg Complex.re h
      rw [Complex.add_re, Complex.re_ofReal_mul, hΔre, hvre, Complex.zero_re] at h1
      have h2 : 0 < τ' * ((m₁.im - m₂.im) / 2) := mul_pos h0 (by linarith)
      linarith
  -- `C°` on Ward pairs
  have hCirc : ∀ (u : Λ → ℂ) (Z : Matrix Λ Λ ℂ), WardPair S τ' Δ u Z →
      HasZeroSums (centredCirc S τ' Δ vs Z (Tf u)) := by
    intro u Z hW
    obtain ⟨C, -, h⟩ := hsums cstar hc0 hc12 a b ha hab hb
    have h' := h Λ hbox c hc hdeg 𝒢 z₁.re w₂.re η hz₁ hw₂ hη0 hη1 s' (ht.trans hts) hs1
    dsimp only at h'
    rw [ez₂] at h'
    exact (h' hpos u Z hW).1
  refine ⟨?_, fun hFu => ?_, fun hη hre hτ' hTu => ?_⟩
  · refine hGood _ (QD.Lib.TransformLine.contDiff_centredCircMap S 𝒬 τ' Δ vs).contDiffAt ?_
    exact Eventually.of_forall fun p hW => hCirc _ _ hW
  · have htr' : 0 < τ' → ∀ (u : Λ → ℂ) (Z : Matrix Λ Λ ℂ), WardPair S τ' Δ u Z →
        IsUnit (1 + (τ' : ℂ) • (Z * (1 - cplx S))) →
        comparisonC (Tf u) (transfer S τ' Z) *ᵥ (fun _ => 1) = alphaTau τ' Δ vs • ((Tf u)ᵀ *ᵥ fun _ => 1) ∧
          (comparisonC (Tf u) (transfer S τ' Z))ᵀ *ᵥ (fun _ => 1) =
            alphaTau τ' Δ vs • ((Tf u)ᵀ *ᵥ fun _ => 1) := by
      intro h0 u Z hW hu
      obtain ⟨-, -, -, h1, h2, -, -⟩ := htr cstar hc0 hc12 Λ hbox c hc hdeg 𝒬 hQ1 τ' h0 Δ vs hden u Z hW hu
      exact ⟨h1, h2⟩
    have h := comparison_data S 𝒬 τ' hτ'0 Δ vs hden htr' p₀ hFu _ rfl
    exact hGood _ h.1 h.2
  · have hz0 : z₁.im = 0 := hη
    have ht' : t < 1 := lt_of_le_of_lt hts (sub_pos.1 hτ')
    have hbr1 := (hbr (z₁, g₁) (by simp)).1
    have hbr2 := (hbr (w₂, h₂) (by simp)).1
    have h0 : ¬ 0 < η := by
      rw [hη]
      exact lt_irrefl 0
    rw [ite_eq_right h0] at hbr1 hbr2
    change IsPositiveBranch H S t z₁.re g₁ at hbr1
    change IsPositiveBranch H S t w₂.re h₂ at hbr2
    rw [← hre] at hbr2
    have hun : h₂ = g₁ :=
      ((hst cstar hc0 hc12 Λ hbox c hc hdeg M hM0 H hH t ht ht1).2.2 (sub_pos.2 ht') z₁.re g₁ hbr1).1 h₂ hbr2
    have hv : ∀ x, conj (v x) = v x := by
      intro x
      have e : v x = ((g₁ x).im : ℂ) := by
        change (g₁ x - conj (h₂ x)) / (2 * Complex.I) = _
        rw [hun, Complex.sub_conj]
        push_cast
        rw [div_eq_iff (mul_ne_zero two_ne_zero Complex.I_ne_zero)]
        ring
      rw [e, Complex.conj_ofReal]
    have hm21 : m₂ = conj m₁ := by
      change (if 0 < η then scStieltjes z₂ else conj (mscBoundary w₂.re)) =
        conj (if 0 < η then scStieltjes z₁ else mscBoundary z₁.re)
      rw [ite_eq_right h0, ite_eq_right h0, hre]
    have hvs : conj vs = vs := by
      have e : vs = (m₁.im : ℂ) := by
        change (m₁ - m₂) / (2 * Complex.I) = _
        rw [hm21, Complex.sub_conj]
        push_cast
        rw [div_eq_iff (mul_ne_zero two_ne_zero Complex.I_ne_zero)]
        ring
      rw [e, Complex.conj_ofReal]
    have hΔ0 : Δ = 0 := by
      have e : z₁ = conj w₂ := by
        refine Complex.ext ?_ ?_
        · rw [Complex.conj_re, hre]
        · rw [Complex.conj_im, hη2, hz0, neg_zero]
      change (z₁ - conj w₂) / (2 * Complex.I) = 0
      rw [← e, sub_self, zero_div]
    have hpsd : (1 - cplx S).PosSemidef := by
      obtain ⟨B, -, -, -, -, h, -⟩ := QD.Lib.Walk.walkMatrix_facts (Λ := Λ) (cf := c) hcnn hdeg
      exact h
    have hu : IsUnit (1 - cplx S + (τ' : ℂ) • ((Tf v)ᵀ * Tf v)) := by
      have hT' : IsUnit (transformT (cellAverage 𝒢) τ' 0 vs v) := by
        rw [← hΔ0]
        exact hTu
      have h := isUnit_reference S hpsd 𝒢 τ' hτ' vs hvs v hv hT'
      rw [← hΔ0] at h
      exact h
    refine ⟨hu, ?_⟩
    have h := formU_data S hSsymm hS1 𝒬 τ' hτ'.ne' Δ vs p₀ hu _ rfl
    exact hGood _ h.1 (h.2.mono fun p hp _ => hp)

end QD.M2Cancellation
