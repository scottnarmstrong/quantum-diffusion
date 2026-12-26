module

public import QD.Proofs.Inputchange.StepCirc
public import QD.Proofs.Inputchange.Numbers
public import QD.Proofs.Inputchange.Boxes
public import QD.Lib.EnergyForm
public import QD.Lib.SiteFacts

/-!
# Proposition 12.3: the relative norm of the change of `C°`

"Summing the boxes around the sites and bonds with (6.26) ... gives `‖C°_τ' - C°_τ‖_τ ≤ C J^{a}‖V‖`."

Along the two chains of solutions of `Telescope.lean` (one for each parameter), `circAt k` is the centred comparison matrix
of step `k`; each step changes it by a matrix localized at the root of the `k`-th bond (`step_circ`), with zero sums (given,
from Lemma 5.8 at each step). `boxes_sum` (Lemma 6.8, `M2AnchorFactsClaim`) with the boxes of radius `D = ⌈J^{11}⌉`
around the roots, overlap `overlap_le`, and the energy floor at `r = J` (`QD.Lib.EnergyForm.isEnergyFloor_cfc`, `τ ≤ J^{-2}`)
bounds the relative norm of the sum (`circ_sum`).
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.Inputchange

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The centred comparison matrix at step `k` of the two chains. -/
noncomputable def circAt (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (τ : ℝ) (Δ vs : ℂ) (J : ℝ)
    (H V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (z₁ z₂ : ℂ) (gs₁ gs₂ : ℕ → Λ → ℂ) (k : ℕ) : Matrix Λ Λ ℂ :=
  centredCirc S τ Δ vs
    (twoRes (shiftedResolvent (H + partSum V k) S (timeOf J) z₁ (gs₁ k))
      (shiftedResolvent (H + partSum V k) S (timeOf J) z₂ (gs₂ k))ᴴ)
    (transformT 𝒬 τ Δ vs (traceGap (gs₁ k) fun y => conj (gs₂ k y)))

lemma circAt_eq (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (τ : ℝ) (Δ vs : ℂ) (J : ℝ)
    (H V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (z₁ z₂ : ℂ) (gs₁ gs₂ : ℕ → Λ → ℂ) (k : ℕ) :
    circAt S 𝒬 τ Δ vs J H V z₁ z₂ gs₁ gs₂ k = centredCirc S τ Δ vs
      (twoRes (shiftedResolvent (H + partSum V k) S (timeOf J) z₁ (gs₁ k))
        (shiftedResolvent (H + partSum V k) S (timeOf J) z₂ (gs₂ k))ᴴ)
      (transformT 𝒬 τ Δ vs (traceGap (gs₁ k) fun y => conj (gs₂ k y))) := by
  rw [circAt]

lemma hasZeroSums_sub' {Y Z : Matrix Λ Λ ℂ} (hY : HasZeroSums Y) (hZ : HasZeroSums Z) : HasZeroSums (Y - Z) :=
  ⟨by rw [Matrix.sub_mulVec, hY.1, hZ.1, sub_zero], by rw [Matrix.vecMul_sub, hY.2, hZ.2, sub_zero]⟩

/-- **The relative norm of the change of `C°` along the chains.** -/
theorem circ_sum (hB : QD.M2Boxes.Stmt) (hA : QD.M2AnchorFactsClaim.Stmt) {cstar : ℝ} (hc0 : 0 < cstar)
    (hc : cstar ≤ 1 / 12) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
      ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
      ∀ {M : ℕ}, 0 < M → ∀ {J : ℝ}, 8000 ≤ J → (Fintype.card Λ : ℝ) ≤ Real.exp (3 * J) → J ≤ n →
      ∀ {H V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}, IsRangeOne V → 27 * ‖V‖ * J ^ 100 ≤ 1 →
      ∀ {z₁ z₂ : ℂ} {g₁ g₂ : Λ → ℂ} {gs₁ gs₂ : ℕ → Λ → ℂ},
      (∀ k ≤ (bondList Λ).length, Old (H + partSum V k) (walkMatrix c Λ) J z₁ (gs₁ k) ∧
        ‖shiftedResolvent (H + partSum V k) (walkMatrix c Λ) (timeOf J) z₁ (gs₁ k) -
          shiftedResolvent H (walkMatrix c Λ) (timeOf J) z₁ g₁‖ ≤ 27 * J ^ 50 * ‖V‖) →
      (∀ k ≤ (bondList Λ).length, Old (H + partSum V k) (walkMatrix c Λ) J z₂ (gs₂ k) ∧
        ‖shiftedResolvent (H + partSum V k) (walkMatrix c Λ) (timeOf J) z₂ (gs₂ k) -
          shiftedResolvent H (walkMatrix c Λ) (timeOf J) z₂ g₂‖ ≤ 27 * J ^ 50 * ‖V‖) →
      ∀ 𝒢 : Finpartition Λ, Real.exp (2 * ((J ^ 9)⁻¹ / 2) * M3.gridDiameter 𝒢) ≤ 2 →
      Real.exp ((J ^ 9)⁻¹ / 2) ≤ 2 →
      ∀ {τ : ℝ}, 0 < τ → τ ≤ 1 → J ≤ τ ^ (-(1 / 2 : ℝ)) →
      ∀ {Δ vs : ℂ} {Cc : ℝ}, 1 ≤ Cc → ‖(τ : ℂ) / (Δ + τ * vs)‖ ≤ Cc → ‖alphaTau τ Δ vs‖ ≤ Cc → ‖vs‖ ≤ 1 →
      (∀ k ≤ (bondList Λ).length,
        HasZeroSums (circAt (walkMatrix c Λ) (cellAverage 𝒢) τ Δ vs J H V z₁ z₂ gs₁ gs₂ k)) →
      ∀ {a : ℝ}, 0 ≤ a →
      relNorm (energyForm (walkMatrix c Λ) τ a)
          (circAt (walkMatrix c Λ) (cellAverage 𝒢) τ Δ vs J H V z₁ z₂ gs₁ gs₂ (bondList Λ).length -
            circAt (walkMatrix c Λ) (cellAverage 𝒢) τ Δ vs J H V z₁ z₂ gs₁ gs₂ 0) ≤
        ENNReal.ofReal (C * (10 ^ 7 * J ^ 152) * (4 * Cc * (17 * Cc * J ^ 6) ^ 4 * (4 * J ^ 51 * ‖V‖))) := by
  obtain ⟨C, hC, hbox⟩ := boxes_sum hB hA hc0 hc
  refine ⟨C, hC, fun n Λ hΛ c hcs hdeg M hM J hJ hcard hnJ H V hVr hV z₁ z₂ g₁ g₂ gs₁ gs₂ hgs₁ hgs₂ 𝒢 hb hκ2 τ hτ0 hτ1
    hτJ Δ vs Cc hCc hcC hα hvs hz a ha => ?_⟩
  classical
  have hJ0 : 0 < J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  set S := walkMatrix c Λ with hSdef
  have hcn : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hcs x j)
  have hS : WalkFacts S := walkFacts_walkMatrix hcn hdeg
  obtain ⟨-, -, -, -, -, hL, -⟩ := QD.Lib.Walk.walkMatrix_facts (Λ := Λ) hcn hdeg
  have hsymm : S.IsSymm := Matrix.IsSymm.ext fun x y => hS.symm y x
  obtain ⟨-, hE⟩ := QD.Lib.EnergyForm.isUnit_add_and_eq_cfc hL a (show 0 < a + τ by linarith)
  have hfloor : IsEnergyFloor S (energyForm S τ a) J (1 / 2) := by
    have h := QD.Lib.EnergyForm.isEnergyFloor_cfc hsymm hL hτ0 ha hJ0 hτJ
    rwa [← hE] at h
  set N := (bondList Λ).length with hNdef
  set D : ℕ := ⌈J ^ 11⌉₊ with hDdef
  have hD1 : J ^ 11 ≤ (D : ℝ) := Nat.le_ceil _
  have hJ11 : J ≤ J ^ 11 := le_self_pow₀ hJ1 (by norm_num)
  set K : ℝ := 4 * Cc * (17 * Cc * J ^ 6) ^ 4 * (4 * J ^ 51 * ‖V‖) with hKdef
  set Ck : ℕ → Matrix Λ Λ ℂ := circAt S (cellAverage 𝒢) τ Δ vs J H V z₁ z₂ gs₁ gs₂ with hCk
  set o : Fin N → Λ := fun i => ((bondList Λ)[i]).1 with hodef
  set Z : Fin N → Matrix Λ Λ ℂ := fun i => Ck (i.1 + 1) - Ck i.1 with hZdef
  have hZ : ∀ i, HasZeroSums (Z i) := fun i => hasZeroSums_sub' (hz _ i.2) (hz _ i.2.le)
  have hloc : ∀ i x y, ‖Z i x y‖ ≤ K * Real.exp (-((J ^ 9)⁻¹ / 2 * supDist x.1 (o i).1 +
      (J ^ 9)⁻¹ / 2 * supDist y.1 (o i).1)) := by
    intro i x y
    obtain ⟨d₁, l₁⟩ := chain_step hM hS hJ hcard hVr hV hgs₁ i.2
    obtain ⟨d₂, l₂⟩ := chain_step hM hS hJ hcard hVr hV hgs₂ i.2
    have h := step_circ hM hS (by linarith) (hgs₁ i.1 i.2.le).1 (hgs₂ i.1 i.2.le).1 (hgs₁ (i.1 + 1) i.2).1
      (hgs₂ (i.1 + 1) i.2).1 (norm_nonneg V) d₁ d₂ l₁ l₂ 𝒢 hb hκ2 hτ0.le hτ1 hCc hcC hα hvs
    exact h.entry_le x y
  have hK : 0 ≤ K := by positivity
  have hsum := hbox n Λ hΛ c hcs hdeg (energyForm S τ a) J hJ0 hfloor D (by linarith) hnJ (Fin N) o
    ((2 * D + 1) ^ 3 * (2 * (D + 1) + 1) ^ 3) (fun x => overlap_le x D) Z hZ K ((J ^ 9)⁻¹ / 2) hK (by positivity) hloc
  have htel : ∑ i, Z i = Ck N - Ck 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun k => Ck (k + 1) - Ck k) N, Finset.sum_range_sub]
  rw [htel] at hsum
  refine hsum.trans (ENNReal.ofReal_le_ofReal ?_)
  have hcube := QD.Lib.SiteFacts.card_of_isCubeOfSide hΛ
  have hn : (n : ℝ) ≤ Fintype.card Λ := by
    rw [hcube]
    push_cast
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0]; norm_num
    · exact le_self_pow₀ (by exact_mod_cast h0) (by norm_num)
  have hN : ((Fintype.card (Fin N) : ℕ) : ℝ) ≤ (Fintype.card Λ : ℝ) ^ 2 := by
    rw [Fintype.card_fin]
    exact_mod_cast length_bondList_le
  have h := sum_numbers (n := n) (N := Fintype.card (Fin N)) hC.le hJ hK hn hcard hN
  convert h using 3

end QD.Inputchange
