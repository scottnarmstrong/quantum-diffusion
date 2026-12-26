module

public import QD.Statements.M7.Paramchange
public import QD.Defs.M9.Event

/-!
# Library: the comparisons of Proposition 12.1 at the parameters of a datum

§14.15. The old parameter is the energy `E` with the positive branch,
`h_* = J`, `C = 2`: the strict hypotheses at `E` are passed in. The upper solutions at the parameters are chosen on the branch of
Proposition 12.1.
-/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace QD.Lib.ParamEvent

/-- A sum of two suprema over a nonempty index set bounded termwise. -/
lemma ciSup_add_ciSup_le {ι : Type*} [Nonempty ι] {a : ι → ℝ} {b : ι → ι → ℝ} {c : ℝ}
    (h : ∀ x x' y, a x + b x' y ≤ c) : (⨆ x, a x) + ⨆ x, ⨆ y, b x y ≤ c := by
  have hb : ∀ x, (⨆ x', ⨆ y, b x' y) ≤ c - a x := fun x =>
    ciSup_le fun x' => ciSup_le fun y => by linarith [h x x' y]
  have ha : (⨆ x, a x) ≤ c - ⨆ x', ⨆ y, b x' y := ciSup_le fun x => by linarith [hb x]
  linarith

/-- **The parameter change from `E`** to the parameters of the datum ((12.1) with `h_* = J`). -/
lemma param_facts (hPC : QD.Paramchange.Stmt) : ∃ h₀ : ℝ, ∀ J : ℝ, h₀ ≤ J → 0 ≤ J →
    ∀ {cstar : ℝ}, 0 < cstar → cstar ≤ 1 / 12 → ∀ {n : ℕ} {Λ : Finset (Fin 3 → ℤ)} [Nonempty Λ], IsCubeOfSide Λ n →
    ∀ {c : Cond}, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ {M : ℕ}, 0 < M → ∀ {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}, H.IsHermitian →
    ∀ {E : ℝ} {g : Λ → ℂ} {Z : List ℂ},
      IsPositiveBranch H (walkMatrix c Λ) (timeOf J) E g →
      (∀ x y, matOpNorm (block (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g) x y) < J ^ (0.001 : ℝ)) →
      (∀ x, matOpNorm (matImPart (block (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g) x x))⁻¹ <
        J ^ (0.001 : ℝ)) →
      normInfInf (traceSolve (walkMatrix c Λ) (timeOf J) (shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) g)) <
        J ^ (0.001 : ℝ) →
      (∀ z ∈ Z, 0 < z.im ∧ z.im ≤ 2 * J ^ (-10 : ℝ) ∧ ‖z - E‖ ≤ 2 * J ^ (-10 : ℝ)) →
      let S := walkMatrix c Λ
      let s := timeOf J
      let G := shiftedResolvent H S s (E : ℂ) g
      ∃ gZ : ℂ → Λ → ℂ, (∀ z ∈ Z, IsUpperSolution H S s z (gZ z) ∧ M4.IsStabilityBranch H S s z (gZ z)) ∧
        (∀ z ∈ Z, (∀ x, ‖gZ z x - g x‖ ≤ J ^ (-7 : ℝ)) ∧
          (⨆ x : Λ, ‖gZ z x - g x‖) +
              (⨆ x : Λ, ⨆ y : Λ, matOpNorm (block (shiftedResolvent H S s z (gZ z)) x y - block G x y)) ≤
            J ^ (-7 : ℝ) ∧
          matOpNorm (shiftedResolvent H S s z (gZ z) - G) ≤ J ^ (-5 : ℝ)) ∧
        (∀ z₁ ∈ Z, ∀ z₂ ∈ Z,
          let X := twoRes (shiftedResolvent H S s z₁ (gZ z₁)) (shiftedResolvent H S s z₂ (gZ z₂))
          let Xh := twoRes (shiftedResolvent H S s z₁ (gZ z₁)) (shiftedResolvent H S s z₂ (gZ z₂))ᴴ
          (matOpNorm (X - twoRes G G) + normInfInf (X - twoRes G G) + normOneOne (X - twoRes G G) ≤ J ^ (-5 : ℝ)) ∧
          (matOpNorm (Xh - twoRes G Gᴴ) + normInfInf (Xh - twoRes G Gᴴ) + normOneOne (Xh - twoRes G Gᴴ) ≤
            J ^ (-5 : ℝ))) := by
  classical
  obtain ⟨h₀, hh⟩ := hPC 2 two_pos
  refine ⟨h₀, fun J hJ hJ0 cstar hc0 hc12 n Λ _ hcube c hc hdeg M hM H hH E g Z hpb hb1 hb2 hb3 hZ => ?_⟩
  intro S s G
  have key := hh J hJ cstar hc0 hc12 n Λ hcube c hc hdeg M hM H hH
  have hst : 1 - timeOf J = tauOf J := sub_sub_cancel 1 _
  have hJ10 : (0 : ℝ) ≤ 2 * J ^ (-10 : ℝ) := by positivity
  have hstabE : M4.IsStabilityBranch H S s (E : ℂ) g :=
    Or.inr ⟨Complex.ofReal_im E, by rw [Complex.ofReal_re]; exact hpb⟩
  have hold : IsUnit (1 - ((tauOf J : ℝ) : ℂ) • (twoRes G G * cplx S)) ∧
      ((E : ℂ).im = 0 →
        (∀ x y, matOpNorm (block G x y) < J ^ (0.001 : ℝ)) ∧
        (∀ x, matOpNorm (matImPart (block G x x))⁻¹ < J ^ (0.001 : ℝ)) ∧
        normInfInf (traceSolve S s G) < J ^ (0.001 : ℝ)) ∧
      (0 < (E : ℂ).im →
        (∀ x y, matOpNorm (block G x y) ≤ J ^ (0.001 : ℝ)) ∧
        (∀ x, matOpNorm (matImPart (block G x x))⁻¹ ≤ J ^ (0.001 : ℝ)) ∧
        normInfInf (traceSolve S s G) ≤ J ^ (0.001 : ℝ)) := by
    refine ⟨?_, fun _ => ⟨hb1, hb2, hb3⟩, fun h => ?_⟩
    · have hu := hpb.2.2.2
      rwa [hst] at hu
    · rw [Complex.ofReal_im] at h
      exact absurd h (lt_irrefl 0)
  have K := fun (z₁' z₂' : ℂ) (h1 : z₁' ∈ Z) (h2 : z₂' ∈ Z) =>
    key (E : ℂ) (E : ℂ) z₁' z₂' g g (by rw [Complex.ofReal_im]) (by rw [Complex.ofReal_im]; exact hJ10)
      (by rw [Complex.ofReal_im]) (by rw [Complex.ofReal_im]; exact hJ10) (hZ z₁' h1).1.le (hZ z₁' h1).2.1
      (hZ z₂' h2).1.le (hZ z₂' h2).2.1 (hZ z₁' h1).2.2 (hZ z₂' h2).2.2 hstabE hstabE hold hold
  set gZ : ℂ → Λ → ℂ := fun z => if h : ∃ g', M4.IsStabilityBranch H S s z g' then h.choose else g with hgZdef
  have hgZ : ∀ z ∈ Z, M4.IsStabilityBranch H S s z (gZ z) := by
    intro z hz
    have hex := (K z z hz hz).1
    rw [show gZ z = hex.choose from dite_eq_left hex]
    exact hex.choose_spec
  have hup : ∀ z ∈ Z, IsUpperSolution H S s z (gZ z) := by
    intro z hz
    rcases hgZ z hz with h | ⟨him, -⟩
    · exact h
    · exact absurd him (hZ z hz).1.ne'
  have hB := fun (z₁ z₂ : ℂ) (h1 : z₁ ∈ Z) (h2 : z₂ ∈ Z) =>
    (K z₁ z₂ h1 h2).2.2 (gZ z₁) (gZ z₂) (hgZ z₁ h1) (hgZ z₂ h2)
  refine ⟨gZ, fun z hz => ⟨hup z hz, hgZ z hz⟩, fun z hz => ?_, fun z₁ h1 z₂ h2 => ?_⟩
  · obtain ⟨hb, -, hop, -⟩ := hB z z hz hz
    refine ⟨fun x => ?_, ciSup_add_ciSup_le fun x x' y => hb x x' y, hop⟩
    have h := hb x x x
    have h0 : 0 ≤ matOpNorm (block (shiftedResolvent H S s z (gZ z) - G) x x) := norm_nonneg _
    linarith
  · obtain ⟨-, -, -, -, hσ⟩ := hB z₁ z₂ h1 h2
    have htt := hσ true true
    have htf := hσ true false
    simp only [↓reduceIte, Bool.false_eq_true] at htt htf
    exact ⟨htt, htf⟩

end QD.Lib.ParamEvent
