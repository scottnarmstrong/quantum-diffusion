module

public import QD.Proofs.M6Rows.Path
public import QD.Proofs.M6Rows.Glue
public import QD.Proofs.M6Rows.Kernel
public import QD.Lib.ConjStart

/-!
# Lemma 10.11: continuity and start of `X⁺` on a good Brownian path

On a path with continuous Brownian coordinates started at zero, `QD.M6TostopClaim` (continuation clause) gives a continuous
branch on
`[0, s]`; by uniqueness (Proposition 5.1) it is the trace field of `Live`, so `X⁺` is continuous; at the start the branch is the
constant `m` and `X⁺_0 = |m|² = K_0`.
-/

@[expose] public section

open Set
open scoped Matrix ComplexConjugate NNReal

namespace QD.M6Rows

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {Ω : Type*}

lemma hermitianBM_zero (S : Matrix Λ Λ ℝ) (W : LatticeDirection M → ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hW0 : ∀ ι : CubeDirection Λ M, W ι.toLattice 0 ω = 0) : hermitianBM S W 0 ω = 0 := by
  unfold hermitianBM
  simp [hW0]

variable {cd : Cond} {E η : ℝ} {m : ℂ} {s : ℝ≥0} {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} {ω : Ω} {gp : ℝ≥0 → Ω → Λ → ℂ}

/-- **Continuity and start of `X⁺`.** -/
lemma path_facts (hStab : QD.Stability.Stmt) {cstar : ℝ} (hcs : 0 < cstar) (hcs' : cstar ≤ 1 / 12) (hbox : IsBox Λ)
    (hcd : ∀ x j, cstar ≤ cd x j) (hdeg : ∀ x, cd.degree x ≤ 1 / 2) (hM : 0 < M) (hη0 : 0 ≤ η) (hm0 : m ≠ 0)
    (hWc : ∀ ι : CubeDirection Λ M, Continuous fun t => W ι.toLattice t ω) (hW0 : ∀ ι : CubeDirection Λ M, W ι.toLattice 0 ω = 0)
    {SB : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → (Λ → ℂ) → Prop}
    (hlive : ∀ u ≤ s, (u : ℝ) ≤ 1 ∧ (η = 0 → (u : ℝ) < 1) ∧
      Branch (walkMatrix cd Λ) E η (hermitianBM (walkMatrix cd Λ) W u ω) u (gp u ω) ∧
      SB u (hermitianBM (walkMatrix cd Λ) W u ω) (gp u ω))
    (hstart : Branch (walkMatrix cd Λ) E η (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) 0 (fun _ => m) ∧
      shiftedResolvent (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (walkMatrix cd Λ) 0 ⟨E, η⟩ (fun _ => m) =
        m • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))
    (hcl : ∀ Hp : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ, ContinuousOn Hp (Icc 0 (s : ℝ)) → Hp 0 = 0 →
      (∀ t, (Hp t).IsHermitian ∧ IsRangeOne (Hp t)) →
      (∀ t : ℝ, 0 ≤ t → t < (s : ℝ) → ∃ g, Branch (walkMatrix cd Λ) E η (Hp t) t g ∧ SB t (Hp t) g) →
      ∃ g' : ℝ → Λ → ℂ, ContinuousOn g' (Icc 0 (s : ℝ)) ∧
        ∀ t ∈ Icc 0 (s : ℝ), Branch (walkMatrix cd Λ) E η (Hp t) t (g' t)) :
    (∀ p w, ContinuousOn (fun u : ℝ => Xn (walkMatrix cd Λ) ⟨E, η⟩ (fun v => hermitianBM (walkMatrix cd Λ) W v ω)
      (fun v => gp v ω) u.toNNReal p w) (Icc 0 (s : ℝ))) ∧
    Xn (walkMatrix cd Λ) ⟨E, η⟩ (fun v => hermitianBM (walkMatrix cd Λ) W v ω) (fun v => gp v ω) 0 =
      walkKernel (walkMatrix cd Λ) 0 m (conj m) := by
  set S := walkMatrix cd Λ
  have hH0 := hermitianBM_zero S W ω hW0
  have huniq := fun {t : ℝ≥0} (ht : t ≤ s) {g₁ g₂ : Λ → ℂ} (h₁ : Branch S E η (hermitianBM S W t ω) t g₁)
      (h₂ : Branch S E η (hermitianBM S W t ω) t g₂) =>
    Branch.unique hStab hcs hcs' hbox hcd hdeg hM hη0 (path_hermitian S W ω t).1 t.2 (hlive t ht).1 (hlive t ht).2.1 h₁ h₂
  refine ⟨fun p w => ?_, ?_⟩
  · have hHc := continuous_path S W ω hWc
    obtain ⟨g', hg'c, hg'b⟩ := hcl (fun t => hermitianBM S W t.toNNReal ω) hHc.continuousOn
      (by simpa using hH0) (fun t => path_hermitian S W ω _) fun t ht0 hts => by
        have h1 : t.toNNReal ≤ s := (Real.toNNReal_le_iff_le_coe.2 hts.le)
        have h2 := hlive _ h1
        rw [Real.coe_toNNReal t ht0] at h2
        exact ⟨_, h2.2.2.1, h2.2.2.2⟩
    have heq : EqOn (fun t : ℝ => gp t.toNNReal ω) g' (Icc 0 (s : ℝ)) := fun t ht => by
      obtain ⟨h1, h2⟩ := mem_toNNReal ht
      have hl := hlive _ h1
      rw [h2] at hl
      exact Branch.unique hStab hcs hcs' hbox hcd hdeg hM hη0 (path_hermitian S W ω _).1 ht.1 hl.1 hl.2.1 hl.2.2.1
        (hg'b t ht)
    have hgc : ContinuousOn (fun t : ℝ => gp t.toNNReal ω) (Icc 0 (s : ℝ)) := hg'c.congr heq
    have hX := continuousOn_twoRes_path hη0 hHc.continuousOn hgc fun t ht => by
      obtain ⟨h1, h2⟩ := mem_toNNReal ht
      have hb := (hlive _ h1).2.2.1
      rw [h2] at hb
      exact hb
    refine (QD.Lib.CoeffContinuity.continuousOn_entry hX p w).congr fun t ht => ?_
    obtain ⟨-, h2⟩ := mem_toNNReal ht
    simp only [Xn, h2]
  · have hb := (hlive 0 zero_le).2.2.1
    rw [hH0] at hb
    have hg : gp 0 ω = fun _ => m := huniq zero_le (by rw [hH0]; exact hb) (by rw [hH0]; exact hstart.1)
    simp only [Xn, hH0, hg, NNReal.coe_zero, hstart.2]
    rw [QD.Lib.ConjStart.twoRes_smul_one_conj hM, walkKernel_zero S hm0]

end QD.M6Rows
