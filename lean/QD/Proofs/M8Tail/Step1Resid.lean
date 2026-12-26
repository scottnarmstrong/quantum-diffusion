module

public import QD.Proofs.M8Tail.LiveOf
public import QD.Proofs.M8Tail.RowBounds
public import QD.Statements.M3.M3Residual

/-!
# The residual drift at a live state (proof of Lemma 13.9)

"... and `‖Y_su_s‖_∞ ≤ CR^{1000}υh⁴‖u_s‖_∞`."

`live_resid_rate`: at a state satisfying the live conditions (`LiveAt` with `m = m_sc(z)`, `R = ℓ_in^{10^{-16}}`, `L = ℓ_in`,
`ε₂ ≤ ε₂₀`), the row and column sums of `QD.M3Residual.Stmt` (all roots, `G₁ = G`, `G₂ = G*`) give `|(Zu)_x| ≤ CR^{1000}υh⁴K`
and `|(Zᵀu)_x| ≤ CR^{1000}υh⁴K` for `‖u‖_∞ ≤ K`, `Z = M3.residualDrift S t G G* univ`.
-/

@[expose] public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.M8Tail

/-- **The residual drift at a live state.** -/
theorem live_resid_rate (hRes : QD.M3Residual.Stmt) {cstar a b : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) :
    ∃ C L₀ ε₂₀ : ℝ, 0 < C ∧ 2 ≤ L₀ ∧ 0 < ε₂₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∀ ε₂ : ℝ, 0 < ε₂ → ε₂ ≤ ε₂₀ →
      ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
      ∀ cd : Cond, (∀ x j, cstar ≤ cd x j) → (∀ x, cd.degree x ≤ 1 / 2) → ∀ M : ℕ, 1 ≤ M →
      ∀ (H Hr : Matrix (Λ × Fin M) (Λ × Fin M) ℂ), H.IsHermitian → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ∀ z : ℂ, z.re ∈ Set.Icc a b → 0 < z.im → z.im ≤ 1 → ∀ υ : ℝ, 0 < υ → υ ≤ 1 →
      ∀ (tr b' B h : ℝ) (g gr : Λ → ℂ) (G Gr : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (J K : Matrix Λ Λ ℂ),
        LiveAt (walkMatrix cd Λ) z (scStieltjes z) tr (M8.radius L) ε₂ υ b' B t h H Hr g G J K gr Gr →
        Real.log ((n : ℝ) + M) ≤ M8.radius L → L / 2 ≤ h → h = heightLength (1 - t) z.im →
        ∀ (u : Λ → ℂ) (Ku : ℝ), 0 ≤ Ku → (∀ x, ‖u x‖ ≤ Ku) → ∀ x : Λ,
          ‖(M3.residualDrift (walkMatrix cd Λ) t G Gᴴ Finset.univ *ᵥ u) x‖ ≤
              C * M8.radius L ^ 1000 * υ * h ^ 4 * Ku ∧
            ‖((M3.residualDrift (walkMatrix cd Λ) t G Gᴴ Finset.univ)ᵀ *ᵥ u) x‖ ≤
              C * M8.radius L ^ 1000 * υ * h ^ 4 * Ku := by
  obtain ⟨CV, C, L₀, ε₂₀, -, hC, hL₀, hε, hR3⟩ := hRes a b ha hab hb cstar hc0 hc1
  refine ⟨C, L₀, ε₂₀, hC, hL₀, hε, ?_⟩
  intro L hL ε₂ hε₂ hε₂₀ n Λ hΛ cd hcl hdeg M hM H Hr hH t ht0 ht1 z hz him him1 υ hυ0 hυ1 tr b' B h g gr G Gr J K
    hLive hlog hLh hh u Ku hKu hu x
  have hR : M3.lengthR L (1 / 10 ^ 16) = M8.radius L := by
    rw [M3.lengthR, M8.radius]
    norm_num
  have hz' : (⟨z.re, z.im⟩ : ℂ) = z := Complex.eta z
  obtain ⟨hG, -, -, -, hup, -, -⟩ := hLive.spec him
  obtain ⟨⟨-, -, -, -, -, h4⟩, hD⟩ := hLive.m3 him hlog hLh hh
  have key := hR3 (1 / 10 ^ 16) (by norm_num) le_rfl L hL ε₂ hε₂ hε₂₀ n Λ hΛ cd hcl hdeg M hM H hH t ht0 ht1 z.re z.re
    z.im hz hz him.le him1 true false (fun _ => rfl) (fun _ => g) υ hυ0 hυ1
  simp only [hz', hR, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, and_self,
    ↓reduceIte, Bool.false_eq_true, him] at key
  rw [← hG, ← hh] at key
  have h2 := (key (Or.inl hup) ⟨h4, hD⟩).2.1 Finset.univ x x
  set Z := M3.residualDrift (walkMatrix cd Λ) t G Gᴴ Finset.univ
  have hop : 0 ≤ matOpNorm Z := (QD.Lib.BranchRegularity.matOpNorm_eq_norm Z).symm ▸ norm_nonneg Z
  have hr : ∑ y', ‖Z x y'‖ ≤ C * M8.radius L ^ 1000 * υ * h ^ 4 := by
    have : 0 ≤ ∑ x', ‖Z x' x‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  have hc : ∑ x', ‖Z x' x‖ ≤ C * M8.radius L ^ 1000 * υ * h ^ 4 := by
    have : 0 ≤ ∑ y', ‖Z x y'‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  exact ⟨norm_mulVec_le Z hKu hu x hr, norm_transpose_mulVec_le Z hKu hu x hc⟩

end QD.M8Tail
