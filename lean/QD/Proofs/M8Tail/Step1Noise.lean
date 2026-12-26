module

public import QD.Proofs.M8Tail.LiveOf
public import QD.Proofs.M8Tail.RowBounds
public import QD.Statements.M3.M3Noise

/-!
# The row bracket rate at a live state (proof of Lemma 13.9)

"The row estimates (7.27) ... give, for each row, a bracket rate for `dN_su_s` bounded by
`CR^{1000}υh⁶‖u_s‖²_∞`."

`live_noise_rate`: at a state satisfying the live conditions (`LiveAt`, with `R = ℓ_in^{10^{-16}}` and `L = ℓ_in`), the second
clause of `QD.M3Noise.Stmt` (with `w₁ = w₂ = z`, `G₁ = G`, `G₂ = G*`, all directions) and `noise_row` give, for `‖u‖_∞ ≤ K`, row
bracket rates `∑ᵢ‖(Xᵢ'u)_x‖² ≤ CR¹²υh⁶K²` and the same for the transposes `Xᵢ'ᵀ` (the reverse orientation).
-/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace QD.M8Tail

/-- **The row bracket rate at a live state.** -/
theorem live_noise_rate (hNoise : QD.M3Noise.Stmt) {cstar a b : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) :
    ∃ C L₀ : ℝ, 0 < C ∧ 2 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
      ∀ cd : Cond, (∀ x j, cstar ≤ cd x j) → (∀ x, cd.degree x ≤ 1 / 2) → ∀ M : ℕ, 1 ≤ M →
      ∀ (H Hr : Matrix (Λ × Fin M) (Λ × Fin M) ℂ), H.IsHermitian → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ∀ z : ℂ, z.re ∈ Set.Icc a b → 0 < z.im → z.im ≤ 1 → ∀ υ : ℝ, 0 < υ → υ ≤ 1 →
      ∀ (m : ℂ) (tr ε₂ b' B h : ℝ) (g gr : Λ → ℂ) (G Gr : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (J K : Matrix Λ Λ ℂ),
        LiveAt (walkMatrix cd Λ) z m tr (M8.radius L) ε₂ υ b' B t h H Hr g G J K gr Gr →
        Real.log ((n : ℝ) + M) ≤ M8.radius L → L / 2 ≤ h → h = heightLength (1 - t) z.im →
        ∀ (u : Λ → ℂ) (Ku : ℝ), 0 < Ku → (∀ x, ‖u x‖ ≤ Ku) → ∀ x : Λ,
          ∑ ι, ‖(pairNoise (walkMatrix cd Λ) t G Gᴴ ι *ᵥ u) x‖ ^ 2 ≤
              C * M8.radius L ^ 12 * υ * h ^ 6 * Ku ^ 2 ∧
            ∑ ι, ‖((pairNoise (walkMatrix cd Λ) t G Gᴴ ι)ᵀ *ᵥ u) x‖ ^ 2 ≤
              C * M8.radius L ^ 12 * υ * h ^ 6 * Ku ^ 2 := by
  obtain ⟨C, L₀, hC, hL₀, hN⟩ := hNoise cstar hc0 hc1 a b ha hab hb
  refine ⟨C, L₀, hC, hL₀, ?_⟩
  intro L hL n Λ hΛ cd hcl hdeg M hM H Hr hH t ht0 ht1 z hz him him1 υ hυ0 hυ1 m tr ε₂ b' B h g gr G Gr J K hLive hlog
    hLh hh u Ku hKu hu x
  have hR : M3.lengthR L (1 / 10 ^ 16) = M8.radius L := by
    rw [M3.lengthR, M8.radius]
    norm_num
  have hz' : (⟨z.re, z.im⟩ : ℂ) = z := Complex.eta z
  obtain ⟨hG, -, -, -, hup, -, -⟩ := hLive.spec him
  obtain ⟨⟨hblk, him', hw, hU, hI, h4⟩, -⟩ := hLive.m3 him hlog hLh hh
  have key := hN (1 / 10 ^ 16) (by norm_num) le_rfl L hL n Λ hΛ cd hcl hdeg M hM H hH t ht0 ht1 z.re z.re z.im hz hz
    him.le him1 true false (fun _ => rfl) (fun _ => g) υ hυ0 hυ1
  simp only [hz', hR, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, and_self,
    ↓reduceIte, Bool.false_eq_true] at key
  rw [← hG, ← hh] at key
  have h2 := (key (Or.inl hup) ⟨hblk, him', hw, hU, hI, h4⟩ Finset.univ).2.1
  exact noise_row Finset.univ _ h2 hKu hu x

end QD.M8Tail
