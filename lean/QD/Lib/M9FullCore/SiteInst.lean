module

public import QD.Lib.M9FullCore.Site
public import QD.Lib.M9FullCore.Agree

/-!
# Lemma 14.20: `SiteData` from the subcube conclusions at `z₀` (Step 2)

`site_inst` instantiates `siteData_of` at a site `x` of `cube a₀ n` with the inward
subcube's resolvent `G₂` at `z₀ = E + iη₀` and the walk kernels of both signs at `m₀ = msc(z₀)`: the two errors from the
normalized errors `τ‖X₂ - K₂‖ ≤ ε₃` (`e₀ = ε₃/τ`), the weighted displacement error from the displacement error (weight
`dispW h i n`), the far kernel entries from the walk estimate ((14.32)), and the kernel locality `2s^{L_k}/(1-s)` near `x`
(`norm_walkKernel_entry_sub_le`, `|λ| ≥ 1` at `z₀`).
-/

@[expose] public section

open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.L2Operator

namespace QD.Lib.M9FullCore

variable {M : ℕ}

/-- Coordinates in the inward subcube differ by at most `n`. -/
lemma coord_sub_le_inward {a₀ : Fin 3 → ℤ} {n m : ℕ} (hm : m ≤ n) (x : Fin 3 → ℤ) (i : Fin 3)
    (y w : inwardSubcube a₀ n x m) : |y.1 i - w.1 i| ≤ (n : ℤ) := by
  have hy := (mem_cube_iff.1 (inwardSubcube_subset x hm y.2)) i
  have hw := (mem_cube_iff.1 (inwardSubcube_subset x hm w.2)) i
  rw [abs_le]; constructor <;> linarith [hy.1, hy.2, hw.1, hw.2]

/-- **`SiteData` at a site from the subcube conclusions at `z₀`.** -/
theorem site_inst {a₀ : Fin 3 → ℤ} {n m : ℕ} (hm : m ≤ n) (c : Cond) (hc : ∀ x j, 0 ≤ c x j)
    (hdeg : ∀ x, c.degree x ≤ 1 / 2) {s A E η₀ τ : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (hE : |E| ≤ A) (hA : A < 2)
    (hη₀ : 0 < η₀) (hη1 : η₀ ≤ 1) (hκ : η₀ / (2 * √((4 - A ^ 2) / 64)) ≤ 1 / 2) (hτ : 0 < τ)
    (hh : 0 < heightLength τ η₀) (i : Fin 3)
    (G₁ : Matrix (cube a₀ n × Fin M) (cube a₀ n × Fin M) ℂ) {B : (Fin 3 → ℤ) → (Fin 3 → ℤ) → ℝ}
    {cI r L ε₃ d₂ tl Ck c' J Gb η : ℝ} (x : cube a₀ n) (hL0 : 0 ≤ L) (Lk : ℕ)
    (hρ : L + Lk + 2 ≤ (((m + 1) / 2 : ℕ) : ℝ))
    (G₂ : Matrix (inwardSubcube a₀ n x.1 m × Fin M) (inwardSubcube a₀ n x.1 m × Fin M) ℂ)
    (hb : ∀ y w : inwardSubcube a₀ n x.1 m, matOpNorm (block G₂ y w) ≤ B y.1 w.1)
    (hi : ∀ y : inwardSubcube a₀ n x.1 m, Matrix.PosSemidef (matImPart (block G₂ y y) - (cI : ℂ) • 1))
    (ht : BlockTailsAtMost r tl G₂)
    (hp : τ * matOpNorm (twoRes G₂ G₂ᴴ - walkKernel (walkMatrix c (inwardSubcube a₀ n x.1 m)) s
      (scStieltjes ⟨E, η₀⟩) (conj (scStieltjes ⟨E, η₀⟩))) ≤ ε₃)
    (hpp : τ * matOpNorm (twoRes G₂ G₂ - walkKernel (walkMatrix c (inwardSubcube a₀ n x.1 m)) s
      (scStieltjes ⟨E, η₀⟩) (scStieltjes ⟨E, η₀⟩)) ≤ ε₃)
    (hd : displacementError τ η₀ i (twoRes G₂ G₂ᴴ) (walkKernel (walkMatrix c (inwardSubcube a₀ n x.1 m)) s
      (scStieltjes ⟨E, η₀⟩) (conj (scStieltjes ⟨E, η₀⟩))) ≤ d₂)
    (hCk : 0 ≤ Ck) (hc' : 0 ≤ c') (hJ : 0 < J)
    (hwalk : ∀ σ : Bool, ∀ y w : inwardSubcube a₀ n x.1 m,
      ‖(if σ then walkKernel (walkMatrix c (inwardSubcube a₀ n x.1 m)) s (scStieltjes ⟨E, η₀⟩) (scStieltjes ⟨E, η₀⟩)
        else walkKernel (walkMatrix c (inwardSubcube a₀ n x.1 m)) s (scStieltjes ⟨E, η₀⟩)
          (conj (scStieltjes ⟨E, η₀⟩))) y w‖ ≤
        Ck * (1 + (supDist y.1 w.1 : ℝ))⁻¹ * Real.exp (-c' * supDist y.1 w.1 / J))
    (hG : ‖G₂‖ ≤ Gb)
    (hagr : ∀ y : inwardSubcube a₀ n x.1 m, (supDist y.1 x.1 : ℝ) ≤ L →
      ‖siteProj M (⟨y.1, inwardSubcube_subset x.1 hm y.2⟩ : cube a₀ n) * (G₁ - extendByZero G₂)‖ ≤ η ∧
      ‖(G₁ - extendByZero G₂) * siteProj M (⟨y.1, inwardSubcube_subset x.1 hm y.2⟩ : cube a₀ n)‖ ≤ η) :
    SiteData G₁ (fun σ => if σ then walkKernel (walkMatrix c (cube a₀ n)) s (scStieltjes ⟨E, η₀⟩) (scStieltjes ⟨E, η₀⟩)
        else walkKernel (walkMatrix c (cube a₀ n)) s (scStieltjes ⟨E, η₀⟩) (conj (scStieltjes ⟨E, η₀⟩)))
      (dispW (heightLength τ η₀) i n) B cI r L (ε₃ / τ) (heightLength τ η₀ ^ (2 : ℝ) * d₂) tl
      (Ck * Real.exp (-c' * r / J)) Gb η (2 * (s ^ Lk / (1 - s))) x := by
  have hL1 : L + 1 ≤ (((m + 1) / 2 : ℕ) : ℝ) := by
    have : (0 : ℝ) ≤ Lk := Nat.cast_nonneg _
    linarith
  have hlam := one_le_norm_walkLambda_upper hE hA hη₀ hη1 hκ
  have hsn : ‖(s : ℂ)‖ = s := by rw [Complex.norm_real, Real.norm_of_nonneg hs0]
  refine siteData_of hm G₁ _ _ B x hL0 hL1 G₂
    (fun σ => if σ then walkKernel (walkMatrix c (inwardSubcube a₀ n x.1 m)) s (scStieltjes ⟨E, η₀⟩)
      (scStieltjes ⟨E, η₀⟩) else walkKernel (walkMatrix c (inwardSubcube a₀ n x.1 m)) s (scStieltjes ⟨E, η₀⟩)
        (conj (scStieltjes ⟨E, η₀⟩))) hb hi ht ?_ ?_ ?_ hG hagr ?_
  · refine twoRes_sg_le ?_ ?_
    · rw [le_div_iff₀ hτ]; linarith
    · rw [le_div_iff₀ hτ]; linarith
  · exact wt_err_le hh i (coord_sub_le_inward hm x.1 i) hd
  · exact fun σ y w hyw => far_entry_le (d := fun y w : inwardSubcube a₀ n x.1 m => supDist y.1 w.1) hCk hc' hJ
      (hwalk σ) y w hyw
  · intro σ y w hy _
    have hin : ∀ v ∈ cube a₀ n, (supDist v x.1 : ℝ) ≤ (L + Lk) + 1 → v ∈ inwardSubcube a₀ n x.1 m := by
      intro v hv hvx
      refine mem_inwardSubcube_of_near hv ?_
      have : ((supDist v x.1 + 1 : ℕ) : ℝ) ≤ (((m + 1) / 2 : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have key : ∀ m₂ : ℂ, 1 ≤ ‖walkLambda (scStieltjes ⟨E, η₀⟩) m₂‖ →
        ‖walkKernel (walkMatrix c (cube a₀ n)) s (scStieltjes ⟨E, η₀⟩) m₂ y w -
          ext (inwardSubcube_subset x.1 hm) (walkKernel (walkMatrix c (inwardSubcube a₀ n x.1 m)) s
            (scStieltjes ⟨E, η₀⟩) m₂) y w‖ ≤ 2 * (s ^ Lk / (1 - s)) := by
      intro m₂ hl
      have hs : ‖(s : ℂ)‖ < ‖walkLambda (scStieltjes ⟨E, η₀⟩) m₂‖ := by rw [hsn]; linarith
      refine (norm_walkKernel_entry_sub_le (inwardSubcube_subset x.1 hm) c hc hdeg x.1 hin hs Lk le_rfl y w
        (mem_ball.2 hy)).trans ?_
      rw [hsn]
      exact loc_err_le hs0 hs1 hl Lk
    cases σ
    · exact key _ hlam.2
    · exact key _ hlam.1

end QD.Lib.M9FullCore
