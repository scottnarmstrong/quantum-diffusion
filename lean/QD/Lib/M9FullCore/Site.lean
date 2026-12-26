module

public import QD.Lib.M9FullCore.FullZ0
public import QD.Lib.M9FullCore.Geometry
public import QD.Lib.M9FullCore.Disp
public import QD.Lib.M9FullCore.KernFar

/-!
# Lemma 14.20: the data of one site of the full cube (Step 2)

At a site `x` of the cube `cube a₀ n`, the inward subcube `inwardSubcube a₀ n x m`
(`Geometry`) with its resolvent and kernels at `z₀` gives `SiteData` (`FullZ0`):
* `twoRes_sg_le`: the two errors `‖𝒳(G, G or Gᴴ) - K‖` in the `sg σ` form of `full_z0`;
* `wt_err_le`: the weighted displacement error from the displacement error (`displacementError_eq`);
* `siteData_of`: the assembly, with the sites within `L` of `x` inside the subcube (`mem_inwardSubcube_of_near`).
-/

@[expose] public section

open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.L2Operator

namespace QD.Lib.M9FullCore

variable {M : ℕ}

/-- Both two-resolvent errors in the `sg σ` form. -/
lemma twoRes_sg_le {Λ : Finset (Fin 3 → ℤ)} {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {Kp Kpp : Matrix Λ Λ ℂ} {e : ℝ}
    (hp : matOpNorm (twoRes G Gᴴ - Kp) ≤ e) (hpp : matOpNorm (twoRes G G - Kpp) ≤ e) :
    ∀ σ, ‖twoRes G (sg σ G) - (if σ then Kpp else Kp)‖ ≤ e := by
  intro σ
  cases σ
  · simpa [sg, QD.Lib.Moment.matOpNorm_eq_norm] using hp
  · simpa [sg, QD.Lib.Moment.matOpNorm_eq_norm] using hpp

/-- The weighted displacement error from the displacement error. -/
lemma wt_err_le {Λ : Finset (Fin 3 → ℤ)} {τ η d : ℝ} (hh : 0 < heightLength τ η) (i : Fin 3) {R : ℤ}
    (hR : ∀ x y : Λ, |x.1 i - y.1 i| ≤ R) {X K : Matrix Λ Λ ℂ} (hd : displacementError τ η i X K ≤ d) :
    ‖wt (dispW (heightLength τ η) i R) (X - K)‖ ≤ heightLength τ η ^ (2 : ℝ) * d := by
  rw [displacementError_eq i hR] at hd
  have hp : 0 < heightLength τ η ^ (2 : ℝ) := Real.rpow_pos_of_pos hh _
  have e : heightLength τ η ^ (2 : ℝ) * heightLength τ η ^ (-2 : ℝ) = 1 := by
    rw [← Real.rpow_add hh]
    norm_num
  calc ‖wt (dispW (heightLength τ η) i R) (X - K)‖
      = heightLength τ η ^ (2 : ℝ) * (heightLength τ η ^ (-2 : ℝ) * ‖wt (dispW (heightLength τ η) i R) (X - K)‖) := by
        rw [← mul_assoc, e, one_mul]
    _ ≤ heightLength τ η ^ (2 : ℝ) * d := mul_le_mul_of_nonneg_left hd hp.le

/-- **The data of one site** from its inward subcube. -/
theorem siteData_of {a₀ : Fin 3 → ℤ} {n m : ℕ} (hm : m ≤ n) (G₁ : Matrix (cube a₀ n × Fin M) (cube a₀ n × Fin M) ℂ)
    (K₁ : Bool → Matrix (cube a₀ n) (cube a₀ n) ℂ) (ω : (Fin 3 → ℤ) → ℂ) (B : (Fin 3 → ℤ) → (Fin 3 → ℤ) → ℝ)
    {c r L e₀ ed tl kf Gb η ηK : ℝ} (x : cube a₀ n) (hL0 : 0 ≤ L) (hL : L + 1 ≤ (((m + 1) / 2 : ℕ) : ℝ))
    (G₂ : Matrix (inwardSubcube a₀ n x.1 m × Fin M) (inwardSubcube a₀ n x.1 m × Fin M) ℂ)
    (K₂ : Bool → Matrix (inwardSubcube a₀ n x.1 m) (inwardSubcube a₀ n x.1 m) ℂ)
    (hb : ∀ y w : inwardSubcube a₀ n x.1 m, matOpNorm (block G₂ y w) ≤ B y.1 w.1)
    (hi : ∀ y : inwardSubcube a₀ n x.1 m, Matrix.PosSemidef (matImPart (block G₂ y y) - (c : ℂ) • 1))
    (ht : BlockTailsAtMost r tl G₂) (he : ∀ σ, ‖twoRes G₂ (sg σ G₂) - K₂ σ‖ ≤ e₀)
    (hd : ‖wt ω (twoRes G₂ (sg false G₂) - K₂ false)‖ ≤ ed)
    (hkf : ∀ σ, ∀ y w : inwardSubcube a₀ n x.1 m, r < (supDist y.1 w.1 : ℝ) → ‖K₂ σ y w‖ ≤ kf) (hG : ‖G₂‖ ≤ Gb)
    (hagr : ∀ y : inwardSubcube a₀ n x.1 m, (supDist y.1 x.1 : ℝ) ≤ L →
      ‖siteProj M (⟨y.1, inwardSubcube_subset x.1 hm y.2⟩ : cube a₀ n) * (G₁ - extendByZero G₂)‖ ≤ η ∧
      ‖(G₁ - extendByZero G₂) * siteProj M (⟨y.1, inwardSubcube_subset x.1 hm y.2⟩ : cube a₀ n)‖ ≤ η)
    (hK : ∀ σ, ∀ y w : cube a₀ n, (supDist y.1 x.1 : ℝ) ≤ L → (supDist y.1 w.1 : ℝ) ≤ r →
      ‖K₁ σ y w - ext (inwardSubcube_subset x.1 hm) (K₂ σ) y w‖ ≤ ηK) :
    SiteData G₁ K₁ ω B c r L e₀ ed tl kf Gb η ηK x := by
  have hin : ∀ y : cube a₀ n, (supDist y.1 x.1 : ℝ) ≤ L → y.1 ∈ inwardSubcube a₀ n x.1 m := fun y hy => by
    refine mem_inwardSubcube_of_near y.2 ?_
    have : (supDist y.1 x.1 : ℝ) + 1 ≤ (((m + 1) / 2 : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  refine ⟨inwardSubcube a₀ n x.1 m, inwardSubcube_subset x.1 hm, G₂, K₂, ?_, hb, hi, ht, he, hd, hkf, hG,
    fun y hy => ?_⟩
  · exact hin x (by rw [QD.Lib.Walk.supDist_self, Nat.cast_zero]; exact hL0)
  · have hy2 := hagr ⟨y.1, hin y hy⟩ hy
    exact ⟨hy2.1, hy2.2, fun σ w hw => hK σ y w hy hw⟩

end QD.Lib.M9FullCore
