module

public import QD.Lib.M9FullCore.SiteInst
public import QD.Lib.M9FullCore.FullHyps
public import QD.Lib.M9FullCore.PairNear

/-!
# Lemma 14.20: the hypotheses of Lemma 14.19 on the full cube from all subcubes (Step 2)

proof of Lemma 14.20: "By Lemma 6.17 … the full cube satisfies the hypotheses of Lemma 14.19
at `z₀ = E + iJ^{-10}`". `full_asm` assembles, for the cube `cube a₀ n` with the upper solution `g₁` at `z₀ = ⟨E, η₀⟩`, the
data of every site (`site_inst`: the inward subcube of side `m` with its upper solution at `z₀`, block profile `CzJ^{γ₁}p`,
floor `Cz⁻¹J^{-γ₁}`, tails, errors `≤ ε₃`, displacement `≤ d₂`, walk estimate, agreement rows within `L`) into `full_z0` (once
per coordinate of the displacement weight `dispW h i n`), the per-cell rms (`rmsDeviation_cube_le`, each cell of `𝒢` inside
one subcube's agreement ball) and `change_hyps_full` with `C₂ = Cz`.
-/

@[expose] public section

open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.L2Operator

namespace QD.Lib.M9FullCore

variable {M : ℕ}

/-- **The hypotheses of Lemma 14.19 on the full cube at `z₀`.** -/
theorem full_asm (hM : 1 ≤ M) {a₀ : Fin 3 → ℤ} {n m : ℕ} (hm : m ≤ n) (c : Cond) (hc : ∀ x j, 0 ≤ c x j)
    (hdeg : ∀ x, c.degree x ≤ 1 / 2) {s A E η₀ τ : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (hE : |E| ≤ A) (hA : A < 2)
    (hη₀ : 0 < η₀) (hη1 : η₀ ≤ 1) (hκ : η₀ / (2 * √((4 - A ^ 2) / 64)) ≤ 1 / 2) (hτ : 0 < τ)
    (hh : 0 < heightLength τ η₀)
    {H : Matrix (cube a₀ n × Fin M) (cube a₀ n × Fin M) ℂ} {g₁ : cube a₀ n → ℂ}
    (hup : IsUpperSolution H (walkMatrix c (cube a₀ n)) s ⟨E, η₀⟩ g₁)
    {J γ₁ Cpr qMid Cz r tl tl₁ Ck c' Gb η ε₃ d₂ ε : ℝ} (hJ : 0 < J) (hCz : 0 < Cz) (hK : 0 ≤ Cpr * qMid * J) {L : ℕ} (hL : 0 < L)
    (hrL : r ≤ L) (Lk : ℕ) (hρ : (L : ℝ) + Lk + 2 ≤ (((m + 1) / 2 : ℕ) : ℝ))
    (htl : 0 ≤ tl) (hε₃ : 0 ≤ ε₃) (hd₂ : 0 ≤ d₂) (hCk : 0 ≤ Ck) (hc' : 0 ≤ c') (hGb : 0 ≤ Gb) (hη : 0 < η)
    (htl₁ : tl + (cube a₀ n).card * η ≤ tl₁) {𝒢 : Finpartition (cube a₀ n)}
    (G₂ : ∀ x : cube a₀ n, Matrix (inwardSubcube a₀ n x.1 m × Fin M) (inwardSubcube a₀ n x.1 m × Fin M) ℂ)
    (g₂ : ∀ x : cube a₀ n, inwardSubcube a₀ n x.1 m → ℂ)
    (hb : ∀ x : cube a₀ n, ∀ y w : inwardSubcube a₀ n x.1 m, matOpNorm (block (G₂ x) y w) ≤ Cz * J ^ γ₁ * profile Cpr qMid J y.1 w.1)
    (hi : ∀ x : cube a₀ n, ∀ y : inwardSubcube a₀ n x.1 m,
      Matrix.PosSemidef (matImPart (block (G₂ x) y y) - (((Cz⁻¹ * J ^ (-γ₁) : ℝ)) : ℂ) • 1))
    (ht : ∀ x : cube a₀ n, BlockTailsAtMost r tl (G₂ x))
    (hp : ∀ x : cube a₀ n, τ * matOpNorm (twoRes (G₂ x) (G₂ x)ᴴ - walkKernel (walkMatrix c (inwardSubcube a₀ n x.1 m)) s
      (scStieltjes ⟨E, η₀⟩) (conj (scStieltjes ⟨E, η₀⟩))) ≤ ε₃)
    (hpp : ∀ x : cube a₀ n, τ * matOpNorm (twoRes (G₂ x) (G₂ x) - walkKernel (walkMatrix c (inwardSubcube a₀ n x.1 m)) s
      (scStieltjes ⟨E, η₀⟩) (scStieltjes ⟨E, η₀⟩)) ≤ ε₃)
    (hd : ∀ x : cube a₀ n, ∀ i, displacementError τ η₀ i (twoRes (G₂ x) (G₂ x)ᴴ)
      (walkKernel (walkMatrix c (inwardSubcube a₀ n x.1 m)) s (scStieltjes ⟨E, η₀⟩) (conj (scStieltjes ⟨E, η₀⟩))) ≤ d₂)
    (hwalk : ∀ x : cube a₀ n, ∀ σ : Bool, ∀ y w : inwardSubcube a₀ n x.1 m,
      ‖(if σ then walkKernel (walkMatrix c (inwardSubcube a₀ n x.1 m)) s (scStieltjes ⟨E, η₀⟩) (scStieltjes ⟨E, η₀⟩)
        else walkKernel (walkMatrix c (inwardSubcube a₀ n x.1 m)) s (scStieltjes ⟨E, η₀⟩)
          (conj (scStieltjes ⟨E, η₀⟩))) y w‖ ≤
        Ck * (1 + (supDist y.1 w.1 : ℝ))⁻¹ * Real.exp (-c' * supDist y.1 w.1 / J))
    (hwalk₁ : ∀ σ : Bool, ∀ y w : cube a₀ n,
      ‖(if σ then walkKernel (walkMatrix c (cube a₀ n)) s (scStieltjes ⟨E, η₀⟩) (scStieltjes ⟨E, η₀⟩)
        else walkKernel (walkMatrix c (cube a₀ n)) s (scStieltjes ⟨E, η₀⟩) (conj (scStieltjes ⟨E, η₀⟩))) y w‖ ≤
        Ck * (1 + (supDist y.1 w.1 : ℝ))⁻¹ * Real.exp (-c' * supDist y.1 w.1 / J))
    (hG : ∀ x : cube a₀ n, ‖G₂ x‖ ≤ Gb) (hG₁ : ‖shiftedResolvent H (walkMatrix c (cube a₀ n)) s ⟨E, η₀⟩ g₁‖ ≤ Gb)
    (hagr : ∀ x : cube a₀ n, ∀ y : inwardSubcube a₀ n x.1 m, (supDist y.1 x.1 : ℝ) ≤ L →
      ‖g₁ ⟨y.1, inwardSubcube_subset x.1 hm y.2⟩ - g₂ x y‖ ≤ η ∧
      ‖siteProj M (⟨y.1, inwardSubcube_subset x.1 hm y.2⟩ : cube a₀ n) *
        (shiftedResolvent H (walkMatrix c (cube a₀ n)) s ⟨E, η₀⟩ g₁ - extendByZero (G₂ x))‖ ≤ η ∧
      ‖(shiftedResolvent H (walkMatrix c (cube a₀ n)) s ⟨E, η₀⟩ g₁ - extendByZero (G₂ x)) *
        siteProj M (⟨y.1, inwardSubcube_subset x.1 hm y.2⟩ : cube a₀ n)‖ ≤ η)
    (hrmsQ : ∀ Q ∈ 𝒢.parts, ∃ x : cube a₀ n, Q ⊆ inwardSubcube a₀ n x.1 m ∧ (∀ y ∈ Q, (supDist y x.1 : ℝ) ≤ L) ∧
      rmsDeviation Q (g₂ x) (scStieltjes ⟨E, η₀⟩) + η ≤ ε)
    (hηp : ∀ y w : cube a₀ n, η ≤ Cz * J ^ γ₁ * profile Cpr qMid J y.1 w.1) (hηc : η ≤ (2 * Cz)⁻¹ * J ^ (-γ₁))
    (hτe : τ * (√27 * ((ε₃ / τ + 1 * (Gb * tl + (cube a₀ n).card * (Ck * Real.exp (-c' * r / J)))) +
        (cube a₀ n).card * (1 * (η * (2 * Gb + η) + 2 * (s ^ Lk / (1 - s))))) +
        1 * (Gb * tl₁ + (cube a₀ n).card * (Ck * Real.exp (-c' * r / J)))) ≤ ε)
    (hdC : heightLength τ η₀ ^ (-2 : ℝ) * (√27 * ((heightLength τ η₀ ^ (2 : ℝ) * d₂ +
        ((n : ℝ) / heightLength τ η₀) ^ Numbers.displacementPower *
          (Gb * tl + (cube a₀ n).card * (Ck * Real.exp (-c' * r / J)))) +
        (cube a₀ n).card * (((n : ℝ) / heightLength τ η₀) ^ Numbers.displacementPower *
          (η * (2 * Gb + η) + 2 * (s ^ Lk / (1 - s))))) +
        ((n : ℝ) / heightLength τ η₀) ^ Numbers.displacementPower *
          (Gb * tl₁ + (cube a₀ n).card * (Ck * Real.exp (-c' * r / J)))) ≤ 2 * Cz) :
    let mOf : ℂ → ℂ := fun z => if z.im = 0 then mscBoundary z.re else scStieltjes z
    let G₀ := shiftedResolvent H (walkMatrix c (cube a₀ n)) s ⟨E, η₀⟩ g₁
    M4.IsStabilityBranch H (walkMatrix c (cube a₀ n)) s ⟨E, η₀⟩ g₁ ∧
    (∀ x y : cube a₀ n, matOpNorm (block G₀ x y) ≤ (2 * Cz) * J ^ γ₁ * profile Cpr qMid J x.1 y.1) ∧
    (∀ x : cube a₀ n, Matrix.PosSemidef (matImPart (block G₀ x x) - ((((2 * Cz)⁻¹ * J ^ (-γ₁)) : ℝ) : ℂ) • 1)) ∧
    τ * matOpNorm (twoRes G₀ G₀ᴴ - walkKernel (walkMatrix c (cube a₀ n)) s (mOf ⟨E, η₀⟩) (conj (mOf ⟨E, η₀⟩))) ≤ ε ∧
    τ * matOpNorm (twoRes G₀ G₀ - walkKernel (walkMatrix c (cube a₀ n)) s (mOf ⟨E, η₀⟩) (mOf ⟨E, η₀⟩)) ≤ ε ∧
    (∀ Q ∈ 𝒢.parts, rmsDeviation Q g₁ (mOf ⟨E, η₀⟩) ≤ ε) ∧
    (∀ k, displacementError τ η₀ k (twoRes G₀ G₀ᴴ)
      (walkKernel (walkMatrix c (cube a₀ n)) s (mOf ⟨E, η₀⟩) (conj (mOf ⟨E, η₀⟩))) ≤ 2 * Cz) ∧
    BlockTailsAtMost r tl₁ G₀ := by
  intro mOf G₀
  have hWt0 : 0 ≤ ((n : ℝ) / heightLength τ η₀) ^ Numbers.displacementPower := by positivity
  have hkf : 0 ≤ Ck * Real.exp (-c' * r / J) := by positivity
  have hηK : 0 ≤ 2 * (s ^ Lk / (1 - s)) := by
    have : 0 < 1 - s := by linarith
    positivity
  have hsite : ∀ i : Fin 3, ∀ x : cube a₀ n, SiteData G₀ _ (dispW (heightLength τ η₀) i n)
      (fun y w => Cz * J ^ γ₁ * profile Cpr qMid J y w) (Cz⁻¹ * J ^ (-γ₁)) r L (ε₃ / τ)
      (heightLength τ η₀ ^ (2 : ℝ) * d₂) tl
      (Ck * Real.exp (-c' * r / J)) Gb η (2 * (s ^ Lk / (1 - s))) x := fun i x =>
    site_inst hm c hc hdeg hs0 hs1 hE hA hη₀ hη1 hκ hτ hh i G₀ x (Nat.cast_nonneg L) Lk hρ (G₂ x) (hb x) (hi x) (ht x)
      (hp x) (hpp x) (hd x i) hCk hc' hJ (hwalk x) (hG x) fun y hy => ⟨(hagr x y hy).2.1, (hagr x y hy).2.2⟩
  have hK₁ := fun σ (y w : cube a₀ n) (hyw : r < (supDist y.1 w.1 : ℝ)) =>
    far_entry_le (d := fun y w : cube a₀ n => supDist y.1 w.1) (r := r) hCk hc' hJ (hwalk₁ σ) y w hyw
  have hB0 : ∀ y w, 0 ≤ Cz * J ^ γ₁ * profile Cpr qMid J y w := fun y w => by
    refine mul_nonneg (mul_nonneg hCz.le (Real.rpow_nonneg hJ.le _)) ?_
    unfold profile
    have h1 := div_nonneg (Nat.cast_nonneg (α := ℝ) (supDist y w)) hK
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by linarith) _)
  have hF := fun i : Fin 3 => full_z0 hM a₀ hL hrL G₀ _ (dispW (heightLength τ η₀) i n) hWt0 (fun y w => by
      have := norm_dispW_le hh i n (y - w); push_cast at this; exact this) hB0
      (div_nonneg hε₃ hτ.le) (mul_nonneg (by positivity) hd₂) htl hkf hGb hη hηK htl₁ hK₁ (hsite i)
  obtain ⟨hblk, him, htail, hX, -⟩ := hF 0
  have hG₀ : ‖G₀‖ ≤ Gb := hG₁
  have htl₁0 : 0 ≤ tl₁ := le_trans (add_nonneg htl (mul_nonneg (Nat.cast_nonneg _) hη.le)) htl₁
  have hrms : ∀ Q ∈ 𝒢.parts, rmsDeviation Q g₁ (scStieltjes ⟨E, η₀⟩) ≤ ε := by
    intro Q hQ
    obtain ⟨x, hQx, hQL, hle⟩ := hrmsQ Q hQ
    have h1 := rmsDeviation_cube_le (inwardSubcube_subset x.1 hm) hQx (g₁ := g₁) (g₂' := g₂ x) (g₂ := g₂ x)
      (m := scStieltjes ⟨E, η₀⟩) (m' := scStieltjes ⟨E, η₀⟩) hη.le le_rfl
      (fun y hy => (hagr x y (hQL y.1 hy)).1) (fun y => by rw [sub_self, norm_zero])
    rw [sub_self, norm_zero, add_zero, add_zero] at h1
    linarith
  have hRc : ∀ k : Fin 3, ∀ y w : cube a₀ n, |y.1 k - w.1 k| ≤ (n : ℤ) := by
    intro k y w
    have hy := (mem_cube_iff.1 y.2) k
    have hw := (mem_cube_iff.1 w.2) k
    rw [abs_le]; constructor <;> linarith [hy.1, hy.2, hw.1, hw.2]
  have hdisp : ∀ k, displacementError τ (⟨E, η₀⟩ : ℂ).im k (twoRes G₀ G₀ᴴ)
      (walkKernel (walkMatrix c (cube a₀ n)) s (scStieltjes ⟨E, η₀⟩) (conj (scStieltjes ⟨E, η₀⟩))) ≤
      heightLength τ η₀ ^ (-2 : ℝ) * (√27 * ((heightLength τ η₀ ^ (2 : ℝ) * d₂ +
        ((n : ℝ) / heightLength τ η₀) ^ Numbers.displacementPower *
          (Gb * tl + (cube a₀ n).card * (Ck * Real.exp (-c' * r / J)))) +
        (cube a₀ n).card * (((n : ℝ) / heightLength τ η₀) ^ Numbers.displacementPower *
          (η * (2 * Gb + η) + 2 * (s ^ Lk / (1 - s))))) +
        ((n : ℝ) / heightLength τ η₀) ^ Numbers.displacementPower *
          (Gb * tl₁ + (cube a₀ n).card * (Ck * Real.exp (-c' * r / J)))) := by
    intro k
    rw [displacementError_eq k (hRc k)]
    refine mul_le_mul_of_nonneg_left ((hF k).2.2.2.2.trans ?_) (Real.rpow_nonneg hh.le _)
    have hP := mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg 27) (Nat.cast_nonneg (α := ℝ) (cube a₀ n).card))
      hWt0) hη.le
    have hQ := mul_nonneg hWt0 htl₁0
    nlinarith [mul_nonneg hP (sub_nonneg.2 hG₀), mul_nonneg hQ (sub_nonneg.2 hG₀)]
  have hX' : ∀ σ, ‖twoRes G₀ (sg σ G₀) - (if σ then walkKernel (walkMatrix c (cube a₀ n)) s (scStieltjes ⟨E, η₀⟩)
      (scStieltjes ⟨E, η₀⟩) else walkKernel (walkMatrix c (cube a₀ n)) s (scStieltjes ⟨E, η₀⟩)
        (conj (scStieltjes ⟨E, η₀⟩)))‖ ≤
      √27 * ((ε₃ / τ + 1 * (Gb * tl + (cube a₀ n).card * (Ck * Real.exp (-c' * r / J)))) +
        (cube a₀ n).card * (1 * (η * (2 * Gb + η) + 2 * (s ^ Lk / (1 - s))))) +
        1 * (Gb * tl₁ + (cube a₀ n).card * (Ck * Real.exp (-c' * r / J))) := by
    intro σ
    refine (hX σ).trans ?_
    have hP := mul_nonneg (mul_nonneg (Real.sqrt_nonneg 27) (Nat.cast_nonneg (α := ℝ) (cube a₀ n).card)) hη.le
    nlinarith [mul_nonneg hP (sub_nonneg.2 hG₀), mul_nonneg htl₁0 (sub_nonneg.2 hG₀)]
  exact change_hyps_full (z₀ := ⟨E, η₀⟩) hη₀ hup hJ hτ.le hblk him hηp hηc hX' hτe hrms hdisp (fun _ => hdC) htail

end QD.Lib.M9FullCore
