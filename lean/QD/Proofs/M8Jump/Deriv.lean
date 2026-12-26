module

public import QD.Proofs.M8Jump.Core

/-!
# Lemma 13.7: the derivative in the direction of a subsum

Along `H + W + εV` the upper solutions stay near `g`, the resolvent is differentiable at `ε = 0`,
`∂G = -G(u) (V - τ diag(S ∂g)) G(u)`, and the four bounds hold for it.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator
open Filter QD.Lib.OrbDisplaceZero

namespace QD.M8Jump

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The site bounds of the resolvent of `H + W'` near `g`: it is close to `G`, and `Ψ₋^{-1/2}` is absorbed on one side. -/
lemma Facts.site {d : Data Λ M} (f : Facts d) {W : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hWH : W.IsHermitian)
    (hPW : ‖d.P * orbDisplaceNorm d.γ 0 W * d.P‖ ≤ 2 * d.L ^ (-9800 : ℝ)) {w : Λ → ℂ}
    (hw : ‖w‖ ≤ d.L ^ (-9000 : ℝ)) (x : Λ) :
    (‖siteProj M x * (shiftedResolvent (d.H + W) (walkMatrix d.cf Λ) d.t d.z (d.g + w) - d.G)‖ ≤
        d.C ^ 2 * (d.L ^ (9 : ℝ) * (2 * d.L ^ (-8987 : ℝ)) * (2 * d.h)) ∧
      ‖(shiftedResolvent (d.H + W) (walkMatrix d.cf Λ) d.t d.z (d.g + w) - d.G) * siteProj M x‖ ≤
        d.C ^ 2 * (d.L ^ (9 : ℝ) * (2 * d.L ^ (-8987 : ℝ)) * (2 * d.h))) ∧
      ‖siteProj M x * shiftedResolvent (d.H + W) (walkMatrix d.cf Λ) d.t d.z (d.g + w) * d.Q‖ ≤ 2 * d.L ^ (9 : ℝ) ∧
      ‖d.Q * shiftedResolvent (d.H + W) (walkMatrix d.cf Λ) d.t d.z (d.g + w) * siteProj M x‖ ≤ 2 * d.L ^ (9 : ℝ) := by
  have hYw : ‖d.P * orbDisplaceNorm d.γ 0 (pert (walkMatrix d.cf Λ) d.t W w) * d.P‖ ≤ 2 * d.L ^ (-8987 : ℝ) :=
    f.pert_le (W := W) (k := 0) (fun a ha => by rwa [nonpos_iff_eq_zero.1 ha]) hw 0 le_rfl
  have h1 := f.step hWH hw le_rfl hYw x
  have hr1 := f.resolvent_eq hWH hw
  have hsmall := small_neumann f.h1000 f.h16C
  have hz0 : ∀ {α : Matrix (Λ × Fin M) (Λ × Fin M) ℂ → ℝ} {Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {c : ℝ},
      α (orbDisplaceNorm d.γ 0 Z) ≤ c → ∀ a ≤ (0 : Fin 3 → ℕ), α (orbDisplaceNorm d.γ a Z) ≤ c := by
    intro α Z c hc a ha
    rw [nonpos_iff_eq_zero.1 ha]
    exact hc
  have hendsR : ∀ a ≤ (0 : Fin 3 → ℕ), ‖d.Q * orbDisplaceNorm d.γ a d.G * d.Q‖ ≤ d.L ^ (2 : ℝ) :=
    hz0 (α := fun Z => ‖d.Q * Z * d.Q‖) (f.hends 0 f.h0mem).2.2.1
  have hPx : ‖siteProj M x * orbDisplaceNorm d.γ 0 d.G * d.Q‖ ≤ d.L ^ (9 : ℝ) := ((f.hends 0 f.h0mem).2.2.2 x).1
  have hQx : ‖d.Q * orbDisplaceNorm d.γ 0 d.G * siteProj M x‖ ≤ d.L ^ (9 : ℝ) := ((f.hends 0 f.h0mem).2.2.2 x).2
  have hl := norm_left_le f.split f.hγ (f.hsplit 0 f.h0mem) f.hQP f.hPQ hr1.2 hendsR
    (hz0 (α := fun Z => ‖d.P * Z * d.P‖) hYw) hsmall (hz0 (α := fun Z => ‖siteProj M x * Z * d.Q‖) hPx) 0 le_rfl
  have hrr := norm_right_le f.split f.hγ (f.hsplit 0 f.h0mem) f.hQP f.hPQ hr1.1 hendsR
    (hz0 (α := fun Z => ‖d.P * Z * d.P‖) hYw) hsmall (hz0 (α := fun Z => ‖d.Q * Z * siteProj M x‖) hQx) 0 le_rfl
  rw [orbDisplaceNorm_zero f.hγ.2] at hl hrr
  refine ⟨⟨h1.1, h1.2.1.trans_eq ?_⟩, hl, hrr⟩
  ring

/-- **The derivative at `u` in the direction of a subsum** (proof of Lemma 13.7). -/
theorem Facts.deriv_small {d : Data Λ M} (f : Facts d) {W V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hWH : W.IsHermitian)
    (hVH : V.IsHermitian) (hWP : ∀ a ∈ d.𝒦, ‖d.P * orbDisplaceNorm d.γ a W * d.P‖ ≤ d.L ^ (-9800 : ℝ))
    (hVPk : ∀ a ∈ d.𝒦, ‖d.P * orbDisplaceNorm d.γ a V * d.P‖ ≤ d.L ^ (-9800 : ℝ)) (gc : ℝ → Λ → ℂ)
    (hgc : ∀ ε : ℝ, IsUpperSolution (d.H + W + (ε : ℂ) • V) (walkMatrix d.cf Λ) d.t d.z (gc ε)) :
    ∃ dG : Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
      HasDerivAt (fun ε : ℝ => Matrix.of.symm (shiftedResolvent (d.H + W + (ε : ℂ) • V) (walkMatrix d.cf Λ) d.t d.z
        (gc ε))) (Matrix.of.symm dG) 0 ∧ Small d.γ d.𝒦 d.L d.h d.Qj dG := by
  have hL0 : 0 < d.L := by linarith [f.h1000]
  have hL1 : 1 ≤ d.L := by linarith [f.h1000]
  have hR0 : 0 < d.R := by linarith [f.hR1]
  have hp0 : ∀ a : ℝ, 0 ≤ d.L ^ a := fun a => Real.rpow_nonneg hL0.le a
  have hpw : ∀ a b : ℝ, d.L ^ a * d.L ^ b = d.L ^ (a + b) := fun a b => (Real.rpow_add hL0 a b).symm
  have hmono : ∀ a b : ℝ, a ≤ b → d.L ^ a ≤ d.L ^ b := fun a b => Real.rpow_le_rpow_of_exponent_le hL1
  have he10 : 0 ≤ 2 * d.L ^ (-8987 : ℝ) := mul_nonneg zero_le_two (hp0 _)
  have he01 : d.L ^ (-9800 : ℝ) ≤ d.L ^ (-8987 : ℝ) := hmono _ _ (by norm_num)
  have h9800 : d.L ^ (-9800 : ℝ) ≤ 2 * d.L ^ (-9800 : ℝ) := by linarith [hp0 (-9800)]
  have hsmall := small_neumann f.h1000 f.h16C
  have h2L : (d.L : ℝ) ^ (2 : ℕ) = d.L ^ (2 : ℝ) := (Real.rpow_natCast d.L 2).symm
  have hR5 : d.R ^ 5 ≤ d.L := (pow_le_pow_right₀ f.hR1 (by norm_num)).trans f.hR7
  have hC2 : 0 ≤ d.C ^ 2 := sq_nonneg _
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ, σ = 5 * d.R ^ 2 * d.h := ⟨_, rfl⟩
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = d.C ^ 2 * (d.L ^ (9 : ℝ) * (2 * d.L ^ (-8987 : ℝ)) * (2 * d.h)) := ⟨_, rfl⟩
  have hσ0 : 0 ≤ σ := hσdef ▸ mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) f.hh0.le
  have hδ0 : 0 ≤ δ := hδdef ▸
    mul_nonneg hC2 (mul_nonneg (mul_nonneg (hp0 _) he10) (mul_nonneg zero_le_two f.hh0.le))
  have hendsR : ∀ k ∈ d.𝒦, ∀ a ≤ k, ‖d.Q * orbDisplaceNorm d.γ a d.G * d.Q‖ ≤ d.L ^ (2 : ℝ) :=
    fun k hk a ha => (f.hends a (f.hdown k hk a ha)).2.2.1
  have hsmul : ∀ (k : Fin 3 → ℕ) (c : ℂ) (X' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ),
      orbDisplaceNorm d.γ k (c • X') = c • orbDisplaceNorm d.γ k X' := by
    intro k c X'
    ext p q
    simp only [orbDisplaceNorm, orbDisplace, Matrix.smul_apply, smul_eq_mul]
    ring
  have hrealH : ∀ (c : ℝ) (X' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ), X'.IsHermitian → ((c : ℂ) • X').IsHermitian := by
    intro c X' hX'
    refine Matrix.IsHermitian.ext fun p q => ?_
    rw [Matrix.smul_apply, Matrix.smul_apply, star_smul, hX'.apply, Complex.star_def, Complex.conj_ofReal]
  have hz0 : ∀ {α : Matrix (Λ × Fin M) (Λ × Fin M) ℂ → ℝ} {Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {c : ℝ},
      α (orbDisplaceNorm d.γ 0 Z) ≤ c → ∀ a ≤ (0 : Fin 3 → ℕ), α (orbDisplaceNorm d.γ a Z) ≤ c := by
    intro α Z c hc a ha
    rw [nonpos_iff_eq_zero.1 ha]
    exact hc
  have hWε : ∀ ε : ℝ, (W + (ε : ℂ) • V).IsHermitian := fun ε => hWH.add (hrealH ε V hVH)
  have hWεP : ∀ ε : ℝ, |ε| ≤ 1 → ‖d.P * orbDisplaceNorm d.γ 0 (W + (ε : ℂ) • V) * d.P‖ ≤ 2 * d.L ^ (-9800 : ℝ) := by
    intro ε hε
    rw [QD.Lib.orbDisplaceNorm_add, Matrix.mul_add, Matrix.add_mul, two_mul]
    refine (norm_add_le _ _).trans (add_le_add (hWP 0 f.h0mem) ?_)
    rw [hsmul, Matrix.mul_smul, Matrix.smul_mul, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) hε).trans (hVPk 0 f.h0mem)
  have hrep : ∀ ε : ℝ, |ε| ≤ 1 → ∃ w : Λ → ℂ, ‖w‖ ≤ d.L ^ (-9000 : ℝ) ∧ gc ε = d.g + w := by
    intro ε hε
    refine f.exists_eq_add (hWε ε) (hWεP ε hε) ?_
    rw [← add_assoc]
    exact hgc ε
  have h0abs : |(0 : ℝ)| ≤ 1 := by rw [abs_zero]; exact zero_le_one
  have hRw : ∀ (ε : ℝ) (w : Λ → ℂ), gc ε = d.g + w → shiftedResolvent (d.H + W + (ε : ℂ) • V) (walkMatrix d.cf Λ) d.t d.z (gc ε) =
      shiftedResolvent (d.H + (W + (ε : ℂ) • V)) (walkMatrix d.cf Λ) d.t d.z (d.g + w) := fun ε w hw => by rw [hw, add_assoc]
  have hsite : ∀ ε : ℝ, |ε| ≤ 1 → ∀ x : Λ,
      (‖siteProj M x * (shiftedResolvent (d.H + W + (ε : ℂ) • V) (walkMatrix d.cf Λ) d.t d.z (gc ε) - d.G)‖ ≤
          d.C ^ 2 * (d.L ^ (9 : ℝ) * (2 * d.L ^ (-8987 : ℝ)) * (2 * d.h)) ∧
        ‖(shiftedResolvent (d.H + W + (ε : ℂ) • V) (walkMatrix d.cf Λ) d.t d.z (gc ε) - d.G) * siteProj M x‖ ≤
          d.C ^ 2 * (d.L ^ (9 : ℝ) * (2 * d.L ^ (-8987 : ℝ)) * (2 * d.h))) ∧
        ‖siteProj M x * shiftedResolvent (d.H + W + (ε : ℂ) • V) (walkMatrix d.cf Λ) d.t d.z (gc ε) * d.Q‖ ≤
          2 * d.L ^ (9 : ℝ) ∧
        ‖d.Q * shiftedResolvent (d.H + W + (ε : ℂ) • V) (walkMatrix d.cf Λ) d.t d.z (gc ε) * siteProj M x‖ ≤
          2 * d.L ^ (9 : ℝ) := by
    intro ε hε x
    obtain ⟨w, hw, hgw⟩ := hrep ε hε
    rw [hRw ε w hgw]
    exact f.site (hWε ε) (hWεP ε hε) hw x
  obtain ⟨β, hβdef⟩ : ∃ β : ℝ, β = 2 * d.L ^ (9 : ℝ) * d.L ^ (-9800 : ℝ) * (2 * d.L ^ (9 : ℝ)) := ⟨_, rfl⟩
  have hVP : ‖d.P * V * d.P‖ ≤ d.L ^ (-9800 : ℝ) := by
    have h1 := hVPk 0 f.h0mem
    rwa [orbDisplaceNorm_zero f.hγ.2] at h1
  have hβ : ∀ ε : ℝ, |ε| ≤ 1 → ‖siteTraces (shiftedResolvent (d.H + W + (ε : ℂ) • V) (walkMatrix d.cf Λ) d.t d.z (gc ε) * V *
      shiftedResolvent (d.H + W + ((0 : ℝ) : ℂ) • V) (walkMatrix d.cf Λ) d.t d.z (gc 0))‖ ≤ β := by
    intro ε hε
    have hβ0 : 0 ≤ β := hβdef ▸
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (hp0 _)) (hp0 _)) (mul_nonneg zero_le_two (hp0 _))
    refine (pi_norm_le_iff_of_nonneg hβ0).2 fun x => (norm_siteTrace_le _ x).trans ?_
    set Gε := shiftedResolvent (d.H + W + (ε : ℂ) • V) (walkMatrix d.cf Λ) d.t d.z (gc ε)
    set G0 := shiftedResolvent (d.H + W + ((0 : ℝ) : ℂ) • V) (walkMatrix d.cf Λ) d.t d.z (gc 0)
    have h1 : ‖siteProj M x * Gε * d.Q‖ ≤ 2 * d.L ^ (9 : ℝ) := (hsite ε hε x).2.1
    have h2 : ‖d.Q * G0 * siteProj M x‖ ≤ 2 * d.L ^ (9 : ℝ) := (hsite 0 h0abs x).2.2
    have e : siteProj M x * (Gε * V * G0) * siteProj M x =
        (siteProj M x * Gε * d.Q) * (d.P * V * d.P) * (d.Q * G0 * siteProj M x) := by
      have h3 : ∀ Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, d.Q * (d.P * Z) = Z := fun Z => by
        rw [← Matrix.mul_assoc, f.hQP, Matrix.one_mul]
      have h4 : ∀ Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, d.P * (d.Q * Z) = Z := fun Z => by
        rw [← Matrix.mul_assoc, f.hPQ, Matrix.one_mul]
      simp only [Matrix.mul_assoc, h3, h4]
    rw [e, hβdef]
    exact (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul h1 hVP (norm_nonneg _)
      (mul_nonneg zero_le_two (hp0 _)))) h2 (norm_nonneg _) (mul_nonneg (mul_nonneg zero_le_two (hp0 _)) (hp0 _)))
  obtain ⟨v, hv, hder⟩ := hasDerivAt_resolvent (H := d.H) (W := W) (V := V) (z := d.z) (G := d.G)
    (K := 1 - ((1 - d.t : ℝ) : ℂ) • (twoRes d.G d.G * cplx (walkMatrix d.cf Λ))) (δ := δ)
    (σ := σ) (ρ := 5 * d.R ^ 5) (cf := d.cf) (t := d.t) (β := β) f.hM0 f.hcf0 f.hdeg f.ht11
    (mul_nonneg (by norm_num) (pow_nonneg hR0.le 5)) hσ0 hδ0 rfl f.hKu f.hρ (hσdef ▸ f.hσ) (f.contraction_small hδdef hσdef) gc
    (fun ε => (hgc ε).2.1)
    (fun ε hε x => hδdef ▸ (hsite ε hε x).1) hβ
  refine ⟨_, hder, ?_⟩
  obtain ⟨w, hw, hgw⟩ := hrep 0 h0abs
  set G0 := shiftedResolvent (d.H + W + ((0 : ℝ) : ℂ) • V) (walkMatrix d.cf Λ) d.t d.z (gc 0) with hG0def
  have e0G : G0 = shiftedResolvent (d.H + (W + ((0 : ℝ) : ℂ) • V)) (walkMatrix d.cf Λ) d.t d.z (d.g + w) := hRw 0 w hgw
  set Z := pert (walkMatrix d.cf Λ) d.t V v with hZ
  have hZn : ∀ k ∈ d.𝒦, ∀ a ≤ k, ‖d.P * orbDisplaceNorm d.γ a Z * d.P‖ ≤ (2 * d.L ^ (-8987 : ℝ)) := by
    intro k hk a ha
    refine (norm_weighted_pert_le f.hγ f.hcf0 f.hdeg f.ht11 f.hPn a (hVPk a (f.hdown k hk a ha)) v).trans ?_
    have h1 : d.L ^ (13 : ℝ) * ‖v‖ ≤ d.L ^ (-8987 : ℝ) := by
      refine (mul_le_mul_of_nonneg_left hv (hp0 _)).trans ?_
      have e : d.L ^ (13 : ℝ) * (2 * (5 * d.R ^ 5) * β) = (4 * (10 * d.R ^ 5)) * d.L ^ (-9769 : ℝ) := by
        rw [hβdef, show (-9769 : ℝ) = 13 + 9 + -9800 + 9 by norm_num, ← hpw, ← hpw, ← hpw]
        ring
      rw [e]
      have h40 : 4 * (10 * d.R ^ 5) ≤ d.L ^ (2 : ℝ) := by
        rw [← h2L, sq]
        have h5 : 4 * (10 * d.R ^ 5) = 40 * d.R ^ 5 := by ring
        rw [h5]
        exact mul_le_mul (by linarith [f.h1000]) hR5 (pow_nonneg hR0.le 5) hL0.le
      refine (mul_le_mul_of_nonneg_right h40 (hp0 _)).trans ?_
      rw [hpw]
      exact hmono _ _ (by norm_num)
    rw [two_mul (d.L ^ (-8987 : ℝ))]
    exact add_le_add he01 h1
  have hr1 := f.resolvent_eq (hWε 0) hw
  rw [← e0G] at hr1
  have hYk : ∀ k ∈ d.𝒦, ∀ a ≤ k,
      ‖d.P * orbDisplaceNorm d.γ a (pert (walkMatrix d.cf Λ) d.t (W + ((0 : ℝ) : ℂ) • V) w) * d.P‖ ≤ (2 * d.L ^ (-8987 : ℝ)) := by
    intro k hk
    refine f.pert_le (W := W + ((0 : ℝ) : ℂ) • V) (k := k) (fun a ha => ?_) hw
    rw [Complex.ofReal_zero, zero_smul, add_zero]
    exact (hWP a (f.hdown k hk a ha)).trans h9800
  refine f.small (fun k hk A' B' α β' hα hβ' => ?_) ?_
  · have hl := norm_left_le f.split f.hγ (f.hsplit k hk) f.hQP f.hPQ hr1.2 (hendsR k hk) (hYk k hk) hsmall hα
    have hrr := norm_right_le f.split f.hγ (f.hsplit k hk) f.hQP f.hPQ hr1.1 (hendsR k hk) (hYk k hk) hsmall hβ'
    have hα0 : 0 ≤ α := (norm_nonneg _).trans (hα k le_rfl)
    rw [QD.Lib.OrbDisplace.orbDisplaceNorm_neg, Matrix.mul_neg, Matrix.neg_mul, norm_neg]
    refine (norm_mul_mul_displace_le f.split f.hγ (f.hsplit k hk) f.hQP f.hPQ (mul_nonneg zero_le_two hα0) he10 hl (hZn k hk)
      hrr le_rfl).trans_eq ?_
    ring
  · have hPY := hz0 (α := fun Z' => ‖d.Pj * Z' * d.Pj‖) ((f.hPjn _).trans (hYk 0 f.h0mem 0 le_rfl))
    have hQG := hz0 (α := fun Z' => ‖d.Qj * Z' * d.Qj‖) f.hQjG
    have hl := norm_left_le f.split f.hγ (f.hsplit 0 f.h0mem) f.hQPj f.hPQj hr1.2 hQG hPY hsmall (B := d.Qj) hQG
    have hrr := norm_right_le f.split f.hγ (f.hsplit 0 f.h0mem) f.hQPj f.hPQj hr1.1 hQG hPY hsmall (B := d.Qj) hQG
    have h1 := norm_mul_mul_displace_le f.split f.hγ (f.hsplit 0 f.h0mem) f.hQPj f.hPQj
      (mul_nonneg zero_le_two (hp0 2)) he10 hl (hz0 (α := fun Z' => ‖d.Pj * Z' * d.Pj‖)
      ((f.hPjn _).trans (hZn 0 f.h0mem 0 le_rfl))) hrr (c := 0) le_rfl
    rw [orbDisplaceNorm_zero f.hγ.2] at h1
    rw [Matrix.mul_neg, Matrix.neg_mul, norm_neg]
    refine h1.trans_eq ?_
    ring

end QD.M8Jump
