module

public import QD.Defs.M1.Shifted
public import QD.Defs.M1.Walk
public import QD.Proofs.M8Jump.Perturb
public import QD.Proofs.M8Jump.Solve
public import QD.Defs.Model.Semicircle
public import QD.Lib.Resolvent
public import QD.Lib.OrdersUpTo
public import QD.Lib.M8Shared
public import QD.Lib.UpperUniqueHermitian

/-!
# Lemma 13.7: the two bounds on the change of the resolvent

At one parameter `z`: the data of the input (`Data`, `Facts`), the Neumann step
`G(u, w) = G - G Y G(u, w)`, the solution of the trace equation near `g`, and the four bounds for the change and for the
derivative.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator
open Filter QD.Lib.M8Shared QD.Lib.OrbDisplaceZero

namespace QD.M8Jump

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The data of the input at one parameter `z`: `G` its shifted resolvent with trace field `g`, `𝒦` the retained orders,
`P = Ψ₋^{1/2}`, `Q = Ψ₋^{-1/2}`, `Pj = Ψ_j^{1/2}`, `Qj = Ψ_j^{-1/2}`, `L = ℓ_in`, `C` the splitting constant, `h = h_j`. -/
structure Data (Λ : Finset (Fin 3 → ℤ)) (M : ℕ) where
  cf : Cond
  t : ℝ
  L : ℝ
  R : ℝ
  C : ℝ
  z : ℂ
  H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ
  g : Λ → ℂ
  G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ
  γ : ℕ → ℝ
  𝒦 : Finset (Fin 3 → ℕ)
  P : Matrix (Λ × Fin M) (Λ × Fin M) ℂ
  Q : Matrix (Λ × Fin M) (Λ × Fin M) ℂ
  Pj : Matrix (Λ × Fin M) (Λ × Fin M) ℂ
  Qj : Matrix (Λ × Fin M) (Λ × Fin M) ℂ
  h : ℝ

/-- What the proof knows about the data before the correction. -/
structure Facts (d : Data Λ M) : Prop where
  split : QD.M2SplitClaim.Stmt
  hM0 : 0 < M
  hcf0 : ∀ x i, 0 ≤ d.cf x i
  hdeg : ∀ x, d.cf.degree x ≤ 1 / 2
  h1000 : 1000 ≤ d.L
  h16C : 16 * d.C ^ 2 ≤ d.L
  hR1 : 1 ≤ d.R
  hR7 : d.R ^ 7 ≤ d.L
  ht00 : 0 ≤ d.t
  ht11 : d.t ≤ 1
  hh0 : 0 < d.h
  hτh : (1 - d.t) * d.h ^ 2 ≤ 1
  hγ : IsDenominatorSeq d.γ
  hH : d.H.IsHermitian
  hup : IsUpperSolution d.H (walkMatrix d.cf Λ) d.t d.z d.g
  hGj : d.G = shiftedResolvent d.H (walkMatrix d.cf Λ) d.t d.z d.g
  hIm : ∀ x, (d.R ^ 2)⁻¹ ≤ (d.g x).im
  hKu : IsUnit (1 - ((1 - d.t : ℝ) : ℂ) • (twoRes d.G d.G * cplx (walkMatrix d.cf Λ)))
  hρ : ∀ x, ∑ y, ‖(1 - ((1 - d.t : ℝ) : ℂ) • (twoRes d.G d.G * cplx (walkMatrix d.cf Λ)))⁻¹ x y‖ ≤ 5 * d.R ^ 5
  hQP : d.Q * d.P = 1
  hPQ : d.P * d.Q = 1
  hPn : (1 - d.t) * ‖d.P‖ ^ 2 ≤ d.L ^ (13 : ℝ)
  hQPj : d.Qj * d.Pj = 1
  hPQj : d.Pj * d.Qj = 1
  hPjn : ∀ Z, ‖d.Pj * Z * d.Pj‖ ≤ ‖d.P * Z * d.P‖
  hQjG : ‖d.Qj * orbDisplaceNorm d.γ 0 d.G * d.Qj‖ ≤ d.L ^ (2 : ℝ)
  h0mem : (0 : Fin 3 → ℕ) ∈ d.𝒦
  hdown : ∀ k ∈ d.𝒦, ∀ c ≤ k, c ∈ d.𝒦
  hsplit : ∀ k ∈ d.𝒦, SplitBound d.γ k d.C
  hends : ∀ k ∈ d.𝒦, ‖orbDisplaceNorm d.γ k d.G * d.Q‖ ≤ d.h ∧ ‖d.Q * orbDisplaceNorm d.γ k d.G‖ ≤ d.h ∧
    ‖d.Q * orbDisplaceNorm d.γ k d.G * d.Q‖ ≤ d.L ^ (2 : ℝ) ∧
    ∀ x : Λ, ‖siteProj M x * orbDisplaceNorm d.γ k d.G * d.Q‖ ≤ d.L ^ (9 : ℝ) ∧
      ‖d.Q * orbDisplaceNorm d.γ k d.G * siteProj M x‖ ≤ d.L ^ (9 : ℝ)
  hσ : ∀ x : Λ, ‖siteProj M x * d.G‖ ≤ 5 * d.R ^ 2 * d.h ∧ ‖d.G * siteProj M x‖ ≤ 5 * d.R ^ 2 * d.h

/-- The four bounds of the lemma for a change `D` of the resolvent, at the retained orders `𝒦`, with `L = ℓ_in`, `h = h_j` and
`Qj = Ψ_j^{-1/2}`. -/
structure Small (γ : ℕ → ℝ) (𝒦 : Finset (Fin 3 → ℕ)) (L h : ℝ) (Qj D : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop where
  norm : ∀ k ∈ 𝒦,
    matOpNorm (orbDisplaceNorm γ k D) ≤ L ^ (-1000 : ℝ) * h ^ 2 ∧
    (∀ x y : Λ, matOpNorm (siteProj M x * orbDisplaceNorm γ k D * siteProj M y) ≤ L ^ (-1000 : ℝ)) ∧
    ∀ x : Λ, matOpNorm (siteProj M x * orbDisplaceNorm γ k D) + matOpNorm (orbDisplaceNorm γ k D * siteProj M x) ≤
      L ^ (-1000 : ℝ) * h
  weighted : matOpNorm (Qj * D * Qj) ≤ L ^ (-1000 : ℝ)

/-- `c L^a ≤ L^b` when `c ≤ L` and `a + 1 ≤ b`. -/
lemma mul_rpow_le {L c a b : ℝ} (hL : 1 ≤ L) (hc : c ≤ L) (hab : a + 1 ≤ b) : c * L ^ a ≤ L ^ b := by
  have hL0 : 0 < L := by linarith
  refine (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hL0.le a)).trans ?_
  have e : L * L ^ a = L ^ (a + 1) := by rw [Real.rpow_add hL0, Real.rpow_one, mul_comm]
  rw [e]
  exact Real.rpow_le_rpow_of_exponent_le hL hab

/-- `τ diag(S w)` between the square roots of a weight of norm at most `N / τ`. -/
lemma norm_weighted_pert_le {γ : ℕ → ℝ} (hγ : IsDenominatorSeq γ) {cf : Cond} (hcf : ∀ x j, 0 ≤ cf x j)
    (hdeg : ∀ x, cf.degree x ≤ 1 / 2) {t N ew : ℝ} (ht : t ≤ 1) {P W : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hP : (1 - t) * ‖P‖ ^ 2 ≤ N) (a : Fin 3 → ℕ) (hW : ‖P * orbDisplaceNorm γ a W * P‖ ≤ ew) (w : Λ → ℂ) :
    ‖P * orbDisplaceNorm γ a (pert (walkMatrix cf Λ) t W w) * P‖ ≤ ew + N * ‖w‖ := by
  have hτ : 0 ≤ 1 - t := by linarith
  have hN : 0 ≤ N := le_trans (mul_nonneg hτ (sq_nonneg _)) hP
  set D : Matrix (Λ × Fin M) (Λ × Fin M) ℂ := orbDiag (cplx (walkMatrix cf Λ) *ᵥ w) with hD
  have hDn : ‖orbDisplaceNorm γ a D‖ ≤ ‖w‖ := by
    rcases eq_or_ne a 0 with rfl | ha
    · rw [orbDisplaceNorm_zero hγ.2]
      exact norm_diagonal_le_of (norm_nonneg _) fun p =>
        (norm_le_pi_norm (cplx (walkMatrix cf Λ) *ᵥ w) p.1).trans (norm_walk_mulVec_le hcf hdeg w)
    · rw [hD, orbDisplaceNorm_orbDiag γ ha, norm_zero]
      exact norm_nonneg _
  have e : orbDisplaceNorm γ a (pert (walkMatrix cf Λ) t W w) =
      orbDisplaceNorm γ a W - ((1 - t : ℝ) : ℂ) • orbDisplaceNorm γ a D := by
    have h : ∀ (c : ℂ) (X : Matrix (Λ × Fin M) (Λ × Fin M) ℂ),
        orbDisplaceNorm γ a (c • X) = c • orbDisplaceNorm γ a X := by
      intro c X
      ext p q
      simp only [orbDisplaceNorm, orbDisplace, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [pert_eq, orbDisplaceNorm_sub, h]
  rw [e, Matrix.mul_sub, Matrix.sub_mul]
  refine (norm_sub_le _ _).trans (add_le_add hW ?_)
  rw [Matrix.mul_smul, Matrix.smul_mul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hτ]
  refine le_trans (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
    (norm_nonneg _))) hτ) ?_
  have h1 := mul_le_mul hP hDn (norm_nonneg _) hN
  refine le_trans ?_ h1
  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hDn (norm_nonneg P)) (norm_nonneg P)) hτ
  have h3 : (1 - t) * (‖P‖ * ‖orbDisplaceNorm γ a D‖ * ‖P‖) = (1 - t) * ‖P‖ ^ 2 * ‖orbDisplaceNorm γ a D‖ := by ring
  exact h3.le

/-- `C² ℓ_in² ‖Ψ₋^{1/2} Y Ψ₋^{1/2}‖ ≤ 1/2`, the smallness of the Neumann series. -/
lemma small_neumann {L C : ℝ} (hL : 1000 ≤ L) (hC : 16 * C ^ 2 ≤ L) :
    C ^ 2 * L ^ (2 : ℝ) * (2 * L ^ (-8987 : ℝ)) ≤ 1 / 2 := by
  have hL0 : 0 < L := by linarith
  have e : C ^ 2 * L ^ (2 : ℝ) * (2 * L ^ (-8987 : ℝ)) = (2 * C ^ 2) * L ^ (-8985 : ℝ) := by
    rw [show (-8985 : ℝ) = 2 + -8987 by norm_num, Real.rpow_add hL0]
    ring
  have := sq_nonneg C
  rw [e]
  refine (mul_rpow_le (b := -1) (by linarith) (by linarith) (by norm_num)).trans ?_
  rw [Real.rpow_neg_one, one_div]
  exact inv_anti₀ two_pos (by linarith)

lemma ball_le {L R : ℝ} (hL : 1000 ≤ L) (hR : 1 ≤ R) (hR7 : R ^ 7 ≤ L) : L ^ (-9000 : ℝ) ≤ (R ^ 2)⁻¹ := by
  have hR0 : 0 < R := by linarith
  have h4 : L ^ (-9000 : ℝ) ≤ L⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  exact h4.trans (inv_anti₀ (pow_pos hR0 2) ((pow_le_pow_right₀ hR (by norm_num)).trans hR7))

/-- The perturbed matrix is invertible for every small change `w` of the trace field. -/
lemma Facts.isUnit_pert {d : Data Λ M} (f : Facts d) {W : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hWH : W.IsHermitian)
    {w : Λ → ℂ} (hw : ‖w‖ ≤ d.L ^ (-9000 : ℝ)) :
    IsUnit (shiftedArg (d.H + W) (walkMatrix d.cf Λ) d.t d.z (d.g + w)) ∧ ∀ x, 0 ≤ ((d.g + w) x).im := by
  obtain ⟨cf, t, ℓin, R, C, z, H, g, G, γ, 𝒦, P, Q, Pj, Qj, h⟩ := d
  obtain ⟨split, hM0, hcf0, hdeg, h1000, h16C,
    hR1, hR7, ht00, ht11, hh0, hτh, hγ, hH, hup, hGj, hIm, hKu, hρ,
    hQP, hPQ, hPn, hQPj, hPQj, hPjn, hQjG, h0mem, hdown, hsplit, hends, hσ⟩ := f
  dsimp only at *
  obtain ⟨S, hS⟩ : ∃ S, S = walkMatrix cf Λ := ⟨_, rfl⟩
  simp only [← hS] at hup hGj hKu hρ ⊢
  have hL0 : 0 < ℓin := by linarith
  have hL1 : 1 ≤ ℓin := by linarith
  have hR0 : 0 < R := by linarith
  have hτ0 : 0 ≤ 1 - t := by linarith
  have hpw : ∀ a b : ℝ, ℓin ^ a * ℓin ^ b = ℓin ^ (a + b) := fun a b => (Real.rpow_add hL0 a b).symm
  have hmono : ∀ a b : ℝ, a ≤ b → ℓin ^ a ≤ ℓin ^ b := fun a b => Real.rpow_le_rpow_of_exponent_le hL1
  have hp0 : ∀ a : ℝ, 0 ≤ ℓin ^ a := fun a => Real.rpow_nonneg hL0.le a
  have h2L : (ℓin : ℝ) ^ (2 : ℕ) = ℓin ^ (2 : ℝ) := (Real.rpow_natCast ℓin 2).symm
  have hzpos : 0 < z.im := hup.1
  have h1 : ∀ y, 0 ≤ ((g + w) y).im := by
    intro y
    have h2 : |(w y).im| ≤ ℓin ^ (-9000 : ℝ) := (Complex.abs_im_le_norm _).trans ((norm_le_pi_norm w y).trans hw)
    have h3 := ball_le h1000 hR1 hR7
    rw [Pi.add_apply, Complex.add_im]
    have := (abs_le.1 h2).1
    have := hIm y
    linarith
  refine ⟨?_, h1⟩
  refine QD.Lib.Resolvent.isUnit_arg (hH.add hWH) t z (g + w) fun x => ?_
  have h2 : 0 ≤ (S *ᵥ fun y => ((g + w) y).im) x :=
    Finset.sum_nonneg fun y _ => mul_nonneg (hS ▸ QD.Lib.Walk.walkMatrix_nonneg hcf0 hdeg x y) (h1 y)
  have h3 := mul_nonneg hτ0 h2
  linarith

/-- The resolvent identity for the input `H + W` at the trace field `g + w`. -/
lemma Facts.resolvent_eq {d : Data Λ M} (f : Facts d) {W : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hWH : W.IsHermitian)
    {w : Λ → ℂ} (hw : ‖w‖ ≤ d.L ^ (-9000 : ℝ)) :
    shiftedResolvent (d.H + W) (walkMatrix d.cf Λ) d.t d.z (d.g + w) =
        d.G - d.G * pert (walkMatrix d.cf Λ) d.t W w * shiftedResolvent (d.H + W) (walkMatrix d.cf Λ) d.t d.z (d.g + w) ∧
      shiftedResolvent (d.H + W) (walkMatrix d.cf Λ) d.t d.z (d.g + w) =
        d.G - shiftedResolvent (d.H + W) (walkMatrix d.cf Λ) d.t d.z (d.g + w) * pert (walkMatrix d.cf Λ) d.t W w * d.G := by
  have h1 := (f.isUnit_pert hWH hw).1
  rw [shiftedArg_pert] at h1
  have hAs : IsUnit (shiftedArg d.H (walkMatrix d.cf Λ) d.t d.z d.g) := f.hup.2.1.1
  have e : shiftedResolvent (d.H + W) (walkMatrix d.cf Λ) d.t d.z (d.g + w) =
      (shiftedArg d.H (walkMatrix d.cf Λ) d.t d.z d.g + pert (walkMatrix d.cf Λ) d.t W w)⁻¹ := by
    rw [shiftedResolvent, shiftedArg_pert]
  have hG : d.G = (shiftedArg d.H (walkMatrix d.cf Λ) d.t d.z d.g)⁻¹ := f.hGj
  rw [e, hG]
  exact inv_add_eq hAs h1

/-- `‖Ψ₋^{1/2} Y^{(a)} Ψ₋^{1/2}‖` is small on the ball (proof of Lemma 13.7). -/
lemma Facts.pert_le {d : Data Λ M} (f : Facts d) {W : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {k : Fin 3 → ℕ}
    (hW : ∀ a ≤ k, ‖d.P * orbDisplaceNorm d.γ a W * d.P‖ ≤ 2 * d.L ^ (-9800 : ℝ)) {w : Λ → ℂ}
    (hw : ‖w‖ ≤ d.L ^ (-9000 : ℝ)) :
    ∀ a ≤ k, ‖d.P * orbDisplaceNorm d.γ a (pert (walkMatrix d.cf Λ) d.t W w) * d.P‖ ≤ 2 * d.L ^ (-8987 : ℝ) := by
  obtain ⟨cf, t, ℓin, R, C, z, H, g, G, γ, 𝒦, P, Q, Pj, Qj, h⟩ := d
  obtain ⟨split, hM0, hcf0, hdeg, h1000, h16C,
    hR1, hR7, ht00, ht11, hh0, hτh, hγ, hH, hup, hGj, hIm, hKu, hρ,
    hQP, hPQ, hPn, hQPj, hPQj, hPjn, hQjG, h0mem, hdown, hsplit, hends, hσ⟩ := f
  dsimp only at *
  obtain ⟨S, hS⟩ : ∃ S, S = walkMatrix cf Λ := ⟨_, rfl⟩
  simp only [← hS] at hup hGj hKu hρ ⊢
  have hL0 : 0 < ℓin := by linarith
  have hL1 : 1 ≤ ℓin := by linarith
  have hR0 : 0 < R := by linarith
  have hτ0 : 0 ≤ 1 - t := by linarith
  have hpw : ∀ a b : ℝ, ℓin ^ a * ℓin ^ b = ℓin ^ (a + b) := fun a b => (Real.rpow_add hL0 a b).symm
  have hmono : ∀ a b : ℝ, a ≤ b → ℓin ^ a ≤ ℓin ^ b := fun a b => Real.rpow_le_rpow_of_exponent_le hL1
  have hp0 : ∀ a : ℝ, 0 ≤ ℓin ^ a := fun a => Real.rpow_nonneg hL0.le a
  have h2L : (ℓin : ℝ) ^ (2 : ℕ) = ℓin ^ (2 : ℝ) := (Real.rpow_natCast ℓin 2).symm
  intro a ha
  rw [hS]
  refine (norm_weighted_pert_le hγ hcf0 hdeg ht11 hPn a (hW a ha) w).trans ?_
  have h1 : ℓin ^ (13 : ℝ) * ‖w‖ ≤ ℓin ^ (-8987 : ℝ) := by
    refine (mul_le_mul_of_nonneg_left hw (hp0 _)).trans_eq ?_
    rw [hpw]
    norm_num
  have h2 : 2 * ℓin ^ (-9800 : ℝ) ≤ ℓin ^ (-8987 : ℝ) := mul_rpow_le hL1 (by linarith) (by norm_num)
  rw [two_mul (ℓin ^ (-8987 : ℝ))]
  exact add_le_add h2 h1

/-- One application of the Neumann series at order zero: the change of `G` at a site. -/
lemma Facts.step {d : Data Λ M} (f : Facts d) {W : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hWH : W.IsHermitian) {w : Λ → ℂ}
    (hw : ‖w‖ ≤ d.L ^ (-9000 : ℝ)) {e : ℝ} (he : e ≤ 2 * d.L ^ (-8987 : ℝ))
    (hPe : ‖d.P * orbDisplaceNorm d.γ 0 (pert (walkMatrix d.cf Λ) d.t W w) * d.P‖ ≤ e) (x : Λ) :
    ‖siteProj M x * (shiftedResolvent (d.H + W) (walkMatrix d.cf Λ) d.t d.z (d.g + w) - d.G)‖ ≤
        d.C ^ 2 * (d.L ^ (9 : ℝ) * e * (2 * d.h)) ∧
      ‖(shiftedResolvent (d.H + W) (walkMatrix d.cf Λ) d.t d.z (d.g + w) - d.G) * siteProj M x‖ ≤
        d.C ^ 2 * (d.h * e * (2 * d.L ^ (9 : ℝ))) ∧
      ‖siteProj M x * (shiftedResolvent (d.H + W) (walkMatrix d.cf Λ) d.t d.z (d.g + w) - d.G) * siteProj M x‖ ≤
        d.C ^ 2 * (d.L ^ (9 : ℝ) * e * (2 * d.L ^ (9 : ℝ))) := by
  have hres := (f.resolvent_eq hWH hw).1
  obtain ⟨cf, t, ℓin, R, C, z, H, g, G, γ, 𝒦, P, Q, Pj, Qj, h⟩ := d
  obtain ⟨split, hM0, hcf0, hdeg, h1000, h16C,
    hR1, hR7, ht00, ht11, hh0, hτh, hγ, hH, hup, hGj, hIm, hKu, hρ,
    hQP, hPQ, hPn, hQPj, hPQj, hPjn, hQjG, h0mem, hdown, hsplit, hends, hσ⟩ := f
  dsimp only at *
  have hp0 : ∀ a : ℝ, 0 ≤ ℓin ^ a := fun a => Real.rpow_nonneg (by linarith) a
  have hC2 : 0 ≤ C ^ 2 := sq_nonneg C
  obtain ⟨Gw, hGw⟩ : ∃ Gw, Gw = shiftedResolvent (H + W) (walkMatrix cf Λ) t z (g + w) := ⟨_, rfl⟩
  rw [← hGw] at hres ⊢
  have hsm : C ^ 2 * ℓin ^ (2 : ℝ) * e ≤ 1 / 2 :=
    le_trans (mul_le_mul_of_nonneg_left he (mul_nonneg hC2 (hp0 _))) (small_neumann h1000 h16C)
  have hPx : ‖siteProj M x * orbDisplaceNorm γ 0 G * Q‖ ≤ ℓin ^ (9 : ℝ) := ((hends 0 h0mem).2.2.2 x).1
  have hQx : ‖Q * orbDisplaceNorm γ 0 G * siteProj M x‖ ≤ ℓin ^ (9 : ℝ) := ((hends 0 h0mem).2.2.2 x).2
  have hQ1 : ‖Q * orbDisplaceNorm γ 0 G * 1‖ ≤ h := by
    rw [Matrix.mul_one]
    exact (hends 0 h0mem).2.1
  have h1Q : ‖1 * orbDisplaceNorm γ 0 G * Q‖ ≤ h := by
    rw [Matrix.one_mul]
    exact (hends 0 h0mem).1
  have hz0 : ∀ {α : Matrix (Λ × Fin M) (Λ × Fin M) ℂ → ℝ} {Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {c : ℝ},
      α (orbDisplaceNorm γ 0 Z) ≤ c → ∀ a ≤ (0 : Fin 3 → ℕ), α (orbDisplaceNorm γ a Z) ≤ c := by
    intro α Z c hc a ha
    rw [nonpos_iff_eq_zero.1 ha]
    exact hc
  have hchg : ∀ (A' B' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (α β : ℝ),
      ‖A' * orbDisplaceNorm γ 0 G * Q‖ ≤ α → ‖Q * orbDisplaceNorm γ 0 G * B'‖ ≤ β →
      ‖A' * (Gw - G) * B'‖ ≤ C ^ 2 * (α * e * (2 * β)) := by
    intro A' B' α β hα hβ
    have h1 := norm_change_le split hγ (hsplit 0 h0mem) hQP hPQ hres
      (hz0 (α := fun Z => ‖Q * Z * Q‖) (hends 0 h0mem).2.2.1) (hz0 (α := fun Z => ‖P * Z * P‖) hPe) hsm
      (hz0 (α := fun Z => ‖A' * Z * Q‖) hα) (hz0 (α := fun Z => ‖Q * Z * B'‖) hβ)
    rwa [orbDisplaceNorm_zero hγ.2] at h1
  refine ⟨?_, ?_, hchg _ _ _ _ hPx hQx⟩
  · have h1 := hchg (siteProj M x) 1 _ _ hPx hQ1
    rwa [Matrix.mul_one] at h1
  · have h1 := hchg 1 (siteProj M x) _ _ h1Q hQx
    rwa [Matrix.one_mul] at h1

/-- The contraction constant: row sums of `𝓘` times `τ` times the change of `𝒳⁺⁺` is at most `1/2`. -/
lemma Facts.contraction_small {d : Data Λ M} (f : Facts d) {δ σ : ℝ}
    (hδ : δ = d.C ^ 2 * (d.L ^ (9 : ℝ) * (2 * d.L ^ (-8987 : ℝ)) * (2 * d.h))) (hσ' : σ = 5 * d.R ^ 2 * d.h) :
    5 * d.R ^ 5 * ((1 - d.t) * (δ * (σ + δ) + σ * δ)) ≤ 1 / 2 := by
  obtain ⟨cf, t, ℓin, R, C, z, H, g, G, γ, 𝒦, P, Q, Pj, Qj, h⟩ := d
  obtain ⟨split, hM0, hcf0, hdeg, h1000, h16C,
    hR1, hR7, ht00, ht11, hh0, hτh, hγ, hH, hup, hGj, hIm, hKu, hρ,
    hQP, hPQ, hPn, hQPj, hPQj, hPjn, hQjG, h0mem, hdown, hsplit, hends, hσ⟩ := f
  dsimp only at *
  have hL0 : 0 < ℓin := by linarith
  have hL1 : 1 ≤ ℓin := by linarith
  have hR0 : 0 < R := by linarith
  have hτ0 : 0 ≤ 1 - t := by linarith
  have hpw : ∀ a b : ℝ, ℓin ^ a * ℓin ^ b = ℓin ^ (a + b) := fun a b => (Real.rpow_add hL0 a b).symm
  have hmono : ∀ a b : ℝ, a ≤ b → ℓin ^ a ≤ ℓin ^ b := fun a b => Real.rpow_le_rpow_of_exponent_le hL1
  have hp0 : ∀ a : ℝ, 0 ≤ ℓin ^ a := fun a => Real.rpow_nonneg hL0.le a
  have h2L : (ℓin : ℝ) ^ (2 : ℕ) = ℓin ^ (2 : ℝ) := (Real.rpow_natCast ℓin 2).symm
  have h4C : 4 * C ^ 2 ≤ ℓin := by
    have := sq_nonneg C
    linarith
  have hC2 : 0 ≤ C ^ 2 := sq_nonneg C
  have hσ0 : 0 ≤ σ := hσ' ▸ mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hh0.le
  have hδ0 : 0 ≤ δ := hδ ▸
    mul_nonneg hC2 (mul_nonneg (mul_nonneg (hp0 _) (mul_nonneg zero_le_two (hp0 _))) (mul_nonneg zero_le_two hh0.le))
  have hδh : δ ≤ h := by
    have e : δ = (4 * C ^ 2) * ℓin ^ (-8978 : ℝ) * h := by
      rw [hδ, show (-8978 : ℝ) = 9 + -8987 by norm_num, ← hpw]
      ring
    rw [e]
    refine mul_le_of_le_one_left hh0.le ((mul_rpow_le (b := 0) hL1 h4C (by norm_num)).trans_eq (Real.rpow_zero _))
  have hδσ : δ ≤ σ := by
    rw [hσ']
    refine hδh.trans (le_mul_of_one_le_left hh0.le ?_)
    have := one_le_pow₀ (M₀ := ℝ) (n := 2) hR1
    linarith
  have h1 : δ * (σ + δ) + σ * δ ≤ 3 * σ * δ := by
    have h2 := mul_le_mul_of_nonneg_left hδσ hδ0
    linear_combination h2
  have e : 5 * R ^ 5 * ((1 - t) * (3 * σ * δ)) =
      ((4 * C ^ 2) * ℓin ^ (-8978 : ℝ) * (75 * R ^ 7)) * ((1 - t) * h ^ 2) := by
    rw [hσ', hδ, show (-8978 : ℝ) = 9 + -8987 by norm_num, ← hpw]
    ring
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hτ0)
    (mul_nonneg (by norm_num) (pow_nonneg hR0.le 5))).trans ?_
  rw [e]
  have h75 : 75 * R ^ 7 ≤ ℓin ^ (2 : ℝ) := by
    rw [← h2L, sq]
    exact mul_le_mul (by linarith) hR7 (pow_nonneg hR0.le 7) hL0.le
  have h2 : (4 * C ^ 2) * ℓin ^ (-8978 : ℝ) * (75 * R ^ 7) ≤ 1 / 2 := by
    have h3 : (4 * C ^ 2) * ℓin ^ (-8978 : ℝ) ≤ ℓin ^ (-8977 : ℝ) := mul_rpow_le hL1 h4C (by norm_num)
    refine (mul_le_mul h3 h75 (mul_nonneg (by norm_num) (pow_nonneg hR0.le 7)) (hp0 _)).trans ?_
    rw [hpw]
    refine (hmono _ (-1) (by norm_num)).trans ?_
    rw [Real.rpow_neg_one, one_div]
    exact inv_anti₀ two_pos (by linarith)
  exact (mul_le_mul h2 hτh (mul_nonneg hτ0 (sq_nonneg _)) (by norm_num)).trans_eq (mul_one _)

/-- **Step 2, the change** (proof of Lemma 13.7). The upper solution of the input `H + W` lies within `ℓ_in^{-9000}` of `g`.
-/
lemma Facts.exists_eq_add {d : Data Λ M} (f : Facts d) {W : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hWH : W.IsHermitian)
    (hPW : ‖d.P * orbDisplaceNorm d.γ 0 W * d.P‖ ≤ 2 * d.L ^ (-9800 : ℝ)) {g' : Λ → ℂ}
    (hg' : IsUpperSolution (d.H + W) (walkMatrix d.cf Λ) d.t d.z g') :
    ∃ w : Λ → ℂ, ‖w‖ ≤ d.L ^ (-9000 : ℝ) ∧ g' = d.g + w := by
  have hsmρ : ∀ δ σ : ℝ, δ = d.C ^ 2 * (d.L ^ (9 : ℝ) * (2 * d.L ^ (-8987 : ℝ)) * (2 * d.h)) → σ = 5 * d.R ^ 2 * d.h →
      5 * d.R ^ 5 * ((1 - d.t) * (δ * (σ + δ) + σ * δ)) ≤ 1 / 2 := fun _ _ => f.contraction_small
  have hunit := fun w (hw : ‖w‖ ≤ d.L ^ (-9000 : ℝ)) => f.isUnit_pert hWH hw
  have hstep := fun w (hw : ‖w‖ ≤ d.L ^ (-9000 : ℝ)) e (he : e ≤ 2 * d.L ^ (-8987 : ℝ)) hPe x =>
    f.step (W := W) hWH hw (e := e) he hPe x
  have hYw : ∀ w : Λ → ℂ, ‖w‖ ≤ d.L ^ (-9000 : ℝ) →
      ‖d.P * orbDisplaceNorm d.γ 0 (pert (walkMatrix d.cf Λ) d.t W w) * d.P‖ ≤ 2 * d.L ^ (-8987 : ℝ) := fun w hw =>
    f.pert_le (W := W) (k := 0) (fun a ha => by rwa [nonpos_iff_eq_zero.1 ha]) hw 0 le_rfl
  obtain ⟨cf, t, ℓin, R, C, z, H, g, G, γ, 𝒦, P, Q, Pj, Qj, h⟩ := d
  obtain ⟨split, hM0, hcf0, hdeg, h1000, h16C,
    hR1, hR7, ht00, ht11, hh0, hτh, hγ, hH, hup, hGj, hIm, hKu, hρ,
    hQP, hPQ, hPn, hQPj, hPQj, hPjn, hQjG, h0mem, hdown, hsplit, hends, hσ⟩ := f
  dsimp only at *
  have hL0 : 0 < ℓin := by linarith
  have hL1 : 1 ≤ ℓin := by linarith
  have hR0 : 0 < R := by linarith
  have hτ0 : 0 ≤ 1 - t := by linarith
  have hpw : ∀ a b : ℝ, ℓin ^ a * ℓin ^ b = ℓin ^ (a + b) := fun a b => (Real.rpow_add hL0 a b).symm
  have hmono : ∀ a b : ℝ, a ≤ b → ℓin ^ a ≤ ℓin ^ b := fun a b => Real.rpow_le_rpow_of_exponent_le hL1
  have hp0 : ∀ a : ℝ, 0 ≤ ℓin ^ a := fun a => Real.rpow_nonneg hL0.le a
  have h2L : (ℓin : ℝ) ^ (2 : ℕ) = ℓin ^ (2 : ℝ) := (Real.rpow_natCast ℓin 2).symm
  have hzpos : 0 < z.im := hup.1
  have hC2 : 0 ≤ C ^ 2 := sq_nonneg C
  have h4C : 4 * C ^ 2 ≤ ℓin := by linarith
  have he00 : 0 ≤ 2 * ℓin ^ (-9800 : ℝ) := mul_nonneg zero_le_two (hp0 _)
  have he01 : 2 * ℓin ^ (-9800 : ℝ) ≤ 2 * ℓin ^ (-8987 : ℝ) :=
    mul_le_mul_of_nonneg_left (hmono _ _ (by norm_num)) zero_le_two
  have hR5 : R ^ 5 ≤ ℓin := (pow_le_pow_right₀ hR1 (by norm_num)).trans hR7
  have hr0 : 0 ≤ ℓin ^ (-9000 : ℝ) := hp0 _
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ, σ = 5 * R ^ 2 * h := ⟨_, rfl⟩
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = C ^ 2 * (ℓin ^ (9 : ℝ) * (2 * ℓin ^ (-8987 : ℝ)) * (2 * h)) := ⟨_, rfl⟩
  have hσ0 : 0 ≤ σ := hσdef ▸ mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hh0.le
  have hδ0 : 0 ≤ δ := hδdef ▸
    mul_nonneg hC2 (mul_nonneg (mul_nonneg (hp0 _) (mul_nonneg zero_le_two (hp0 _))) (mul_nonneg zero_le_two hh0.le))
  have hδsym : C ^ 2 * (h * (2 * ℓin ^ (-8987 : ℝ)) * (2 * ℓin ^ (9 : ℝ))) = δ := by
    rw [hδdef]
    ring
  obtain ⟨δ₀, hδ₀def⟩ : ∃ δ₀ : ℝ, δ₀ = C ^ 2 * (ℓin ^ (9 : ℝ) * (2 * ℓin ^ (-9800 : ℝ)) * (2 * ℓin ^ (9 : ℝ))) := ⟨_, rfl⟩
  have hδ₀0 : 0 ≤ δ₀ := hδ₀def ▸
    mul_nonneg hC2 (mul_nonneg (mul_nonneg (hp0 _) he00) (mul_nonneg zero_le_two (hp0 _)))
  have hρ₀ : 5 * R ^ 5 * δ₀ ≤ (ℓin ^ (-9000 : ℝ)) / 2 := by
    have e : 5 * R ^ 5 * δ₀ = ((4 * C ^ 2) * ℓin ^ (-9782 : ℝ) * (10 * R ^ 5)) / 2 := by
      rw [hδ₀def, show (-9782 : ℝ) = 9 + 9 + -9800 by norm_num, ← hpw, ← hpw]
      ring
    rw [e]
    refine div_le_div_of_nonneg_right ?_ zero_le_two
    have h75 : 10 * R ^ 5 ≤ ℓin ^ (2 : ℝ) := by
      rw [← h2L, sq]
      exact mul_le_mul (by linarith) hR5 (pow_nonneg hR0.le 5) hL0.le
    have h3 : (4 * C ^ 2) * ℓin ^ (-9782 : ℝ) ≤ ℓin ^ (-9781 : ℝ) := mul_rpow_le hL1 h4C (by norm_num)
    refine (mul_le_mul h3 h75 (mul_nonneg (by norm_num) (pow_nonneg hR0.le 5)) (hp0 _)).trans ?_
    rw [hpw]
    exact hmono _ _ (by norm_num)
  have h0w : ‖(0 : Λ → ℂ)‖ ≤ (ℓin ^ (-9000 : ℝ)) := by rwa [norm_zero]
  have hP0 : ‖P * orbDisplaceNorm γ 0 (pert (walkMatrix cf Λ) t W 0) * P‖ ≤ (2 * ℓin ^ (-9800 : ℝ)) := by
    have h1 := norm_weighted_pert_le hγ hcf0 hdeg ht11 hPn 0 hPW 0
    rwa [norm_zero, mul_zero, add_zero] at h1
  obtain ⟨w, hw, hw'⟩ := exists_near_solution (H := H) (W := W) (z := z) (g := g) (G := G)
    (K := 1 - ((1 - t : ℝ) : ℂ) • (twoRes G G * cplx (walkMatrix cf Λ))) (δ := δ)
    (σ := σ) (ρ := 5 * R ^ 5) (cf := cf) (t := t) hM0 hcf0 hdeg ht11 hr0 hδ₀0 (mul_nonneg (by norm_num)
    (pow_nonneg hR0.le 5)) hσ0 hδ0 (fun x => by rw [hGj]; exact hup.2.1.2 x) rfl hKu hρ (hσdef ▸ hσ) (hsmρ δ σ hδdef hσdef)
    (fun w hw => (hunit w hw).1)
    (fun w hw x => ⟨(hstep w hw _ le_rfl (hYw w hw) x).1.trans_eq hδdef.symm,
      (hstep w hw _ le_rfl (hYw w hw) x).2.1.trans_eq hδsym⟩)
    (fun x => (hstep 0 h0w _ he01 hP0 x).2.2.trans_eq hδ₀def.symm) hρ₀
  refine ⟨w, hw, ?_⟩
  have hsol : IsUpperSolution (H + W) (walkMatrix cf Λ) t z (g + w) := by
    refine ⟨hzpos, ⟨(hunit w hw).1, hw'⟩, fun x => ?_⟩
    have h2 : |(w x).im| ≤ (ℓin ^ (-9000 : ℝ)) := (Complex.abs_im_le_norm _).trans ((norm_le_pi_norm w x).trans hw)
    have h3 := ball_le h1000 hR1 hR7
    rw [Pi.add_apply, Complex.add_im]
    have := (abs_le.1 h2).1
    have := hIm x
    linarith
  exact QD.Lib.UpperUniqueHermitian.upperSolution_unique hM0 (hH.add hWH) hcf0 hdeg ht00 ht11 hg' hsol

/-- The four bounds of the lemma follow from the sandwiched bounds on the change. -/
lemma Facts.small {d : Data Λ M} (f : Facts d) {D : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hD : ∀ k ∈ d.𝒦, ∀ (A' B' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (α β : ℝ),
      (∀ a ≤ k, ‖A' * orbDisplaceNorm d.γ a d.G * d.Q‖ ≤ α) → (∀ a ≤ k, ‖d.Q * orbDisplaceNorm d.γ a d.G * B'‖ ≤ β) →
      ‖A' * orbDisplaceNorm d.γ k D * B'‖ ≤ d.C ^ 2 * (4 * (α * (2 * d.L ^ (-8987 : ℝ)) * β)))
    (hDj : ‖d.Qj * D * d.Qj‖ ≤ d.C ^ 2 * (4 * (d.L ^ (2 : ℝ) * (2 * d.L ^ (-8987 : ℝ)) * d.L ^ (2 : ℝ)))) :
    Small d.γ d.𝒦 d.L d.h d.Qj D := by
  obtain ⟨cf, t, ℓin, R, C, z, H, g, G, γ, 𝒦, P, Q, Pj, Qj, h⟩ := d
  obtain ⟨split, hM0, hcf0, hdeg, h1000, h16C,
    hR1, hR7, ht00, ht11, hh0, hτh, hγ, hH, hup, hGj, hIm, hKu, hρ,
    hQP, hPQ, hPn, hQPj, hPQj, hPjn, hQjG, h0mem, hdown, hsplit, hends, hσ⟩ := f
  dsimp only at *
  have hL0 : 0 < ℓin := by linarith
  have hL1 : 1 ≤ ℓin := by linarith
  have hpw : ∀ a b : ℝ, ℓin ^ a * ℓin ^ b = ℓin ^ (a + b) := fun a b => (Real.rpow_add hL0 a b).symm
  suffices hgoal : (∀ k ∈ 𝒦,
      matOpNorm (orbDisplaceNorm γ k D) ≤ ℓin ^ (-1000 : ℝ) * h ^ 2 ∧
      (∀ x y : Λ, matOpNorm (siteProj M x * orbDisplaceNorm γ k D * siteProj M y) ≤ ℓin ^ (-1000 : ℝ)) ∧
      ∀ x : Λ, matOpNorm (siteProj M x * orbDisplaceNorm γ k D) + matOpNorm (orbDisplaceNorm γ k D * siteProj M x) ≤
        ℓin ^ (-1000 : ℝ) * h) ∧
    matOpNorm (Qj * D * Qj) ≤ ℓin ^ (-1000 : ℝ) from ⟨hgoal.1, hgoal.2⟩
  have hfin : ∀ c a : ℝ, c ≤ 16 * C ^ 2 → a ≤ -8900 → c * ℓin ^ a ≤ ℓin ^ (-1000 : ℝ) := fun c a hc ha =>
    mul_rpow_le hL1 (hc.trans h16C) (by linarith)
  have h32 : ∀ c a : ℝ, c ≤ 8 * C ^ 2 → a ≤ -8900 → c * ℓin ^ a ≤ ℓin ^ (-1000 : ℝ) := fun c a hc ha =>
    hfin c a (by linarith [sq_nonneg C]) ha
  refine ⟨fun k hk => ⟨?_, fun x y => ?_, fun x => ?_⟩, ?_⟩
  · have h1 := hD k hk 1 1 h h (fun a ha => by rw [Matrix.one_mul]; exact (hends a (hdown k hk a ha)).1)
      (fun a ha => by rw [Matrix.mul_one]; exact (hends a (hdown k hk a ha)).2.1)
    rw [Matrix.one_mul, Matrix.mul_one] at h1
    refine h1.trans ?_
    have e : C ^ 2 * (4 * (h * (2 * ℓin ^ (-8987 : ℝ)) * h)) = (8 * C ^ 2) * ℓin ^ (-8987 : ℝ) * h ^ 2 := by
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (h32 _ _ le_rfl (by norm_num)) (sq_nonneg _)
  · refine (hD k hk (siteProj M x) (siteProj M y) _ _ (fun a ha => ((hends a (hdown k hk a ha)).2.2.2 x).1)
      (fun a ha => ((hends a (hdown k hk a ha)).2.2.2 y).2)).trans ?_
    have e : C ^ 2 * (4 * (ℓin ^ (9 : ℝ) * (2 * ℓin ^ (-8987 : ℝ)) * ℓin ^ (9 : ℝ))) = (8 * C ^ 2) * ℓin ^ (-8969 : ℝ) := by
      rw [show (-8969 : ℝ) = 9 + -8987 + 9 by norm_num, ← hpw, ← hpw]
      ring
    rw [e]
    exact h32 _ _ le_rfl (by norm_num)
  · have h1 := hD k hk (siteProj M x) 1 _ h (fun a ha => ((hends a (hdown k hk a ha)).2.2.2 x).1)
      (fun a ha => by rw [Matrix.mul_one]; exact (hends a (hdown k hk a ha)).2.1)
    have h2 := hD k hk 1 (siteProj M x) h _ (fun a ha => by rw [Matrix.one_mul]; exact (hends a (hdown k hk a ha)).1)
      (fun a ha => ((hends a (hdown k hk a ha)).2.2.2 x).2)
    rw [Matrix.mul_one] at h1
    rw [Matrix.one_mul] at h2
    refine (add_le_add h1 h2).trans ?_
    have e : C ^ 2 * (4 * (ℓin ^ (9 : ℝ) * (2 * ℓin ^ (-8987 : ℝ)) * h)) +
        C ^ 2 * (4 * (h * (2 * ℓin ^ (-8987 : ℝ)) * ℓin ^ (9 : ℝ))) =
        (16 * C ^ 2) * ℓin ^ (-8978 : ℝ) * h := by
      rw [show (-8978 : ℝ) = 9 + -8987 by norm_num, ← hpw]
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (hfin _ _ le_rfl (by norm_num)) hh0.le
  · refine hDj.trans ?_
    have e : C ^ 2 * (4 * (ℓin ^ (2 : ℝ) * (2 * ℓin ^ (-8987 : ℝ)) * ℓin ^ (2 : ℝ))) = (8 * C ^ 2) * ℓin ^ (-8983 : ℝ) := by
      rw [show (-8983 : ℝ) = 2 + -8987 + 2 by norm_num, ← hpw, ← hpw]
      ring
    rw [e]
    exact h32 _ _ le_rfl (by norm_num)

/-- **The change from `u = 0`** (proof of Lemma 13.7). -/
theorem Facts.change_small {d : Data Λ M} (f : Facts d) {W : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hWH : W.IsHermitian)
    (hWP : ∀ a ∈ d.𝒦, ‖d.P * orbDisplaceNorm d.γ a W * d.P‖ ≤ d.L ^ (-9800 : ℝ)) (gu : Λ → ℂ)
    (hgu : IsUpperSolution (d.H + W) (walkMatrix d.cf Λ) d.t d.z gu) :
    Small d.γ d.𝒦 d.L d.h d.Qj (shiftedResolvent (d.H + W) (walkMatrix d.cf Λ) d.t d.z gu - d.G) := by
  have h9800 : d.L ^ (-9800 : ℝ) ≤ 2 * d.L ^ (-9800 : ℝ) := by
    have := Real.rpow_nonneg (show 0 ≤ d.L by linarith [f.h1000]) (-9800)
    linarith
  obtain ⟨w, hw, rfl⟩ := f.exists_eq_add hWH ((hWP 0 f.h0mem).trans h9800) hgu
  have hres := (f.resolvent_eq hWH hw).1
  have hYk : ∀ k ∈ d.𝒦, ∀ a ≤ k, ‖d.P * orbDisplaceNorm d.γ a (pert (walkMatrix d.cf Λ) d.t W w) * d.P‖ ≤
      2 * d.L ^ (-8987 : ℝ) := fun k hk => f.pert_le (fun a ha => (hWP a (f.hdown k hk a ha)).trans h9800) hw
  have hsmall := small_neumann f.h1000 f.h16C
  have he10 : 0 ≤ 2 * d.L ^ (-8987 : ℝ) :=
    mul_nonneg zero_le_two (Real.rpow_nonneg (show 0 ≤ d.L by linarith [f.h1000]) _)
  have hp2 : 0 ≤ d.L ^ (2 : ℝ) := Real.rpow_nonneg (show 0 ≤ d.L by linarith [f.h1000]) _
  have hC2 : 0 ≤ d.C ^ 2 := sq_nonneg _
  have hz0 : ∀ {α : Matrix (Λ × Fin M) (Λ × Fin M) ℂ → ℝ} {Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {c : ℝ},
      α (orbDisplaceNorm d.γ 0 Z) ≤ c → ∀ a ≤ (0 : Fin 3 → ℕ), α (orbDisplaceNorm d.γ a Z) ≤ c := by
    intro α Z c hc a ha
    rw [nonpos_iff_eq_zero.1 ha]
    exact hc
  have hendsR : ∀ k ∈ d.𝒦, ∀ a ≤ k, ‖d.Q * orbDisplaceNorm d.γ a d.G * d.Q‖ ≤ d.L ^ (2 : ℝ) :=
    fun k hk a ha => (f.hends a (f.hdown k hk a ha)).2.2.1
  obtain ⟨Gw, hGw⟩ : ∃ Gw, Gw = shiftedResolvent (d.H + W) (walkMatrix d.cf Λ) d.t d.z (d.g + w) := ⟨_, rfl⟩
  rw [← hGw] at hres ⊢
  refine f.small (fun k hk A' B' α β hα hβ => ?_) ?_
  · have h1 := norm_change_le f.split f.hγ (f.hsplit k hk) f.hQP f.hPQ hres (hendsR k hk) (hYk k hk) hsmall hα hβ
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hC2)
    have hα0 : 0 ≤ α := (norm_nonneg _).trans (hα k le_rfl)
    have hβ0 : 0 ≤ β := (norm_nonneg _).trans (hβ k le_rfl)
    have h2 := mul_nonneg (mul_nonneg hα0 he10) hβ0
    linear_combination 2 * h2
  · have hQjG := hz0 (α := fun Z => ‖d.Qj * Z * d.Qj‖) f.hQjG
    have h1 := norm_change_le f.split f.hγ (f.hsplit 0 f.h0mem) f.hQPj f.hPQj hres hQjG
      (hz0 (α := fun Z => ‖d.Pj * Z * d.Pj‖) ((f.hPjn _).trans (hYk 0 f.h0mem 0 le_rfl))) hsmall
      (A := d.Qj) (B := d.Qj) hQjG hQjG
    rw [orbDisplaceNorm_zero f.hγ.2] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hC2)
    have h2 := mul_nonneg (mul_nonneg hp2 he10) hp2
    linear_combination 2 * h2

end QD.M8Jump
