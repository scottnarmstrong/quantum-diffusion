module

public import QD.Proofs.M8Distances.RelDeriv
public import Mathlib.Analysis.Calculus.Deriv.Star
public import QD.Defs.M2.Ito

/-!
# Lemma 13.8: entrywise calculus for paths of matrices

The derivative of `C°` along the insertion segment is computed by the product rule. A path of matrices `A u` has the
derivative `A'` at `u` (`HasMDeriv A A' u`) when its entries do (read in the Pi type, the form of `RelDeriv.lean`). Rules:
constants, sums, differences, constant multiples, products, transposes, conjugate transposes, diagonals of vector paths,
`A ↦ A *ᵥ w`, the two-resolvent matrix `𝒳(Z, Z')` and the site traces.
-/

@[expose] public section

open scoped Matrix

namespace QD.M8Distances

variable {ι : Type*} [Fintype ι] {u : ℝ}

/-- A path of matrices has the derivative `A'` at `u`, entrywise. -/
def HasMDeriv (A : ℝ → Matrix ι ι ℂ) (A' : Matrix ι ι ℂ) (u : ℝ) : Prop :=
  HasDerivAt (fun v => Matrix.of.symm (A v)) (Matrix.of.symm A') u

lemma HasMDeriv.entry {A : ℝ → Matrix ι ι ℂ} {A' : Matrix ι ι ℂ} (h : HasMDeriv A A' u) (x y : ι) :
    HasDerivAt (fun v => A v x y) (A' x y) u :=
  hasDerivAt_entry h x y

lemma hasMDeriv_of_entry {A : ℝ → Matrix ι ι ℂ} {A' : Matrix ι ι ℂ}
    (h : ∀ x y, HasDerivAt (fun v => A v x y) (A' x y) u) : HasMDeriv A A' u :=
  hasDerivAt_pi.2 fun x => hasDerivAt_pi.2 fun y => h x y

omit [Fintype ι] in
lemma HasMDeriv.congr {A : ℝ → Matrix ι ι ℂ} {A' A'' : Matrix ι ι ℂ} (h : HasMDeriv A A' u) (e : A' = A'') :
    HasMDeriv A A'' u :=
  e ▸ h

lemma hasMDeriv_const (A : Matrix ι ι ℂ) : HasMDeriv (fun _ => A) 0 u :=
  hasDerivAt_const u _

lemma HasMDeriv.add {A B : ℝ → Matrix ι ι ℂ} {A' B' : Matrix ι ι ℂ} (hA : HasMDeriv A A' u) (hB : HasMDeriv B B' u) :
    HasMDeriv (fun v => A v + B v) (A' + B') u :=
  hasMDeriv_of_entry fun x y => (hA.entry x y).add (hB.entry x y)

lemma HasMDeriv.sub {A B : ℝ → Matrix ι ι ℂ} {A' B' : Matrix ι ι ℂ} (hA : HasMDeriv A A' u) (hB : HasMDeriv B B' u) :
    HasMDeriv (fun v => A v - B v) (A' - B') u :=
  hasMDeriv_of_entry fun x y => (hA.entry x y).sub (hB.entry x y)

lemma HasMDeriv.const_smul {A : ℝ → Matrix ι ι ℂ} {A' : Matrix ι ι ℂ} (hA : HasMDeriv A A' u) (c : ℂ) :
    HasMDeriv (fun v => c • A v) (c • A') u :=
  hasMDeriv_of_entry fun x y => by
    simpa only [Matrix.smul_apply, smul_eq_mul] using (hA.entry x y).const_mul c

lemma HasMDeriv.mul {A B : ℝ → Matrix ι ι ℂ} {A' B' : Matrix ι ι ℂ} (hA : HasMDeriv A A' u) (hB : HasMDeriv B B' u) :
    HasMDeriv (fun v => A v * B v) (A' * B u + A u * B') u :=
  hasMDeriv_of_entry fun x y => by
    simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
    exact HasDerivAt.fun_sum fun k _ => (hA.entry x k).mul (hB.entry k y)

lemma HasMDeriv.transpose {A : ℝ → Matrix ι ι ℂ} {A' : Matrix ι ι ℂ} (hA : HasMDeriv A A' u) :
    HasMDeriv (fun v => (A v)ᵀ) A'ᵀ u :=
  hasMDeriv_of_entry fun x y => hA.entry y x

lemma HasMDeriv.conjTranspose {A : ℝ → Matrix ι ι ℂ} {A' : Matrix ι ι ℂ} (hA : HasMDeriv A A' u) :
    HasMDeriv (fun v => (A v)ᴴ) A'ᴴ u :=
  hasMDeriv_of_entry fun x y => by
    simpa only [Matrix.conjTranspose_apply] using (hA.entry y x).star

lemma hasMDeriv_diagonal [DecidableEq ι] {w : ℝ → ι → ℂ} {w' : ι → ℂ} (hw : HasDerivAt w w' u) :
    HasMDeriv (fun v => Matrix.diagonal (w v)) (Matrix.diagonal w') u :=
  hasMDeriv_of_entry fun x y => by
    by_cases hxy : x = y
    · subst hxy
      simpa only [Matrix.diagonal_apply_eq] using hasDerivAt_pi.1 hw x
    · simpa only [Matrix.diagonal_apply_ne _ hxy] using hasDerivAt_const u (0 : ℂ)

lemma HasMDeriv.mulVec {A : ℝ → Matrix ι ι ℂ} {A' : Matrix ι ι ℂ} (hA : HasMDeriv A A' u) (w : ι → ℂ) :
    HasDerivAt (fun v => A v *ᵥ w) (A' *ᵥ w) u :=
  hasDerivAt_pi.2 fun x => by
    simp only [Matrix.mulVec, dotProduct]
    exact HasDerivAt.fun_sum fun y _ => (hA.entry x y).mul_const (w y)

section Orbital

variable {σ : Type*} [Fintype σ] {M : ℕ}

lemma hasMDeriv_twoRes {Z Z' : ℝ → Matrix (σ × Fin M) (σ × Fin M) ℂ} {D D' : Matrix (σ × Fin M) (σ × Fin M) ℂ}
    (hZ : HasMDeriv Z D u) (hZ' : HasMDeriv Z' D' u) :
    HasMDeriv (fun v => twoRes (Z v) (Z' v)) (twoRes D (Z' u) + twoRes (Z u) D') u :=
  hasMDeriv_of_entry fun x y => by
    simp only [twoRes, Matrix.add_apply, ← mul_add, ← Finset.sum_add_distrib]
    exact (HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ =>
      (hZ.entry (x, a) (y, b)).mul (hZ'.entry (y, b) (x, a))).const_mul _

lemma hasDerivAt_siteTraces {Λ : Finset (Fin 3 → ℤ)} {Z : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {D : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hZ : HasMDeriv Z D u) : HasDerivAt (fun v => siteTraces (Z v)) (siteTraces D) u :=
  hasDerivAt_pi.2 fun x => by
    simp only [siteTraces, siteTrace]
    exact (HasDerivAt.fun_sum fun a _ => hZ.entry (x, a) (x, a)).const_mul _

end Orbital

end QD.M8Distances
