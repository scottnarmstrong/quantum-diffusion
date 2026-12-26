module

public import QD.Defs.M1.Matrices
public import QD.Defs.M1.Lattice
public import QD.Lib.Eigenbasis
public import QD.Lib.SpecGapConj

/-!
# Library: elementary facts on orbital diagonals, site traces, lattice distances and the spectral gap
-/

public section

open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate

namespace QD.Lib.OrbSiteFacts

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma norm_orbDiag_le {d : Λ → ℂ} {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, ‖d x‖ ≤ C) :
    ‖(orbDiag (M := M) d : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)‖ ≤ C :=
  norm_diagonal_le hC fun p => h p.1

lemma natAbs_le_supDist (x y : Fin 3 → ℤ) (i : Fin 3) : (|((x i - y i : ℤ) : ℝ)|) ≤ (supDist x y : ℝ) := by
  have h : (x i - y i).natAbs ≤ supDist x y := Finset.le_sup (f := fun i => (x i - y i).natAbs) (Finset.mem_univ i)
  rw [← Int.cast_abs, Int.abs_eq_natAbs]
  exact_mod_cast h

lemma specGap_conj_self (z : ℂ) : specGap z (conj z) = (z.im : ℂ) := by
  have h := QD.Lib.SpecGapConj.specGap_conj z.re z.im
  rwa [Complex.eta] at h

lemma siteTrace_sub (Y Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x : Λ) :
    siteTrace (Y - Z) x = siteTrace Y x - siteTrace Z x := by
  simp only [siteTrace, Matrix.sub_apply, Finset.sum_sub_distrib, mul_sub]

end QD.Lib.OrbSiteFacts
