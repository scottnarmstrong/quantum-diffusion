module

public import QD.Proofs.PHomresp.Bridge
public import QD.Proofs.PHomresp.Sesq

/-!
# Proposition 16.3: the stationary form on complex fields

"Commuting `Ψ̃_{r,i}` past `B_J`": with a symmetric kernel of finite range (`QD.EllipticClaim.Stmt`), the sesquilinear extension of
`statFormB` is the pairing with the complex rows `capply` (`sesq_statFormB_eq`). The rows are linear in the field
(`statApplyLattice_add`, `_smul`, `_sum`); on a product `ψ · P` of a site function and a field they split into `ψ` times the
rows of `P` and the commutators of the real and imaginary parts (`capply_mul`).
-/

@[expose] public section

namespace QD.PHomresp

variable {M : ℕ} {sol : UpperSolMap M} {E J : ℝ} {ω : Input M}

open QD.Lib.StatLattice

/-- The rows of `B_J` on a complex field. -/
noncomputable def capply (sol : UpperSolMap M) (E J : ℝ) (ω : Input M) (q : CField) : CField := fun x c =>
  (statApplyLattice sol E J ω (reF q) x c : ℂ) + Complex.I * (statApplyLattice sol E J ω (imF q) x c : ℂ)

lemma supp_reF {S : Finset Site} {q : CField} (h : ∀ x ∉ S, ∀ c, q x c = 0) : Supp S (reF q) := fun x hx c => by
  simp [reF, h x hx c]

lemma supp_imF {S : Finset Site} {q : CField} (h : ∀ x ∉ S, ∀ c, q x c = 0) : Supp S (imF q) := fun x hx c => by
  simp [imF, h x hx c]

/-- **The sesquilinear stationary form is the pairing with the complex rows.** -/
theorem sesq_statFormB_eq (hs : ∀ x a y b, statKernel sol E J ω x a y b = statKernel sol E J ω y b x a) {S : Finset Site}
    {p' q : CField} (hp' : ∀ x ∉ S, ∀ c, p' x c = 0) (hq : ∀ x ∉ S, ∀ c, q x c = 0) :
    sesq (statFormB sol E J ω) p' q = ∑ x ∈ S, ∑ c, star (p' x c) * capply sol E J ω q x c := by
  unfold sesq
  rw [statFormB_eq_sum hs (supp_reF hp') (supp_reF hq), statFormB_eq_sum hs (supp_imF hp') (supp_imF hq),
    statFormB_eq_sum hs (supp_reF hp') (supp_imF hq), statFormB_eq_sum hs (supp_imF hp') (supp_reF hq)]
  push_cast
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun c _ => ?_
  have e : star (p' x c) = ((reF p' x c : ℝ) : ℂ) - Complex.I * ((imF p' x c : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [reF, imF]
  rw [e, capply]
  linear_combination (((imF p' x c : ℝ) : ℂ) * ((statApplyLattice sol E J ω (imF q) x c : ℝ) : ℂ)) * Complex.I_sq

/-- The sites within sup distance `R` of `x`. -/
def nbhd (x : Site) (R : ℕ) : Finset Site := Fintype.piFinset fun i => Finset.Icc (x i - R) (x i + R)

lemma mem_nbhd_of {x y : Site} {R : ℕ} (h : supDist x y ≤ R) : y ∈ nbhd x R := by
  rw [nbhd, Fintype.mem_piFinset]
  intro i
  have hi : (x i - y i).natAbs ≤ supDist x y := Finset.le_sup (f := fun i => (x i - y i).natAbs) (Finset.mem_univ i)
  rw [Finset.mem_Icc]
  omega

variable {R : ℕ}

lemma row_supp (hrange : ∀ x a y b, (R : ℝ) < (supDist x y : ℝ) → statKernel sol E J ω x a y b = 0) (P : EdgeScalarField Site)
    (x : Site) (a : Option (Fin 3)) :
    ∀ y ∉ nbhd x R, ∑ b, statKernel sol E J ω x a y b * P y b = 0 := fun y hy => Finset.sum_eq_zero fun b _ => by
  rw [hrange x a y b, zero_mul]
  by_contra h
  exact hy (mem_nbhd_of (by exact_mod_cast not_lt.1 h))

lemma statApplyLattice_eq_sum (hrange : ∀ x a y b, (R : ℝ) < (supDist x y : ℝ) → statKernel sol E J ω x a y b = 0)
    (P : EdgeScalarField Site) (x : Site) (a : Option (Fin 3)) :
    statApplyLattice sol E J ω P x a = ∑ y ∈ nbhd x R, ∑ b, statKernel sol E J ω x a y b * P y b :=
  finsum_eq_sum_of_support_subset _ fun y hy => by
    by_contra h
    exact hy (row_supp hrange P x a y h)

lemma statApplyLattice_add (hrange : ∀ x a y b, (R : ℝ) < (supDist x y : ℝ) → statKernel sol E J ω x a y b = 0)
    (P P' : EdgeScalarField Site) :
    statApplyLattice sol E J ω (P + P') = statApplyLattice sol E J ω P + statApplyLattice sol E J ω P' := by
  funext x a
  simp only [Pi.add_apply, statApplyLattice_eq_sum hrange, ← Finset.sum_add_distrib, mul_add]

lemma statApplyLattice_sum (hrange : ∀ x a y b, (R : ℝ) < (supDist x y : ℝ) → statKernel sol E J ω x a y b = 0)
    {ι : Type*} (T : Finset ι) (P : ι → EdgeScalarField Site) :
    statApplyLattice sol E J ω (∑ k ∈ T, P k) = ∑ k ∈ T, statApplyLattice sol E J ω (P k) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    funext x a
    simp [statApplyLattice]
  | insert k T hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, statApplyLattice_add hrange, ih]

/-- The commutator of a real site function with the rows. -/
noncomputable def comm (sol : UpperSolMap M) (E J : ℝ) (ω : Input M) (Y : Site → ℝ) (P : EdgeScalarField Site) :
    EdgeScalarField Site := fun x c =>
  statApplyLattice sol E J ω (fun y c' => Y y * P y c') x c - Y x * statApplyLattice sol E J ω P x c

/-- **The complex rows of a product.** -/
theorem capply_mul (ψ : Site → ℂ) (P : EdgeScalarField Site) (x : Site) (c : Option (Fin 3)) :
    capply sol E J ω (fun y c' => ψ y * (P y c' : ℂ)) x c =
      ψ x * statApplyLattice sol E J ω P x c +
        ((comm sol E J ω (fun y => (ψ y).re) P x c : ℝ) + Complex.I * (comm sol E J ω (fun y => (ψ y).im) P x c : ℝ)) := by
  have hre : reF (fun y c' => ψ y * (P y c' : ℂ)) = fun y c' => (ψ y).re * P y c' := by
    funext y c'
    simp [reF]
  have him : imF (fun y c' => ψ y * (P y c' : ℂ)) = fun y c' => (ψ y).im * P y c' := by
    funext y c'
    simp [imF]
  rw [capply, hre, him, comm, comm]
  apply Complex.ext <;> simp

end QD.PHomresp
