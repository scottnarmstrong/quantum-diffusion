module

public import QD.Defs.M1.Transforms
public import QD.Defs.M11.Cube
public import Mathlib.Algebra.BigOperators.Finprod

/-!
# Proposition 16.3: sums of finitely supported lattice fields

"Summing by parts gives …", "There is no boundary term because the support of `Ψ̃_{r,i}` is separated from the faces. The
differences commute and `Σ_i` is antisymmetric."

Sums over `ℤ³` are `finsum`s of finitely supported fields: translation invariance (`finsum_add_right`), summation by parts
(`finsum_sbp`), sums over a finite set containing the support (`sum_eq_finsum`), the sum over the sites of a cube of a site
function (`sum_subtype_eq_finsum`), and the vanishing of an antisymmetric array against a symmetric one (`sum_antisymm_symm`).
-/

@[expose] public section

open scoped ComplexConjugate

namespace QD.PHomresp

lemma finsum_add_right (F : Site → ℂ) (e : Site) : ∑ᶠ x, F (x + e) = ∑ᶠ x, F x :=
  finsum_comp_equiv (Equiv.addRight e)

lemma sum_eq_finsum (S : Finset Site) {F : Site → ℂ} (h : ∀ x ∉ S, F x = 0) : ∑ x ∈ S, F x = ∑ᶠ x, F x :=
  (finsum_eq_sum_of_support_subset F fun x hx => by
    by_contra hS
    exact hx (h x hS)).symm

lemma support_finite_of {S : Finset Site} {F : Site → ℂ} (h : ∀ x ∉ S, F x = 0) : (Function.support F).Finite :=
  S.finite_toSet.subset fun x hx => by
    by_contra hS
    exact hx (h x hS)

/-- **Summation by parts.** -/
lemma finsum_sbp {V G : Site → ℂ} (hV : (Function.support V).Finite) (hG : (Function.support G).Finite) (e : Site) :
    ∑ᶠ x, conj (V (x + e) - V x) * G x = ∑ᶠ x, conj (V x) * (G (x - e) - G x) := by
  have h1 : (Function.support fun x => conj (V (x + e)) * G x).Finite :=
    hG.subset fun x hx => by
      intro h0
      exact hx (by simp [h0])
  have h2 : (Function.support fun x => conj (V x) * G x).Finite :=
    hG.subset fun x hx => by
      intro h0
      exact hx (by simp [h0])
  have h3 : (Function.support fun x => conj (V x) * G (x - e)).Finite :=
    hV.subset fun x hx => by
      intro h0
      exact hx (by simp [h0])
  have e1 : ∑ᶠ x, conj (V (x + e) - V x) * G x = ∑ᶠ x, conj (V (x + e)) * G x - ∑ᶠ x, conj (V x) * G x := by
    rw [← finsum_sub_distrib h1 h2]
    congr 1
    funext x
    rw [map_sub]
    ring
  have e2 : ∑ᶠ x, conj (V x) * (G (x - e) - G x) = ∑ᶠ x, conj (V x) * G (x - e) - ∑ᶠ x, conj (V x) * G x := by
    rw [← finsum_sub_distrib h3 h2]
    congr 1
    funext x
    ring
  have e3 : ∑ᶠ x, conj (V (x + e)) * G x = ∑ᶠ x, conj (V x) * G (x - e) := by
    rw [← finsum_add_right (fun x => conj (V x) * G (x - e)) e]
    simp only [add_sub_cancel_right]
  rw [e1, e2, e3]

/-- The sum over the sites of `Λ` of a function of `Λ` is the `finsum` of its extension by zero. -/
lemma sum_subtype_eq_finsum (Λ : Finset Site) (f : Λ → ℂ) :
    ∑ x : Λ, f x = ∑ᶠ x : Site, siteValue f x := by
  rw [← sum_eq_finsum Λ fun x hx => by simp [siteValue, hx]]
  rw [← Finset.sum_attach Λ]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [siteValue, x.2]

/-- **An antisymmetric array against a symmetric one sums to zero.** -/
lemma sum_antisymm_symm (G H : Fin 3 → Fin 3 → ℂ) (hG : ∀ k l, G k l = -G l k) (hH : ∀ k l, H k l = H l k) :
    ∑ k, ∑ l, G k l * H k l = 0 := by
  have h : ∑ k, ∑ l, G k l * H k l = -∑ k, ∑ l, G k l * H k l := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hG l k, hH l k]
    ring
  have : (2 : ℂ) * ∑ k, ∑ l, G k l * H k l = 0 := by
    rw [two_mul]
    nth_rewrite 2 [h]
    ring
  simpa using this

end QD.PHomresp
