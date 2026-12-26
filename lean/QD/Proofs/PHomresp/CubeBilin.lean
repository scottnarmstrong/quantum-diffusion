module

public import QD.Defs.M11.Forms

/-!
# Proposition 16.3: polarizations of quadratic forms which are bilinear at the diagonal (§16.3)

"To this operator add the polarization of `J^{-2}` times the right side of (16.13) … to define `B^Λ` on the cube"; the proof
of Proposition 16.3 applies `B^Λ` to fields which are not of the form `(∂v, w)` (the sampled correctors, proof of Proposition
16.3).

`B^Λ` is a bilinear form at the diagonal on every field (`QD.Lib.M11FailMeasurable.cube_exists_bilin`). For such a quadratic form
the polarization is symmetric and bilinear (`polarize_add_left`, …), equals the quadratic form on the diagonal, and satisfies the
Cauchy–Schwarz inequality `|B(p, q)|² ≤ B(p, p) B(q, q)` when it is nonnegative (`sq_polarize_le`).
-/

@[expose] public section

namespace QD.PHomresp

section Polarize

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {Q : V → ℝ} {B : LinearMap.BilinForm ℝ V}

lemma polarize_eq (hQ : ∀ p, Q p = B p p) (p q : V) : polarize Q p q = (B p q + B q p) / 2 := by
  unfold polarize
  rw [hQ, hQ]
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
  ring

lemma polarize_comm (hQ : ∀ p, Q p = B p p) (p q : V) : polarize Q p q = polarize Q q p := by
  rw [polarize_eq hQ, polarize_eq hQ, add_comm]

lemma polarize_self (hQ : ∀ p, Q p = B p p) (p : V) : polarize Q p p = Q p := by
  rw [polarize_eq hQ, hQ]
  ring

lemma polarize_add_left (hQ : ∀ p, Q p = B p p) (p p' q : V) :
    polarize Q (p + p') q = polarize Q p q + polarize Q p' q := by
  simp only [polarize_eq hQ, map_add, LinearMap.add_apply]
  ring

lemma polarize_smul_left (hQ : ∀ p, Q p = B p p) (t : ℝ) (p q : V) :
    polarize Q (t • p) q = t * polarize Q p q := by
  simp only [polarize_eq hQ, map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

lemma polarize_add_right (hQ : ∀ p, Q p = B p p) (p q q' : V) :
    polarize Q p (q + q') = polarize Q p q + polarize Q p q' := by
  rw [polarize_comm hQ, polarize_add_left hQ, polarize_comm hQ q, polarize_comm hQ q']

lemma polarize_smul_right (hQ : ∀ p, Q p = B p p) (t : ℝ) (p q : V) :
    polarize Q p (t • q) = t * polarize Q p q := by
  rw [polarize_comm hQ, polarize_smul_left hQ, polarize_comm hQ]

lemma polarize_neg_left (hQ : ∀ p, Q p = B p p) (p q : V) : polarize Q (-p) q = -polarize Q p q := by
  have h := polarize_smul_left hQ (-1) p q
  rw [neg_one_smul, neg_one_mul] at h
  exact h

lemma polarize_sub_left (hQ : ∀ p, Q p = B p p) (p p' q : V) :
    polarize Q (p - p') q = polarize Q p q - polarize Q p' q := by
  rw [sub_eq_add_neg, polarize_add_left hQ, polarize_neg_left hQ, ← sub_eq_add_neg]

lemma polarize_sub_right (hQ : ∀ p, Q p = B p p) (p q q' : V) :
    polarize Q p (q - q') = polarize Q p q - polarize Q p q' := by
  rw [polarize_comm hQ, polarize_sub_left hQ, polarize_comm hQ q, polarize_comm hQ q']

/-- The discriminant inequality. -/
lemma sq_le_of_quad_nonneg {a b c : ℝ} (hc : 0 ≤ c) (h : ∀ t : ℝ, 0 ≤ a - 2 * t * b + t ^ 2 * c) : b ^ 2 ≤ a * c := by
  rcases hc.lt_or_eq with hc | hc
  · have h1 := h (b / c)
    have e : a - 2 * (b / c) * b + (b / c) ^ 2 * c = a - b ^ 2 / c := by
      field_simp
      ring
    rw [e, sub_nonneg, div_le_iff₀ hc] at h1
    linarith
  · subst hc
    by_contra hb
    have hb0 : b ≠ 0 := by
      rintro rfl
      simp at hb
    have h1 := h ((a + 1) / (2 * b))
    have e : a - 2 * ((a + 1) / (2 * b)) * b + ((a + 1) / (2 * b)) ^ 2 * 0 = -1 := by
      field_simp
      ring
    rw [e] at h1
    linarith

/-- **Cauchy–Schwarz** for a nonnegative symmetric bilinear form given by polarization. -/
lemma sq_polarize_le (hQ : ∀ p, Q p = B p p) (hpos : ∀ p, 0 ≤ Q p) (p q : V) :
    polarize Q p q ^ 2 ≤ Q p * Q q := by
  refine sq_le_of_quad_nonneg (hpos q) fun t => ?_
  have h := hpos (p - t • q)
  rw [← polarize_self hQ, polarize_sub_left hQ, polarize_sub_right hQ, polarize_sub_right hQ, polarize_smul_left hQ,
    polarize_smul_right hQ, polarize_smul_left hQ, polarize_smul_right hQ, polarize_comm hQ q p, polarize_self hQ,
    polarize_self hQ] at h
  nlinarith [h]

/-- Cauchy–Schwarz with upper bounds of the diagonal. -/
lemma abs_polarize_le (hQ : ∀ p, Q p = B p p) (hpos : ∀ p, 0 ≤ Q p) {N : V → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hN : ∀ p, Q p ≤ K * N p ^ 2) (hN0 : ∀ p, 0 ≤ N p) (p q : V) : |polarize Q p q| ≤ K * N p * N q := by
  have h := sq_polarize_le hQ hpos p q
  have h2 : polarize Q p q ^ 2 ≤ (K * N p * N q) ^ 2 := by
    calc polarize Q p q ^ 2 ≤ Q p * Q q := h
      _ ≤ (K * N p ^ 2) * (K * N q ^ 2) := mul_le_mul (hN p) (hN q) (hpos q) (by have := hN0 p; positivity)
      _ = (K * N p * N q) ^ 2 := by ring
  have h3 : 0 ≤ K * N p * N q := by have := hN0 p; have := hN0 q; positivity
  exact abs_le_of_sq_le_sq' h2 h3 |> fun h => abs_le.2 h

end Polarize

end QD.PHomresp
