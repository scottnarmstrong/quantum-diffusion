module

public import QD.Lib.RandomTwo.QuadForm
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Step 1 of clause (ii): from matrix entries to quadratic forms

proof of Theorem 1: "We sum the estimate of Proposition 3.7 over the sites `x, y` in the
support of `u`. The factors `e^{iq·x/r}` tend to one on this finite set, uniformly for bounded `q`."

Uniformity in `|t| ≤ 1`, `‖q‖ ≤ Q` is encoded by the filter `scaleFilter Q = atTop ×ˢ 𝓟 {|t| ≤ 1, ‖q‖ ≤ Q}` on
`(r, (t, q))`.
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace QD.Lib.RandomTwo

variable {M : ℕ}

/-- Integer scales `r → ∞`, uniformly in `|t| ≤ 1` and `‖q‖ ≤ Q`. -/
def scaleFilter (Q : ℝ) : Filter (ℕ × (ℝ × R3)) :=
  atTop ×ˢ Filter.principal {p : ℝ × R3 | |p.1| ≤ 1 ∧ ‖p.2‖ ≤ Q}

theorem eventually_scaleFilter {Q : ℝ} {P : ℕ × (ℝ × R3) → Prop}
    (h : ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → ∀ t : ℝ, ∀ q : R3, |t| ≤ 1 → ‖q‖ ≤ Q → P (r, (t, q))) :
    ∀ᶠ k in scaleFilter Q, P k := by
  obtain ⟨r₀, h⟩ := h
  have : ∀ᶠ k in scaleFilter Q, r₀ ≤ k.1 ∧ |k.2.1| ≤ 1 ∧ ‖k.2.2‖ ≤ Q :=
    prod_mem_prod (eventually_ge_atTop r₀) (mem_principal_self _)
  filter_upwards [this] with k hk
  exact h k.1 hk.1 k.2.1 k.2.2 hk.2.1 hk.2.2

/-- A finitely supported vector vanishes off the finite set of its support. -/
theorem exists_finset_of_mem_finSupp {u : Hil M} (hu : u ∈ finSupp M) :
    ∃ S : Finset (Site × Fin M), ∀ a, a ∉ S → u a = 0 := by
  refine ⟨(Set.Finite.toFinset hu), fun a ha => ?_⟩
  by_contra h
  exact ha ((Set.Finite.mem_toFinset hu).2 h)

/-- Quadratic forms of a finitely supported vector converge when the matrix entries do. -/
theorem tendsto_inner_of_entries {ι : Type*} {l : Filter ι} {A W : ι → Hil M →L[ℂ] Hil M}
    (h : ∀ i j : Site × Fin M, Tendsto (fun k => ⟪siteBasis M i, A k (siteBasis M j)⟫_ℂ -
      ⟪siteBasis M i, W k (siteBasis M j)⟫_ℂ) l (𝓝 0))
    {u : Hil M} (hu : u ∈ finSupp M) :
    Tendsto (fun k => ⟪u, A k u⟫_ℂ - ⟪u, W k u⟫_ℂ) l (𝓝 0) := by
  obtain ⟨S, hS⟩ := exists_finset_of_mem_finSupp hu
  have e : ∀ k, ⟪u, A k u⟫_ℂ - ⟪u, W k u⟫_ℂ = ∑ i ∈ S, ∑ j ∈ S, conj (u i) * u j *
      (⟪siteBasis M i, A k (siteBasis M j)⟫_ℂ - ⟪siteBasis M i, W k (siteBasis M j)⟫_ℂ) := by
    intro k
    rw [inner_eq_sum_basis (A k) hS hS, inner_eq_sum_basis (W k) hS hS, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [e]
  have h0 : (0 : ℂ) = ∑ i ∈ S, ∑ j ∈ S, conj (u i) * u j * 0 := by simp
  rw [h0]
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (h i j).const_mul _

/-- `|⟨q, x/r⟩| ≤ Q |x| / r` for `‖q‖ ≤ Q`. -/
theorem abs_inner_le {q : R3} {Q : ℝ} (hq : ‖q‖ ≤ Q) (x : Site) {r : ℝ} (hr : 0 < r) :
    |inner ℝ q (r⁻¹ • Site.toE x)| ≤ Q * Site.norm x / r := by
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, Site.norm]
  rw [mul_div_assoc, ← inv_mul_eq_div]
  exact mul_le_mul hq le_rfl (by positivity) ((norm_nonneg _).trans hq)

/-- **The entries converge** (proof of Theorem 1): from the estimate of Proposition 3.7 on the entries, with the phase
`e^{iq·x/r}`
and a limit operator of norm at most one, the entries of `A` converge to those of `W`, uniformly for `|t| ≤ 1`, `‖q‖ ≤ Q`. -/
theorem tendsto_entries {Q : ℝ} {A : ℕ × (ℝ × R3) → Hil M →L[ℂ] Hil M} {W : ℝ × R3 → Hil M →L[ℂ] Hil M}
    (hW : ∀ p, ‖W p‖ ≤ 1)
    (est : ∀ ε > 0, ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → ∀ t : ℝ, ∀ q : R3, |t| ≤ 1 → ‖q‖ ≤ Q →
      ∀ x y : Site, Site.norm x ≤ r → Site.norm y ≤ r → ∀ o o' : Fin M,
        ‖⟪basisVec x o, A (r, (t, q)) (basisVec y o')⟫_ℂ -
          Complex.exp (Complex.I * (inner ℝ q ((r : ℝ)⁻¹ • Site.toE x) : ℂ)) *
            ⟪basisVec x o, W (t, q) (basisVec y o')⟫_ℂ‖ ≤ ε)
    (i j : Site × Fin M) :
    Tendsto (fun k => ⟪siteBasis M i, A k (siteBasis M j)⟫_ℂ - ⟪siteBasis M i, W k.2 (siteBasis M j)⟫_ℂ)
      (scaleFilter Q) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r₀, hr₀⟩ := est (ε / 3) (by positivity)
  obtain ⟨r₁, hr₁⟩ := exists_nat_ge (max (Site.norm i.1) (Site.norm j.1) + (|Q| * Site.norm i.1 + 1) * 3 / ε)
  refine eventually_scaleFilter ⟨max (max r₀ r₁) 1, fun r hr t q ht hq => ?_⟩
  have hr0 : r₀ ≤ r := (le_max_left _ _).trans ((le_max_left _ _).trans hr)
  have hr1 : (r₁ : ℝ) ≤ r := by exact_mod_cast (le_max_right _ _).trans ((le_max_left _ _).trans hr)
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 ((le_max_right _ _).trans hr)).bot_lt
  have hn0 : 0 ≤ Site.norm i.1 := norm_nonneg _
  have hQ : 0 ≤ |Q| * Site.norm i.1 := by positivity
  have hfrac : 0 ≤ (|Q| * Site.norm i.1 + 1) * 3 / ε := by positivity
  have hxi : Site.norm i.1 ≤ r := by
    have := le_max_left (Site.norm i.1) (Site.norm j.1)
    linarith
  have hyj : Site.norm j.1 ≤ r := by
    have := le_max_right (Site.norm i.1) (Site.norm j.1)
    linarith
  have h1 := hr₀ r hr0 t q ht hq i.1 j.1 hxi hyj i.2 j.2
  set θ : ℝ := inner ℝ q ((r : ℝ)⁻¹ • Site.toE i.1)
  set w : ℂ := ⟪basisVec i.1 i.2, W (t, q) (basisVec j.1 j.2)⟫_ℂ
  have hw : ‖w‖ ≤ 1 := by
    refine (norm_inner_le_norm _ _).trans ?_
    have hb : ∀ (x : Site) (o : Fin M), ‖(basisVec x o : Hil M)‖ = 1 := fun x o => by
      rw [basisVec, lp.norm_single (by norm_num), norm_one]
    rw [hb, one_mul]
    exact ((W (t, q)).le_opNorm _).trans (by rw [hb, mul_one]; exact hW _)
  have hθ : |θ| ≤ ε / 3 := by
    refine (abs_inner_le hq i.1 hrpos).trans ?_
    rw [div_le_iff₀ hrpos]
    have hQ' : Q * Site.norm i.1 ≤ |Q| * Site.norm i.1 := mul_le_mul_of_nonneg_right (le_abs_self Q) hn0
    have hr1' : (|Q| * Site.norm i.1 + 1) * 3 / ε ≤ r := by
      have := le_max_left (Site.norm i.1) (Site.norm j.1)
      linarith
    rw [div_le_iff₀ hε] at hr1'
    nlinarith
  have h2 : ‖(Complex.exp (Complex.I * (θ : ℂ)) - 1) * w‖ ≤ ε / 3 := by
    rw [norm_mul]
    refine (mul_le_mul Real.norm_exp_I_mul_ofReal_sub_one_le hw (norm_nonneg _) (norm_nonneg _)).trans ?_
    rw [mul_one, Real.norm_eq_abs]
    exact hθ
  rw [dist_zero_right]
  change ‖⟪basisVec i.1 i.2, A (r, (t, q)) (basisVec j.1 j.2)⟫_ℂ - w‖ < ε
  have e : ⟪basisVec i.1 i.2, A (r, (t, q)) (basisVec j.1 j.2)⟫_ℂ - w =
      (⟪basisVec i.1 i.2, A (r, (t, q)) (basisVec j.1 j.2)⟫_ℂ - Complex.exp (Complex.I * (θ : ℂ)) * w) +
        (Complex.exp (Complex.I * (θ : ℂ)) - 1) * w := by ring
  rw [e]
  have := norm_add_le (⟪basisVec i.1 i.2, A (r, (t, q)) (basisVec j.1 j.2)⟫_ℂ -
    Complex.exp (Complex.I * (θ : ℂ)) * w) ((Complex.exp (Complex.I * (θ : ℂ)) - 1) * w)
  linarith

end QD.Lib.RandomTwo
