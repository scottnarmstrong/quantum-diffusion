module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.Linarith

/-!
# Proposition 11.1, Step 3: a strict bound over a compact family persists nearby

proof of Proposition 11.1 ("every inequality that could cause an exit is strict"). The tests of Definition 8.5 are bounds
`f(G, ψ) ≤ θ w(G, ψ)` over all unit vectors `ψ` (a compact set) and finitely many sites, indices and boxes. If at the data `G₀`
the bound holds with `θ < 1` and a positive threshold, it holds with `θ = 1` for all data near `G₀`, uniformly in `ψ`.
-/

@[expose] public section

open Filter Topology

namespace QD.Propagation

variable {α Y : Type*} [TopologicalSpace α] [TopologicalSpace Y]

/-- **Uniform strict margin.** A strict inequality between functions jointly continuous at `{a₀} × K`, `K` compact, persists
for all `a` near `a₀`, uniformly on `K`. -/
lemma eventually_forall_lt {K : Set Y} (hK : IsCompact K) {f w : α → Y → ℝ} {a₀ : α}
    (hf : ∀ y ∈ K, ContinuousAt (fun p : α × Y => f p.1 p.2) (a₀, y))
    (hw : ∀ y ∈ K, ContinuousAt (fun p : α × Y => w p.1 p.2) (a₀, y)) (hlt : ∀ y ∈ K, f a₀ y < w a₀ y) :
    ∀ᶠ a in 𝓝 a₀, ∀ y ∈ K, f a y < w a y :=
  hK.eventually_forall_of_forall_eventually fun y hy => (hf y hy).eventually_lt (hw y hy) (hlt y hy)

/-- A bound with the factor `θ < 1` and a positive right side is strict. -/
lemma lt_of_le_mul {θ x w : ℝ} (hθ : θ < 1) (hw : 0 < w) (h : x ≤ θ * w) : x < w := by
  nlinarith

/-- **Strict margin for a scaled test.** If `f(a₀, y) ≤ θ w(a₀, y)` on the compact `K` with `θ < 1` and `w(a₀, ·) > 0`, then
`f(a, y) ≤ w(a, y)` on `K` for all `a` near `a₀`. -/
lemma eventually_forall_le_of_le_mul {K : Set Y} (hK : IsCompact K) {f w : α → Y → ℝ} {a₀ : α} {θ : ℝ} (hθ : θ < 1)
    (hf : ∀ y ∈ K, ContinuousAt (fun p : α × Y => f p.1 p.2) (a₀, y))
    (hw : ∀ y ∈ K, ContinuousAt (fun p : α × Y => w p.1 p.2) (a₀, y)) (hpos : ∀ y ∈ K, 0 < w a₀ y)
    (hle : ∀ y ∈ K, f a₀ y ≤ θ * w a₀ y) : ∀ᶠ a in 𝓝 a₀, ∀ y ∈ K, f a y ≤ w a y := by
  filter_upwards [eventually_forall_lt hK hf hw fun y hy => lt_of_le_mul hθ (hpos y hy) (hle y hy)] with a ha y hy
  exact (ha y hy).le

end QD.Propagation
