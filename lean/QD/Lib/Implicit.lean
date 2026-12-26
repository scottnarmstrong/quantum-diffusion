module

public import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Library: gluing the local implicit functions along a branch of solutions

A branch of solutions `b` of `F (x, g) = 0` over an arbitrary set `K`, which is locally the only continuous solution, extends to a
`C²` solution on an open neighbourhood of `K`.
-/

public section

open Metric Filter
open scoped Topology ContDiff

namespace QD.Lib.Implicit

variable {X G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

/-- The glued implicit function. -/
theorem exists_implicit_extension {Ω : Set (X × G)} (hΩ : IsOpen Ω) (F : X × G → G) (hF : ∀ p ∈ Ω, ContDiffAt ℝ 2 F p)
    (hinv : ∀ p ∈ Ω, (fderiv ℝ F p ∘L .inr ℝ X G).IsInvertible) (K : Set X) (b : X → G)
    (hb : ∀ x ∈ K, (x, b x) ∈ Ω ∧ F (x, b x) = 0)
    (huniq : ∀ p ∈ K, ∀ ψ : X → G, ContinuousAt ψ p → ψ p = b p → (∀ᶠ y in 𝓝 p, (y, ψ y) ∈ Ω ∧ F (y, ψ y) = 0) →
      ∀ᶠ y in 𝓝 p, y ∈ K → ψ y = b y) :
    ∃ (U : Set X) (φ : X → G), IsOpen U ∧ K ⊆ U ∧ ContDiffOn ℝ 2 φ U ∧ (∀ x ∈ U, (x, φ x) ∈ Ω ∧ F (x, φ x) = 0) ∧
      ∀ x ∈ K, φ x = b x := by
  classical
  have two : (2 : ℕ∞ω) ≠ 0 := two_ne_zero
  have key : ∀ p : K, ∃ (ψ : X → G) (r : ℝ), 0 < r ∧ ψ p.1 = b p.1 ∧ ∀ y ∈ ball p.1 r,
      ContDiffAt ℝ 2 ψ y ∧ (y, ψ y) ∈ Ω ∧ F (y, ψ y) = 0 ∧ (y ∈ K → ψ y = b y) := by
    rintro ⟨p, hp⟩
    obtain ⟨hmem, h0⟩ := hb p hp
    have cdf := hF _ hmem
    have if₂ := hinv _ hmem
    set ψ := cdf.implicitFunction two if₂ with hψ
    have hself : ψ p = b p := cdf.implicitFunction_apply_self two if₂
    have hcd : ContDiffAt ℝ 2 ψ p := cdf.contDiffAt_implicitFunction two if₂
    have h1 : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ 2 ψ y := hcd.eventually (by simp)
    have h2 : ∀ᶠ y in 𝓝 p, (y, ψ y) ∈ Ω := by
      have : ContinuousAt (fun y => (y, ψ y)) p := continuousAt_id.prodMk hcd.continuousAt
      refine this.preimage_mem_nhds (hΩ.mem_nhds ?_)
      rwa [hself]
    have h3 : ∀ᶠ y in 𝓝 p, F (y, ψ y) = 0 := by
      have := cdf.eventually_apply_implicitFunction two if₂
      simpa only [h0, ← hψ] using this
    have h4 := huniq p hp ψ hcd.continuousAt hself (h2.and h3)
    obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and (h2.and (h3.and h4)))
    exact ⟨ψ, r, hr, hself, h⟩
  choose ψ r hr hself hψ using key
  have agree : ∀ p q : K, r p ≤ r q → ∀ x ∈ ball p.1 (r p / 3), x ∈ ball q.1 (r q / 3) → ψ p x = ψ q x := by
    intro p q hpq x hxp hxq
    have hrp := hr p
    have hsub : ball p.1 (r p / 3) ⊆ ball p.1 (r p) := ball_subset_ball (by linarith)
    have hsubq : ball p.1 (r p / 3) ⊆ ball q.1 (r q) := by
      intro y hy
      rw [mem_ball] at hy hxp hxq ⊢
      have h1 := dist_triangle4 y p.1 x q.1
      rw [dist_comm p.1 x] at h1
      linarith
    have hpball : p.1 ∈ ball p.1 (r p / 3) := mem_ball_self (by linarith)
    have hp0 : ψ q p.1 = ψ p p.1 := by
      rw [hself p]
      exact (hψ q _ (hsubq hpball)).2.2.2 p.2
    have hpre : IsPreconnected (ball p.1 (r p / 3)) := (convex_ball _ _).isPreconnected
    have heq : Set.EqOn (ψ p) (ψ q) (ball p.1 (r p / 3)) := by
      have hcp : ContinuousOn (ψ p) (ball p.1 (r p / 3)) := fun y hy =>
        (hψ p y (hsub hy)).1.continuousAt.continuousWithinAt
      have hcq : ContinuousOn (ψ q) (ball p.1 (r p / 3)) := fun y hy =>
        (hψ q y (hsubq hy)).1.continuousAt.continuousWithinAt
      set A := {y | ψ p y = ψ q y ∧ y ∈ ball p.1 (r p / 3)} with hA
      have hAopen : IsOpen A := by
        rw [isOpen_iff_mem_nhds]
        rintro y ⟨hy, hyb⟩
        obtain ⟨-, hmem, h0, -⟩ := hψ p y (hsub hyb)
        have cdf := hF _ hmem
        have if₂ := hinv _ hmem
        have hu := cdf.eventually_apply_eq_iff_implicitFunction two if₂
        have hcontp : ContinuousAt (fun w => (w, ψ p w)) y := continuousAt_id.prodMk (hψ p y (hsub hyb)).1.continuousAt
        have hcontq : ContinuousAt (fun w => (w, ψ q w)) y := continuousAt_id.prodMk (hψ q y (hsubq hyb)).1.continuousAt
        have hup := hcontp.eventually hu
        have huq : ∀ᶠ w in 𝓝 y, F (w, ψ q w) = F (y, ψ p y) ↔ cdf.implicitFunction two if₂ w = ψ q w := by
          have : Tendsto (fun w => (w, ψ q w)) (𝓝 y) (𝓝 (y, ψ p y)) := by
            rw [hy]
            exact hcontq
          exact this.eventually hu
        filter_upwards [hup, huq, isOpen_ball.mem_nhds hyb] with w h1 h2 hw
        refine ⟨?_, hw⟩
        have e1 := h1.1 (by rw [(hψ p w (hsub hw)).2.2.1, h0])
        have e2 := h2.1 (by rw [(hψ q w (hsubq hw)).2.2.1, h0])
        exact e1.symm.trans e2
      have hsubA : ball p.1 (r p / 3) ⊆ A := by
        refine hpre.subset_of_closure_inter_subset hAopen ⟨p.1, hpball, hp0.symm, hpball⟩ ?_
        rintro y ⟨hyc, hyb⟩
        refine ⟨?_, hyb⟩
        have : (𝓝[A] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hyc
        have hAsub : A ⊆ ball p.1 (r p / 3) := fun w hw => hw.2
        have t1 : Tendsto (ψ p) (𝓝[A] y) (𝓝 (ψ p y)) := (hcp y hyb).mono_left (nhdsWithin_mono _ hAsub)
        have t2 : Tendsto (ψ q) (𝓝[A] y) (𝓝 (ψ q y)) := (hcq y hyb).mono_left (nhdsWithin_mono _ hAsub)
        refine tendsto_nhds_unique t1 (t2.congr' ?_)
        filter_upwards [self_mem_nhdsWithin] with w hw using hw.1.symm
      exact fun y hy => (hsubA hy).1
    exact heq hxp
  have agree' : ∀ p q : K, ∀ x ∈ ball p.1 (r p / 3), x ∈ ball q.1 (r q / 3) → ψ p x = ψ q x := by
    intro p q x hp hq
    rcases le_total (r p) (r q) with h | h
    · exact agree p q h x hp hq
    · exact (agree q p h x hq hp).symm
  set U := ⋃ p : K, ball p.1 (r p / 3) with hU
  let φ : X → G := fun x => if h : ∃ p : K, x ∈ ball p.1 (r p / 3) then ψ h.choose x else 0
  have hφ : ∀ p : K, ∀ x ∈ ball p.1 (r p / 3), φ x = ψ p x := by
    intro p x hx
    have h : ∃ p : K, x ∈ ball p.1 (r p / 3) := ⟨p, hx⟩
    simp only [φ, dite_eq_left h]
    exact agree' _ _ x h.choose_spec hx
  have hKU : ∀ x (hx : x ∈ K), x ∈ ball x (r ⟨x, hx⟩ / 3) := fun x hx => mem_ball_self (by linarith [hr ⟨x, hx⟩])
  have hbig : ∀ p : K, ∀ x ∈ ball p.1 (r p / 3), x ∈ ball p.1 (r p) := fun p x hx =>
    ball_subset_ball (by linarith [hr p]) hx
  refine ⟨U, φ, isOpen_iUnion fun _ => isOpen_ball, fun x hx => Set.mem_iUnion.2 ⟨⟨x, hx⟩, hKU x hx⟩, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨p, hp⟩ := Set.mem_iUnion.1 hx
    refine ((hψ p x (hbig p x hp)).1.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [isOpen_ball.mem_nhds hp] with y hy using hφ p y hy
  · intro x hx
    obtain ⟨p, hp⟩ := Set.mem_iUnion.1 hx
    rw [hφ p x hp]
    exact ⟨(hψ p x (hbig p x hp)).2.1, (hψ p x (hbig p x hp)).2.2.1⟩
  · intro x hx
    rw [hφ ⟨x, hx⟩ x (hKU x hx)]
    exact hself ⟨x, hx⟩

end QD.Lib.Implicit
