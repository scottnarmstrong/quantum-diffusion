module

public import QD.Lib.GoodHamSet
public import QD.Lib.BoundaryLevels
public import QD.Lib.CauchyKernel

/-!
# Library: boundary values of the resolvent entries from countably many height conditions

proof of Proposition 15.2 (the uniform Cauchy criterion) read on the Borel sets `QD.Lib.GoodHamSet.heightSet`: a good matrix
which lies in the height sets at a sequence of heights `η i`, with errors `e i → 0`, has boundary values of the entries on `T`
at every energy of `[a, b]`. The continuity of the entries in `(E, q)`, `q > 0`, is read off the spectral measures of the Borel
calculus (Stieltjes transforms and polarization), so no statement on the resolvent of a self-adjoint operator is needed.
-/

@[expose] public section

open MeasureTheory UnboundedSpectral Filter Topology
open scoped InnerProductSpace

namespace QD.Lib.HeightLimits

open QD.Lib.ResolventLimit QD.Lib.GoodHamSet

variable {M : ℕ}

/-- A diagonal form of the resolvent, a Stieltjes transform, is continuous on the upper half-plane. -/
lemma continuousOn_diagonal_form {A : Hil M →ₗ.[ℂ] Hil M} {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} (hΦ : IsBorelCalculus A Φ)
    (ψ : Hil M) : ContinuousOn (fun z : ℂ => ⟪ψ, Φ (fun s => ((s : ℂ) - z)⁻¹) ψ⟫_ℂ) {z : ℂ | 0 < z.im} := by
  obtain ⟨μ, hμ, hf⟩ := hΦ.2 ψ
  have : IsFiniteMeasure μ := hμ.1
  have him : ∀ (z : ℂ) (s : ℝ), ((s : ℂ) - z).im = -z.im := fun z s => by simp
  have hbd : ∀ z : ℂ, 0 < z.im → ∀ s : ℝ, ‖((s : ℂ) - z)⁻¹‖ ≤ z.im⁻¹ := fun z hz s => by
    refine (QD.Lib.CauchyKernel.norm_inv_le_inv_abs_im (him z s ▸ neg_ne_zero.2 hz.ne')).trans_eq ?_
    rw [him z s, abs_neg, abs_of_pos hz]
  have hm : ∀ z : ℂ, Measurable fun s : ℝ => ((s : ℂ) - z)⁻¹ := fun z => by fun_prop
  have hint : ∀ z : ℂ, 0 < z.im → Integrable (fun s : ℝ => ((s : ℂ) - z)⁻¹) μ := fun z hz =>
    Integrable.of_bound (hm z).aestronglyMeasurable z.im⁻¹ (Eventually.of_forall (hbd z hz))
  have hF : ∀ z : ℂ, 0 < z.im → ⟪ψ, Φ (fun s => ((s : ℂ) - z)⁻¹) ψ⟫_ℂ = ∫ s, ((s : ℂ) - z)⁻¹ ∂μ := fun z hz =>
    hf _ (hm z) ⟨_, hbd z hz⟩
  intro z hz
  change 0 < z.im at hz
  refine ContinuousAt.continuousWithinAt (tendsto_iff_norm_sub_tendsto_zero.2 ?_)
  set C : ℝ := (z.im / 2)⁻¹ * z.im⁻¹ * μ.real Set.univ with hC
  have hb : ∀ᶠ w in 𝓝 z, ‖⟪ψ, Φ (fun s => ((s : ℂ) - w)⁻¹) ψ⟫_ℂ - ⟪ψ, Φ (fun s => ((s : ℂ) - z)⁻¹) ψ⟫_ℂ‖ ≤
      ‖w - z‖ * C := by
    have hopen : ∀ᶠ w in 𝓝 z, z.im / 2 < w.im :=
      (isOpen_lt continuous_const Complex.continuous_im).mem_nhds (half_lt_self hz)
    filter_upwards [hopen] with w hw
    have hw0 : 0 < w.im := (half_pos hz).trans hw
    rw [hF w hw0, hF z hz, ← integral_sub (hint w hw0) (hint z hz)]
    have hp : ∀ s : ℝ, ‖((s : ℂ) - w)⁻¹ - ((s : ℂ) - z)⁻¹‖ ≤ ‖w - z‖ * ((z.im / 2)⁻¹ * z.im⁻¹) := by
      intro s
      have hne : ∀ u : ℂ, 0 < u.im → (s : ℂ) - u ≠ 0 := fun u hu h0 => by
        have h1 := congrArg Complex.im h0
        rw [him u s, Complex.zero_im] at h1
        exact hu.ne' (neg_eq_zero.1 h1)
      have e : ((s : ℂ) - w)⁻¹ - ((s : ℂ) - z)⁻¹ = (w - z) * (((s : ℂ) - w)⁻¹ * ((s : ℂ) - z)⁻¹) := by
        have h1 := hne w hw0
        have h2 := hne z hz
        field_simp
        ring
      rw [e, norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul ((hbd w hw0 s).trans (inv_anti₀ (half_pos hz) hw.le))
        (hbd z hz s) (norm_nonneg _) (inv_nonneg.2 (half_pos hz).le)) (norm_nonneg _)
    refine (norm_integral_le_of_norm_le_const (Eventually.of_forall hp)).trans_eq ?_
    rw [hC]
    ring
  have h0 : Tendsto (fun w : ℂ => ‖w - z‖ * C) (𝓝 z) (𝓝 0) := by
    have h1 : Tendsto (fun w : ℂ => ‖w - z‖) (𝓝 z) (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.1 tendsto_id
    simpa using h1.mul_const C
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hb h0

/-- On a good matrix, the entry of the resolvent is continuous in `(E, q)` for `q > 0`. -/
lemma continuousOn_ent_of_good {h : Mat M} (g : QD.Lib.ResolventLimit.Good h) (a b : Site × Fin M) :
    ContinuousOn (ent a b h) {p : ℝ × ℝ | 0 < p.2} := by
  obtain ⟨Φ, hΦ⟩ := g.exists_calculus
  have hmaps : Set.MapsTo (fun p : ℝ × ℝ => upper p.1 p.2) {p : ℝ × ℝ | 0 < p.2} {z : ℂ | 0 < z.im} := by
    intro p hp
    change 0 < (upper p.1 p.2).im
    rwa [upper_im]
  have key : ∀ ψ : Hil M, ContinuousOn (fun p : ℝ × ℝ => ⟪Φ (fun s => ((s : ℂ) - upper p.1 p.2)⁻¹) ψ, ψ⟫_ℂ)
      {p : ℝ × ℝ | 0 < p.2} := fun ψ =>
    (Complex.continuous_conj.comp_continuousOn
      ((continuousOn_diagonal_form hΦ ψ).comp continuous_upper.continuousOn hmaps)).congr fun p _ =>
        (inner_conj_symm _ _).symm
  set u : Hil M := basisVec a.1 a.2 with hu
  set v : Hil M := basisVec b.1 b.2 with hv
  have hc := Complex.continuous_conj.comp_continuousOn (((((key (v + u)).sub (key (v - u))).sub
    ((continuousOn_const (c := Complex.I)).mul (key (v + Complex.I • u)))).add
    ((continuousOn_const (c := Complex.I)).mul (key (v - Complex.I • u)))).div_const 4)
  refine hc.congr fun p hp => ?_
  have h1 := inner_map_polarization' (Φ (fun s => ((s : ℂ) - upper p.1 p.2)⁻¹) : Hil M →ₗ[ℂ] Hil M) v u
  rw [ent_eq g hΦ a b (ne_of_gt hp), ← inner_conj_symm]
  exact congrArg _ h1

/-- **The boundary value from the height sets**: a good matrix in the height sets at heights `η i` with errors `e i → 0` has a
limit of every entry on `T` as the height tends to zero, at every energy of `[a, b]`. -/
lemma exists_tendsto_of_mem_heightSets {a b : ℝ} {η e : ℕ → ℝ} (hη : ∀ i, 0 < η i) (he : Tendsto e atTop (𝓝 0))
    {s : ℕ → Set (ℝ × ℝ)} (hs : ∀ i, IsHeightGrid a b (η i) (s i)) {T : Finset (Site × Fin M)} {h : Mat M} (g : QD.Lib.ResolventLimit.Good h)
    (hh : ∀ i, h ∈ heightSet T (s i) (η i) (e i)) {x y : Site × Fin M} (hx : x ∈ T) (hy : y ∈ T) {E : ℝ}
    (hE : E ∈ Set.Icc a b) : ∃ L : ℂ, Tendsto (fun q => ent x y h (E, q)) (𝓝[>] 0) (𝓝 L) := by
  have hstep : ∀ i q, 0 < q → q ≤ η i → ‖ent x y h (E, q) - ent x y h (E, η i)‖ ≤ e i := by
    intro i q hq0 hq
    have hc : ContinuousOn (fun p : ℝ × ℝ => ‖ent x y h p - ent x y h (p.1, η i)‖) (Set.Icc a b ×ˢ Set.Ioc 0 (η i)) := by
      have h1 : ContinuousOn (ent x y h) (Set.Icc a b ×ˢ Set.Ioc 0 (η i)) :=
        (continuousOn_ent_of_good g x y).mono fun p hp => hp.2.1
      have h2 : ContinuousOn (fun p : ℝ × ℝ => ent x y h (p.1, η i)) (Set.Icc a b ×ˢ Set.Ioc 0 (η i)) :=
        (continuousOn_ent_of_good g x y).comp (by fun_prop) fun _ _ => hη i
      exact (h1.sub h2).norm
    exact le_of_dense hc (hs i).sub (hs i).dense (hh i x hx y hy) (E, q) ⟨hE, hq0, hq⟩
  obtain ⟨L, hL, -⟩ := QD.Lib.BoundaryLevels.exists_limit (fun q => ent x y h (E, q)) η e hη he hstep
  exact ⟨L, hL⟩

end QD.Lib.HeightLimits
