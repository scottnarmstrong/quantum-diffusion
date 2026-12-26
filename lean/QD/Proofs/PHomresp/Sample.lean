module

public import QD.Lib.ResponseWeight
public import QD.Proofs.PHomresp.Taylor

/-!
# Proposition 16.3: lattice samples of functions with decaying derivatives

The sample point of a site `x` is `y_x = x/r` (`samplePt r x`), and `(1 + |y_x|)^{-10} = wt r x`. For `F` with
`DecayBound N P F` and a directional derivative `D^nF(·)v`:
* `norm_dd_sample_le`: `|D^nF(y_x)v| ≤ P wt(x) ∏|vᵢ|`;
* `norm_dd_sample_sub_le`: for sites `x, y` within distance `r` of `x₀`,
  `|D^nF(y_y)v - D^nF(y_x)v| ≤ 2^{10} P wt(x₀) |y - x|/r ∏|vᵢ|` (the local Lipschitz bound);
* `norm_dd_sample_taylor_le`: `|D^nF(y_{x+e})v - D^nF(y_x)v - D^{n+1}F(y_x)(e/r, v)| ≤ 2^{10} P wt(x) (|e|/r)² ∏|vᵢ|`.
-/

@[expose] public section

namespace QD.PHomresp

open QD.Lib.ResponseWeight

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The sample point `x/r` of a site. -/
noncomputable def samplePt (r : ℝ) (x : Site) : EuclideanSpace ℝ (Fin 3) :=
  r⁻¹ • Site.toE x

lemma toE_sub (x y : Site) : Site.toE (x - y) = Site.toE x - Site.toE y := by
  ext i
  simp [Site.toE]

lemma samplePt_sub (r : ℝ) (x y : Site) : samplePt r y - samplePt r x = r⁻¹ • Site.toE (y - x) := by
  rw [samplePt, samplePt, ← smul_sub, toE_sub]

lemma norm_samplePt_sub {r : ℝ} (hr : 0 < r) (x y : Site) :
    ‖samplePt r y - samplePt r x‖ = Site.norm (y - x) / r := by
  rw [samplePt_sub, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, Site.norm, inv_mul_eq_div]

lemma decay_samplePt {r : ℝ} (hr : 0 < r) (x : Site) : (1 + ‖samplePt r x‖) ^ (-10 : ℤ) = wt r x := by
  rw [samplePt, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, wt, Site.norm, inv_mul_eq_div]

lemma norm_dd_sample_le {N : ℕ} {P r : ℝ} {F : EuclideanSpace ℝ (Fin 3) → G} (hD : DecayBound N P F) (hr : 0 < r)
    {n : ℕ} (hn : n ≤ N) (v : Fin n → EuclideanSpace ℝ (Fin 3)) (x : Site) :
    ‖dd F n v (samplePt r x)‖ ≤ P * wt r x * ∏ i, ‖v i‖ := by
  calc ‖dd F n v (samplePt r x)‖ ≤ ‖iteratedFDeriv ℝ n F (samplePt r x)‖ * ∏ i, ‖v i‖ := norm_dd_le _ _ _ _
    _ ≤ P * wt r x * ∏ i, ‖v i‖ := by
        gcongr
        rw [← decay_samplePt hr x]
        exact hD n hn _

/-- **The local Lipschitz bound** of a sampled derivative. -/
lemma norm_dd_sample_sub_le {N : ℕ} {P r : ℝ} {F : EuclideanSpace ℝ (Fin 3) → G} (hF : ContDiff ℝ N F)
    (hD : DecayBound N P F) (hr : 0 < r) {n : ℕ} (hn : n + 1 ≤ N) (v : Fin n → EuclideanSpace ℝ (Fin 3))
    {x y x₀ : Site} (hx : Site.norm (x - x₀) ≤ r) (hy : Site.norm (y - x₀) ≤ r) :
    ‖dd F n v (samplePt r y) - dd F n v (samplePt r x)‖ ≤ 2 ^ 10 * P * wt r x₀ * (Site.norm (y - x) / r) * ∏ i, ‖v i‖ := by
  have ha : ‖samplePt r x - samplePt r x₀‖ ≤ 1 := by
    rw [norm_samplePt_sub hr, div_le_one hr]
    exact hx
  have hb : ‖samplePt r y - samplePt r x₀‖ ≤ 1 := by
    rw [norm_samplePt_sub hr, div_le_one hr]
    exact hy
  have h := norm_dd_sub_le hF hD hn v ha hb
  rwa [decay_samplePt hr, norm_samplePt_sub hr] at h

/-- **The Taylor bound** of a sampled derivative along a step `e` with `|e| ≤ r`. -/
lemma norm_dd_sample_taylor_le {N : ℕ} {P r : ℝ} {F : EuclideanSpace ℝ (Fin 3) → G} (hF : ContDiff ℝ N F)
    (hD : DecayBound N P F) (hr : 0 < r) {n : ℕ} (hn : n + 2 ≤ N) (v : Fin n → EuclideanSpace ℝ (Fin 3))
    (x e : Site) (he : Site.norm e ≤ r) :
    ‖dd F n v (samplePt r (x + e)) - dd F n v (samplePt r x) - dd F (n + 1) (Fin.cons (r⁻¹ • Site.toE e) v) (samplePt r x)‖
      ≤ 2 ^ 10 * P * wt r x * (Site.norm e / r) ^ 2 * ∏ i, ‖v i‖ := by
  have hxe : x + e - x = e := by abel
  have ha : ‖samplePt r x - samplePt r x‖ ≤ 1 := by simp
  have hb : ‖samplePt r (x + e) - samplePt r x‖ ≤ 1 := by
    rw [norm_samplePt_sub hr, div_le_one hr, hxe]
    exact he
  have h := norm_dd_taylor_le hF hD hn v ha hb
  rwa [decay_samplePt hr, norm_samplePt_sub hr, samplePt_sub, hxe] at h

end QD.PHomresp
