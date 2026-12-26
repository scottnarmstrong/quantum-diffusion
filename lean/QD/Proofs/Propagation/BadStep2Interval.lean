module

public import QD.Proofs.Propagation.BadStep2Patch
public import QD.Proofs.Propagation.BadMomentEps

/-!
# Proposition 11.1, Step 2: `M3MomentconsClaim` and Lemma 7.12 on one doubling interval of the common stop

proof of Proposition 11.1. For the doubling interval `[s_a, s_b]` of rank `k`, a parameter `z ∈ U` and a coordinate
`i`: on the patched data of `BadStep2Patch.lean` the stop gives the hypotheses of `momentcons_live` and `moment_live` at the
threshold `ε₂` of the stop, and the damped moment `Y` of `exists_dampedFamily` is one of the patched resolvents. Almost surely,
every path which reaches `s_a` inside the set of the stop satisfies (a), (b) of `M3MomentconsClaim` (the latter at the errors
`δ = 1/(2(j+1))`) and (7.49) of Lemma 7.12 on `[s_a, s_b ∧ σ]`, for the displacement error `dispOf` of `Tracked`.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix NNReal

namespace QD.Propagation

open QD.Lib.RegularStop

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}

/-- The displacement error of `Tracked` along the paths of `H`. -/
noncomputable def dispOf (S : Matrix Λ Λ ℝ) (H : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (η : ℝ) (z : ℂ) (t : ℝ≥0)
    (i : Fin 3) (ω : Ω) : ℝ :=
  displacementError (1 - t) η i (twoRes (resOf S (H t ω) t z) (resOf S (H t ω) t z)ᴴ)
    (walkKernel S t (mscOf z) (mscLowOf z))

lemma dispLive_eq {S : Matrix Λ Λ ℝ} {H Hp : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {η : ℝ} {z : ℂ}
    (hz : z.im = η) {sa : ℝ≥0} {τ : Ω → ℝ≥0} (i : Fin 3) {t : ℝ≥0} {ω : Ω} (h1 : sa ≤ t) (h2 : t ≤ τ ω)
    (hH : Hp t ω = H t ω) : dispLive S Hp z.re η sa τ i t ω = dispOf S H η z t i ω := by
  unfold dispLive dispOf
  rw [resLive_eq h1 h2, mk_re_im_eq hz, walkKernel_mOf S t hz, hH]

/-- What Step 2 uses on one doubling interval, along `ω` (`dispOf` of the parameter `z` and the coordinate `i`). -/
def IntervalOK (hy : Hyps) (B : Base) (S : Matrix Λ Λ ℝ) (H : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (η : ℝ)
    (z : ℂ) (i : Fin 3) (sa sb : ℝ≥0) (σ : Ω → ℝ≥0) (Y : ℝ≥0 → Ω → Matrix Λ Λ ℂ) (ε₂ : ℝ) (ω : Ω) : Prop :=
  (dispOf S H η z sa i ω ≤ 1 / 4 → M3.dampedSup Y sa (window sa sb σ) ω ≤ ENNReal.ofReal (1 / 10) →
    ∀ t, sa ≤ t → t ≤ min sb (σ ω) → dispOf S H η z t i ω < 1 / 2 ∧
      (heightLength (1 - t) η = 2 * heightLength (1 - sa) η → dispOf S H η z t i ω < 1 / 4)) ∧
  (∀ j : ℕ, ε₂ ≤ mcEps2 hy B (1 / ((j : ℝ) + 1) / 2) → mcH0 hy B (1 / ((j : ℝ) + 1) / 2) ≤ heightLength (1 - sa) η →
    M3.dampedSup Y sa (window sa sb σ) ω ≤ ENNReal.ofReal (mcDelta hy B (1 / ((j : ℝ) + 1) / 2)) →
    ∀ t, sa ≤ t → t ≤ min sb (σ ω) → heightLength (1 - t) η = 2 * heightLength (1 - sa) η →
      dispOf S H η z t i ω ≤ 1 / 4 * dispOf S H η z sa i ω + 1 / ((j : ℝ) + 1) / 2) ∧
  (∀ mstar : ℝ, (∀ t, sa ≤ t → t ≤ min sb (σ ω) → dispOf S H η z t i ω ≤ mstar) →
    ∀ t, sa ≤ t → t ≤ min sb (σ ω) → ENNReal.ofReal (dispOf S H η z t i ω) ≤
      ENNReal.ofReal (dispOf S H η z sa i ω + 10 / 101 * mstar +
        1 / 101 * (momC200 hy B * (ε₂ ^ (1 / 200 : ℝ) + (heightLength (1 - sa) η)⁻¹))) +
      M3.dampedSup Y sa (window sa sb σ) ω)

variable {B : Base} {c : Cond} {n : ℕ} {J ν₀ η : ℝ} {U : List ℂ} {𝒢 : Finpartition Λ} {sJ sF : ℝ≥0}

/-- A doubling interval starting before `s_fin` is nonempty. -/
lemma sa_le_sb (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) {k : ℕ} {sa sb : ℝ≥0}
    (hd : IsDoubling η sJ sF k sa sb) (hsF : sa ≤ sF) : sa ≤ sb := by
  by_contra hlt
  have hlt' : (sb : ℝ) < sa := NNReal.coe_lt_coe.2 (not_le.1 hlt)
  have hsF' : (sa : ℝ) ≤ sF := NNReal.coe_le_coe.2 hsF
  have h1 := QD.Lib.DoublingScales.heightLength_lt (η := η) hlt' (hst.pos_of_le hsF')
  have h2 := QD.Lib.DoublingScales.heightLength_le (η := η) hsF' (hst.pos_of_le le_rfl)
  have h0 : 0 < heightLength (1 - (sa : ℝ)) η := heightLength_pos' (hst.pos_of_le hsF')
  have h3 := hd.2.2.2
  have h4 : heightLength (1 - (sa : ℝ)) η ≤ min (2 * heightLength (1 - (sa : ℝ)) η) (heightLength (1 - (sF : ℝ)) η) :=
    le_min (by linarith only [h0]) h2
  linarith only [h1, h3, h4]

/-- `h ≤ 2h(s_a)` on the window. -/
lemma height_le_window (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) {k : ℕ} {sa sb : ℝ≥0}
    (hd : IsDoubling η sJ sF k sa sb) (hsF : sa ≤ sF) {σ : Ω → ℝ≥0} {ω : Ω} {t : ℝ≥0}
    (ht : t ≤ window sa sb σ ω) : heightLength (1 - t) η ≤ 2 * heightLength (1 - sa) η := by
  have hsF' : (sa : ℝ) ≤ sF := NNReal.coe_le_coe.2 hsF
  have h0 : 0 < heightLength (1 - (sa : ℝ)) η := heightLength_pos' (hst.pos_of_le hsF')
  rcases le_max_iff.1 ht with h | h
  · have := QD.Lib.DoublingScales.heightLength_le (η := η) (NNReal.coe_le_coe.2 h) (hst.pos_of_le hsF')
    linarith only [this, h0]
  · have hb : (sb : ℝ) ≤ sF := NNReal.coe_le_coe.2 hd.2.1
    have := QD.Lib.DoublingScales.heightLength_le (η := η) (NNReal.coe_le_coe.2 (h.trans (min_le_left _ _)))
      (hst.pos_of_le hb)
    have h3 := hd.2.2.2
    have h4 := min_le_left (2 * heightLength (1 - (sa : ℝ)) η) (heightLength (1 - (sF : ℝ)) η)
    linarith only [this, h3, h4]

/-- `h(s_a) ≥ J/2` on a doubling interval. -/
lemma half_le_height_sa (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) {k : ℕ} {sa sb : ℝ≥0}
    (hd : IsDoubling η sJ sF k sa sb) : J / 2 ≤ heightLength (1 - sa) η := by
  have hJ1 : 1 ≤ J := by linarith only [hst.two_le]
  have h1 : J / 2 ≤ heightLength (1 - (sJ : ℝ)) η := by
    rw [hst.timeJ]
    exact half_le_heightLength_timeOf hJ1 hst.eta_nonneg
      (hst.eta_le.trans (Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)))
  have h2 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have h0 : 0 ≤ heightLength (1 - (sJ : ℝ)) η := by linarith only [h1, hst.two_le]
  rw [hd.2.2.1]
  nlinarith

end QD.Propagation
