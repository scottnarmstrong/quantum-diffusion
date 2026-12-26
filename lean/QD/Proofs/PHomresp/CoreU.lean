module

public import QD.Proofs.PHomresp.Step6
public import QD.Proofs.PHomresp.Solve

/-!
# Proposition 16.3: the first bound of (the response bounds) from a small residual (proof of Proposition 16.3)

`u_bounds`: if the trial pair `vwᵃ` (16.37) for `Ψ = Ψ̃_r` (the cut-off decaying solution) has residual at most `ε tnorm`, then
`‖u - ū_r‖_{(r)} + ‖Tu - υū_r‖_{(r)} ≤ 3(2ε/m + 2^{11}PK/r + 6P_u/r) + 6D(2^{10}κ)^{1/2}`: `‖u - uᵃ‖` by `scaledNorm_sub_le`,
`‖uᵃ - Ψ_r‖` by (16.38), `‖Ψ_r - ū_r‖` by the tail bound, `‖T‖ ≤ 2`, and `‖Tū_r - υū_r‖` by (16.9).
-/

@[expose] public section

open scoped ComplexConjugate Matrix

namespace QD.PHomresp

open QD.Lib.ResponseWeight


/-- **The first bound of (the response bounds).** -/
theorem u_bounds {c₀ : Site} {n ℓ : ℕ} {Q : EdgeScalarField Site → ℝ} {B : LinearMap.BilinForm ℝ (EdgeScalarField Site)}
    {cst r J : ℝ} {ζ : ℂ} {F : Type*} {src : F → cube c₀ n → ℂ}
    {L : (cube c₀ n → ℂ) → (cube c₀ n → ℂ) × (cube c₀ n → ℂ)}
    (hQ : ∀ p, Q p = B p p) (hr : 1 ≤ r) (hc : 0 < cst) (hζ : 0 < ζ.re) {ε : ℝ} (hε : 0 ≤ ε)
    (hcoer : ∀ P, cst / 2 * cubeNorm (cube c₀ n) P ^ 2 ≤ polarize Q P P) (υ : cube c₀ n → ℝ)
    (hϖ : ∀ x, (transposeSum (slidingTransform (slidingAverage (cube c₀ n) ℓ) υ) x).im = 0)
    (hϖ1 : ∀ x, 1 / 2 ≤ (transposeSum (slidingTransform (slidingAverage (cube c₀ n) ℓ) υ) x).re)
    (hsplit : ∀ u, (L u).1 + (J : ℂ) • (L u).2 = u) {f : F} {u : cube c₀ n → ℂ}
    (hweak : ∀ vw' : (cube c₀ n → ℂ) × (cube c₀ n → ℂ),
      aform (polarize Q) r J ζ (transposeSum (slidingTransform (slidingAverage (cube c₀ n) ℓ) υ)) vw' (L u) =
        scaledInner r (vw'.1 + (J : ℂ) • vw'.2) (src f))
    {ubar : EuclideanSpace ℝ (Fin 3) → ℂ} {P Pu Kt : ℝ} (hD : DecayBound 3 P (cutPsi r ubar)) (hDu : DecayBound 0 Pu ubar) (hKt : 0 ≤ Kt)
    (Pt : Finpartition (cube c₀ n)) (hdiam : ∀ Q ∈ Pt.parts, ∀ x ∈ Q, ∀ y ∈ Q, Site.norm (x - y) ≤ r)
    (Vc Wc : Fin 3 → Site → ℝ) (hVt : ∀ i, ∀ Q ∈ Pt.parts, boxRms Q (fun x (_ : Unit) => Vc i x) ≤ Kt)
    (hWt : ∀ i, ∀ Q ∈ Pt.parts, boxRms Q (fun x (_ : Unit) => J * Wc i x) ≤ Kt)
    (hres : ∀ vw' : (cube c₀ n → ℂ) × (cube c₀ n → ℂ),
      ‖aform (polarize Q) r J ζ (transposeSum (slidingTransform (slidingAverage (cube c₀ n) ℓ) υ)) vw'
          (trialPair (cube c₀ n) r (cutPsi r ubar) Vc Wc) - scaledInner r (vw'.1 + (J : ℂ) • vw'.2) (src f)‖ ≤
        ε * tnorm r J vw')
    (hT : matOpNorm (slidingTransform (slidingAverage (cube c₀ n) ℓ) υ - 1) ≤ 1)
    {κ Du : ℝ} (hℓ : 3 * (ℓ : ℝ) ≤ r) (hκ0 : 0 ≤ κ) (hDu0 : 0 ≤ Du)
    (hκ : ∀ x : cube c₀ n, ∑ y, QD.Lib.SlidingAverage.avgReal (cube c₀ n) ℓ y x * |υ y - 1| ^ 2 ≤ κ)
    (hFu : ∀ x y : Site, supDist x y ≤ ℓ → ‖ubar (samplePt r x) - ubar (samplePt r y)‖ ≤ Du * wt r y) :
    scaledNorm r (u - fun x => ubar (samplePt r x.1)) +
        scaledNorm r (slidingTransform (slidingAverage (cube c₀ n) ℓ) υ *ᵥ u -
          fun x => (υ x : ℂ) * ubar (samplePt r x.1)) ≤
      3 * (2 * ε / min (cst / 2) (ζ.re / 2) + 2 ^ 11 * P * Kt / r + 6 * Pu / r) + 6 * Du * √(2 ^ 10 * κ) := by
  have hr0 : 0 < r := by linarith
  have hPu := decay_P_nonneg hDu
  set T := slidingTransform (slidingAverage (cube c₀ n) ℓ) υ with hTdef
  set vwa := trialPair (cube c₀ n) r (cutPsi r ubar) Vc Wc with hvwa
  set ua : cube c₀ n → ℂ := vwa.1 + (J : ℂ) • vwa.2 with hua
  set Ψr : cube c₀ n → ℂ := fun x => psiS r (cutPsi r ubar) x.1 with hΨr
  set ubr : cube c₀ n → ℂ := fun x => ubar (samplePt r x.1) with hubr
  have ha := scaledNorm_sub_le hQ hr0 hc hζ hε hcoer hϖ hϖ1 hsplit hweak vwa hres
  have hb := scaledNorm_trial_le hD hr hKt Pt hdiam Vc Wc hVt hWt
  have hc' : scaledNorm r (Ψr - ubr) ≤ 6 * Pu / r :=
    scaledNorm_tail_le hr hPu _ (fun x => (cutPsi_sub_sample_le hr hDu x.1).1)
      (fun x hx => (cutPsi_sub_sample_le hr hDu x.1).2 hx)
  have hX : scaledNorm r (u - ubr) ≤ 2 * ε / min (cst / 2) (ζ.re / 2) + 2 ^ 11 * P * Kt / r + 6 * Pu / r := by
    have h1 := scaledNorm_sub_le_add hr0 u ua ubr
    have h2 := scaledNorm_sub_le_add hr0 ua Ψr ubr
    have hb' : scaledNorm r (ua - Ψr) ≤ 2 ^ 11 * P * Kt / r := hb
    linarith
  have hT2 : matOpNorm T ≤ 2 := (matOpNorm_le_one_add T).trans (by linarith)
  have hX0 : 0 ≤ scaledNorm r (u - ubr) := scaledNorm_nonneg hr0 _
  have e : T *ᵥ u - (fun x => (υ x : ℂ) * ubr x) = T *ᵥ (u - ubr) + ((T *ᵥ ubr) - fun x => (υ x : ℂ) * ubr x) := by
    rw [Matrix.mulVec_sub]
    abel
  have h5 := scaledNorm_transform_le hr hℓ hκ0 hDu0 υ hκ (fun z => ubar (samplePt r z)) hFu
  have h5' : scaledNorm r ((T *ᵥ ubr) - fun x => (υ x : ℂ) * ubr x) ≤ 6 * Du * √(2 ^ 10 * κ) := h5
  rw [e]
  have h6 := scaledNorm_add_le hr0 (T *ᵥ (u - ubr)) ((T *ᵥ ubr) - fun x => (υ x : ℂ) * ubr x)
  have h7 := scaledNorm_mulVec_le hr0 T (u - ubr)
  have h8 : matOpNorm T * scaledNorm r (u - ubr) ≤ 2 * scaledNorm r (u - ubr) := mul_le_mul_of_nonneg_right hT2 hX0
  refine (add_le_add_right h6 _).trans ?_
  refine (add_le_add_right (add_le_add (h7.trans h8) h5') _).trans ?_
  linarith

end QD.PHomresp
