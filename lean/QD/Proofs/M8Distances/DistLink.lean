module

public import QD.Proofs.M8Distances.IntervalLeft
public import QD.Proofs.M8Distances.LeftHorizon

/-!
# Lemma 13.8, the strict-bounds step: an interval link of the distance chain at the left limit of its end (proof of Lemma 13.8)

Step 3 bounds, for `t' ∈ [c, c')` and the horizon `c'`, the distance `dist_{1-c'}(cont_{c'-c}X_c, cont_{c'-t'}X_{t'})` at the right
values of the path. Just before `c'` these are the left values, whose upper solutions and resolvents converge to those of the left
limit `c'⁻` (`tendsto_upper_left`), and `cont_{c'-t'} → id`: the chain's interval link `dist_{1-c'}(cont_{c'-c}X_c, X_{c'⁻})` obeys
the same bound (`distOpp_horizon_left`, `distSame_horizon_left`): `dist_interval_left`.
-/

@[expose] public section

open Filter Topology
open QD.Lib.BranchRegularity
open scoped Matrix ComplexConjugate ENNReal

namespace QD.M8Distances

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {ℓ ℓin : ℝ} {Hhat Ytilde : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}

/-- **An interval link at the left limit of its end**, for both distances. -/
theorem dist_interval_left (hM : 0 < M) {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    {z : ℂ} (hz : 0 < z.im) (hre : |z.re| < 2) (hL : 1 ≤ ℓin) (hHc : Continuous Hhat)
    (hHh : ∀ u, (Hhat u).IsHermitian) (hY : ∀ s, M8.IsCorrectionTime ℓ ℓin s → (Ytilde s).IsHermitian) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (𝒬 : Matrix Λ Λ ℂ) (v₀ : Λ → ℂ) (Y₀ Y₀' : Matrix Λ Λ ℂ) {ε : ℝ}
    (hev : ∀ᶠ u in 𝓝[<] t, ∃ g : Λ → ℂ, IsUpperSolution (M8.comparisonPath ℓ ℓin Hhat Ytilde u) (walkMatrix c Λ) u z g ∧
      distOpp (walkMatrix c Λ) 𝒬 (1 - t) (specGap z (conj z)) (vStarPair (scStieltjes z) (scStieltjes (conj z))) v₀ Y₀
        (traceGap g (fun x => conj (g x))) (continuation (walkMatrix c Λ) (t - u)
          (twoRes (shiftedResolvent (M8.comparisonPath ℓ ℓin Hhat Ytilde u) (walkMatrix c Λ) u z g)
            (shiftedResolvent (M8.comparisonPath ℓ ℓin Hhat Ytilde u) (walkMatrix c Λ) u z g)ᴴ)) ≤ ENNReal.ofReal ε ∧
      distSame (1 - t) z.im Y₀' (continuation (walkMatrix c Λ) (t - u)
          (twoRes (shiftedResolvent (M8.comparisonPath ℓ ℓin Hhat Ytilde u) (walkMatrix c Λ) u z g)
            (shiftedResolvent (M8.comparisonPath ℓ ℓin Hhat Ytilde u) (walkMatrix c Λ) u z g))) ≤ ε)
    {g : Λ → ℂ} (hg : IsUpperSolution (M8.comparisonPathLeft ℓ ℓin Hhat Ytilde t) (walkMatrix c Λ) t z g) :
    distOpp (walkMatrix c Λ) 𝒬 (1 - t) (specGap z (conj z)) (vStarPair (scStieltjes z) (scStieltjes (conj z))) v₀ Y₀
        (traceGap g (fun x => conj (g x)))
        (twoRes (shiftedResolvent (M8.comparisonPathLeft ℓ ℓin Hhat Ytilde t) (walkMatrix c Λ) t z g)
          (shiftedResolvent (M8.comparisonPathLeft ℓ ℓin Hhat Ytilde t) (walkMatrix c Λ) t z g)ᴴ) ≤ ENNReal.ofReal ε ∧
      distSame (1 - t) z.im Y₀'
        (twoRes (shiftedResolvent (M8.comparisonPathLeft ℓ ℓin Hhat Ytilde t) (walkMatrix c Λ) t z g)
          (shiftedResolvent (M8.comparisonPathLeft ℓ ℓin Hhat Ytilde t) (walkMatrix c Λ) t z g)) ≤ ε := by
  classical
  set Q : ℝ → (Λ → ℂ) → Prop := fun u g' =>
    IsUpperSolution (M8.comparisonPath ℓ ℓin Hhat Ytilde u) (walkMatrix c Λ) u z g' ∧
      distOpp (walkMatrix c Λ) 𝒬 (1 - t) (specGap z (conj z)) (vStarPair (scStieltjes z) (scStieltjes (conj z))) v₀ Y₀
        (traceGap g' (fun x => conj (g' x))) (continuation (walkMatrix c Λ) (t - u)
          (twoRes (shiftedResolvent (M8.comparisonPath ℓ ℓin Hhat Ytilde u) (walkMatrix c Λ) u z g')
            (shiftedResolvent (M8.comparisonPath ℓ ℓin Hhat Ytilde u) (walkMatrix c Λ) u z g')ᴴ)) ≤ ENNReal.ofReal ε ∧
      distSame (1 - t) z.im Y₀' (continuation (walkMatrix c Λ) (t - u)
          (twoRes (shiftedResolvent (M8.comparisonPath ℓ ℓin Hhat Ytilde u) (walkMatrix c Λ) u z g')
            (shiftedResolvent (M8.comparisonPath ℓ ℓin Hhat Ytilde u) (walkMatrix c Λ) u z g'))) ≤ ε with hQ
  let gf : ℝ → Λ → ℂ := fun u => if h : ∃ g', Q u g' then Classical.choose h else 0
  have hgf : ∀ u, (∃ g', Q u g') → Q u (gf u) := fun u h => by
    simp only [gf, h, ↓reduceDIte]
    exact Classical.choose_spec h
  have hherm := QD.Lib.M8Path.isHermitian_comparisonPathLeft hL hHh hY
  have hev' : ∀ᶠ u in 𝓝[<] t, (M8.comparisonPath ℓ ℓin Hhat Ytilde u).IsHermitian ∧
      IsUpperSolution (M8.comparisonPath ℓ ℓin Hhat Ytilde u) (walkMatrix c Λ) u z (gf u) := by
    filter_upwards [hev, QD.Lib.M8DistShared.eventually_not_isCorrectionTime_nhdsLT (ℓ := ℓ) hL t] with u hu hn
    have h := (hgf u hu).1
    rw [QD.Lib.M8Path.comparisonPath_of_not hL hn] at h ⊢
    exact ⟨hherm u, h⟩
  obtain ⟨h1, h2⟩ := tendsto_upper_left hM hc hdeg (QD.Lib.M8DistShared.tendsto_comparisonPath_nhdsLT hL hHc t) hz hev' (hherm t) ht0 ht1 hg
  have hδ : Tendsto (fun u : ℝ => t - u) (𝓝[<] t) (𝓝 0) := by
    have h : Tendsto (fun u : ℝ => t - u) (𝓝 t) (𝓝 (t - t)) := (continuous_const.sub continuous_id).tendsto t
    rw [sub_self] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hgap : Continuous fun g : Λ → ℂ => traceGap g fun y => conj (g y) :=
    continuous_pi fun y => ((continuous_apply y).sub (Complex.continuous_conj.comp (continuous_apply y))).div_const _
  obtain ⟨B, hSB, hB, -, -⟩ := walk_facts (Λ := Λ) hc hdeg
  have hm := im_scStieltjes_pos_of_re hz hre
  have hΔ : ‖specGap z (conj z)‖ = z.im := by
    rw [specGap_conj_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz]
  have hne : specGap z (conj z) + ((1 - t : ℝ) : ℂ) * vStarPair (scStieltjes z) (scStieltjes (conj z)) ≠ 0 := by
    rw [specGap_conj_eq, vStar_conj_eq, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_ne_zero]
    have : 0 ≤ (1 - t) * (scStieltjes z).im := mul_nonneg (by linarith) hm.le
    linarith
  refine ⟨distOpp_horizon_left hSB hB 𝒬 _ _ v₀ Y₀ ((hgap.tendsto g).comp h1)
    ((continuous_twoRes_adj.tendsto _).comp h2) hδ (by rw [hΔ]; linarith) hne
    (hev.mono fun u hu => (hgf u hu).2.1), ?_⟩
  exact distSame_horizon_left (walkMatrix c Λ) Y₀' ((continuous_twoRes.tendsto _).comp h2) hδ
    (hev.mono fun u hu => (hgf u hu).2.2)

end QD.M8Distances
