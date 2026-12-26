module

public import QD.Statements.M9.M9Symmetric
public import QD.Statements.M9.M9Slopes
public import QD.Statements.Exist.ExistAuxPartitions
public import QD.Statements.Exist.ExistMollifier
public import QD.Statements.Exist.ExistSquareCutoff
public import QD.Proofs.M9Symmetric.Tests

/-!
# Proof of Lemma 14.14 (relative bound from local bounds)

With the tests of §14.10. Normalize `⟨f, 𝒰f⟩ = 1`, `w` the minimizer, `w' = f - w`,
`q = (log J)^{12}`.

* `Pairs`: block pairings summed over the offsets with the weight `(1+|k|)^{-200}`.
* `Blocks`: (6.31) (from Lemma 6.13) on the boxes; distances between boxes at an offset.
* `Glue`: (14.19), `‖Y‖_𝒰 ≤ C`, the replacement of the local residuals by multiples of those of `f'`, the mass of `𝒫`.
* `Reference`: real quadratic forms, `𝒰` and its minimization formula.
* `Band`: the length `a` with a small middle band, the gradient energy of the trial potentials `w̃ᵢ`.
* `Phase`: the phases. Instead of averaging over all phases, each `θᵢ` is chosen so that `∑ₚ tᵢ(x_Q)² Sₚ` is at least its
  average, where `Sₚ ≥ 0` collects the block terms of `f'` and of the mass of `𝒫`; all other estimates are uniform in the phases.
* `Tests`: the parameters, the multipliers, the estimate of `⟨f', Y f'⟩`.
* Here: the tests of (14.24) (from Lemma 14.15) and the lemma.

The input `ExistAuxPartitions` is not used (the statement quantifies over every auxiliary partition).
-/

public section

open scoped Matrix

open Filter MeasureTheory

namespace QD.M9Symmetric

open Finset QD.Lib.AltSlopes

/-! ### The lemma -/

theorem proof : QD.M1Variational.Stmt → QD.M2Cells.Stmt → QD.M9Slopes.Stmt → QD.ExistAuxPartitions.Stmt →
    QD.ExistMollifier.Stmt → QD.ExistSquareCutoff.Stmt → QD.M9Symmetric.Stmt := by
  intro hvar hcells hslopes _ hmoll hcut cstar hcs hcs12 Crg Cdec
  obtain ⟨κ, hκ⟩ := hmoll
  obtain ⟨Ccut, -, hcuts⟩ := hcut
  obtain ⟨Cs, J₁, hsl⟩ := hslopes cstar hcs hcs12 Crg Ccut κ hκ
  obtain ⟨Kκ, hKκ⟩ : ∃ Kκ, Kκ = ∫ s, |deriv κ s| := ⟨_, rfl⟩
  have hKκ0 : 0 ≤ Kκ := by
    rw [hKκ]
    exact integral_nonneg fun _ => abs_nonneg _
  obtain ⟨Bm, hBm⟩ : ∃ Bm, Bm = |Ccut| + 30 * Kκ + 1 := ⟨_, rfl⟩
  have hBm0 : 0 ≤ Bm := by
    have := abs_nonneg Ccut
    linarith
  obtain ⟨Cp, hCp⟩ : ∃ Cp, Cp = 2 * (|Crg| + 3) ^ (200 : ℝ) := ⟨_, rfl⟩
  have hCp0 : 0 ≤ Cp := by
    rw [hCp]
    exact mul_nonneg zero_le_two (Real.rpow_nonneg (add_nonneg (abs_nonneg _) (by norm_num)) _)
  obtain ⟨G, hG⟩ : ∃ G, G = 4 / cstar := ⟨_, rfl⟩
  have hG0 : 0 ≤ G := hG ▸ div_nonneg (by norm_num) hcs.le
  obtain ⟨R, hR⟩ : ∃ R, R = 96 * G + 4 := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := by linarith
  obtain ⟨D, hD⟩ : ∃ D, D = 500000 * G := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by linarith
  obtain ⟨X, hX⟩ : ∃ X, X = R + 64 * D := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by linarith
  obtain ⟨C₀, hC₀⟩ : ∃ C₀, C₀ = 224 * |Cdec| * X := ⟨_, rfl⟩
  have hC₀0 : 0 ≤ C₀ := hC₀ ▸ mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) hX0
  obtain ⟨K, hK⟩ : ∃ K, K = 3 * √|Cs| + 64 * Cp * (2 + 128 * Bm ^ 3) +
      224 * |Cdec| * (X + 128 * |Cs| + 128 * Bm ^ 3 * R) + (C₀ + 128 * Cp) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    rw [hK]
    positivity
  obtain ⟨J₀, hJ₀⟩ := eventually_atTop.1
    ((eventually_sym (7200 / cstar) (2 * √|Cs|)).and (eventually_ge_atTop J₁))
  refine ⟨(3 + 3 * C₀) * √(1800 / cstar) + K, J₀, fun J hJ a₀ n hn c hc hdeg => ?_⟩
  dsimp only
  intro Pm hPt hPr hPlow hPup P hP Y e hYt hY1 hblock he0 he1 hloc
  obtain ⟨⟨hJ1, hlog, hlog24, hloglog, hJ4, hκ1, hκ2⟩, hJJ₁⟩ := hJ₀ J hJ
  have hJ0 : (0 : ℝ) < J := zero_lt_one.trans_le hJ1
  have hlog0 : 0 < Real.log J := by linarith
  have hn0 : 0 < n := by
    have h := (Real.one_le_rpow hJ1 (by norm_num : (0 : ℝ) ≤ 10)).trans hn
    exact_mod_cast zero_lt_one.trans_le h
  have hτ : tauOf J = (J ^ 2)⁻¹ := by
    change J ^ (-2 : ℝ) = _
    rw [Real.rpow_neg hJ0.le, Real.rpow_two]
  -- the walk
  have hc0 : ∀ x j, 0 ≤ c x j := fun x j => hcs.le.trans (hc x j)
  have hc2 : ∀ x j, c x j ≤ 1 / 2 := by
    intro x j
    refine le_trans ?_ (hdeg x)
    unfold Cond.degree
    refine le_trans ?_ (single_le_sum (fun k _ => add_nonneg (hc0 x k) (hc0 _ k)) (mem_univ j))
    exact le_add_of_nonneg_right (hc0 _ j)
  -- the matrix `𝒫`
  have hP0 : Pm.PosSemidef := by
    have h1 : ((1 / 2 : ℝ) • (1 : Matrix (cube a₀ n) (cube a₀ n) ℝ)).PosDef := Matrix.PosDef.one.smul (by norm_num)
    have := Matrix.PosDef.posSemidef_add hPlow h1
    rw [sub_add_cancel] at this
    exact this.posSemidef
  have hPv0 : ∀ v : (cube a₀ n) → ℝ, 0 ≤ v ⬝ᵥ (Pm *ᵥ v) := fun v => by
    have := hP0.dotProduct_mulVec_nonneg v
    rwa [star_trivial] at this
  -- the reference form
  have hbox : IsBox (cube a₀ n) := ⟨fun i => a₀ i + 1, fun i => a₀ i + n, fun i => by
    change a₀ i + 1 ≤ a₀ i + n
    omega, rfl⟩
  obtain ⟨U, hUc, hUt, hUle, hUeq⟩ := ref_form hvar hcs hcs12 hbox hc hdeg hJ0 hτ hPt hPlow
  have hform : ∀ g : (cube a₀ n) → ℝ, ((fun x => (g x : ℂ)) ⬝ᵥ
      (generalMinForm (walkMatrix c (cube a₀ n)) (tauOf J) (cplx Pm) *ᵥ fun x => (g x : ℂ))).re = g ⬝ᵥ (U *ᵥ g) := fun g => by
    rw [hUc, Lib.Cplx.cplx_form, Complex.ofReal_re]
  have hU0 : ∀ g : (cube a₀ n) → ℝ, 0 ≤ g ⬝ᵥ (U *ᵥ g) := fun g => by
    rw [hUeq]
    exact add_nonneg (hPv0 _) (mul_nonneg (sq_nonneg _) (edgeForm_nonneg hc0 _))
  have hminb : ∀ g : (cube a₀ n) → ℝ, g ⬝ᵥ (U *ᵥ g) ≤ 1 →
      ∑ x, (g - generalMinimizer (walkMatrix c (cube a₀ n)) (tauOf J) Pm g) x ^ 2 ≤ 2 ∧
        J ^ 2 * edgeForm c (generalMinimizer (walkMatrix c (cube a₀ n)) (tauOf J) Pm g) ≤ 1 ∧
        gradSq (generalMinimizer (walkMatrix c (cube a₀ n)) (tauOf J) Pm g) ≤ 4 / cstar / J ^ 2 ∧
        gradSq (generalMinimizer (walkMatrix c (cube a₀ n)) (tauOf J) Pm g) ≤ 1 / cstar / J ^ 2 := fun g hg =>
    minimizer_bounds hcs hc hdeg hJ0 hPlow ((hUeq g).ge.trans hg)
  -- the blocks
  have hYb := norm_blk_decay (P := P) Y hblock
  have hPb : ∀ I ∈ auxBoxes P, ∀ I' ∈ auxBoxes P, ‖blk Pm (productBox I) (productBox I')‖ ≤
      Cp * owt (boff P I I') := by
    rw [hCp]
    exact norm_blk_range hP hJ1 hPt hP0 hPup hPr
  -- (14.19) and `‖Y‖_𝒰 ≤ C`
  have hbase : ∀ g v : (cube a₀ n) → ℝ, ∑ x, (g - v) x ^ 2 ≤ 2 → gradSq v ≤ G / J ^ 2 →
      (∑ I ∈ auxBoxes P, ‖WithLp.toLp 2 (cellResidual (productBox I) g (smean (productBox I) v))‖ ^ 2 ≤ R) ∧
      ∀ k, ∑ I ∈ auxBoxes P, ∑ I' ∈ auxBoxes P with boff P I I' = k,
        J ^ 3 * (smean (Λ := cube a₀ n) (productBox I') v - smean (productBox I) v) ^ 2 ≤ D * (1 + (onorm k : ℝ)) ^ 4 :=
    fun g v h2 hg => by
      rw [hR, hD]
      exact base_means hP hJ1 h2 hg
  have hconst : ∀ g : (cube a₀ n) → ℝ, g ⬝ᵥ (U *ᵥ g) ≤ 1 → |g ⬝ᵥ (Y *ᵥ g)| ≤ C₀ := by
    intro g hg
    obtain ⟨h1, -, h3, -⟩ := hminb g hg
    obtain ⟨hr, hm⟩ := hbase g _ h1 (by rw [hG]; exact h3)
    rw [expansion hcells hP hJ0 Y hYt hY1 (fun I => smean (productBox I) (generalMinimizer (walkMatrix c (cube a₀ n)) (tauOf J) Pm g)) g]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun I _ => abs_sum_le_sum_abs _ _).trans ?_)
    rw [hC₀, hX]
    exact sum_abs_cellTerm_le hP hJ1 hD0 hR0 (abs_nonneg _) hYb hr hm
  have hquad : ∀ g : (cube a₀ n) → ℝ, |g ⬝ᵥ (Y *ᵥ g)| ≤ C₀ * (g ⬝ᵥ (U *ᵥ g)) := by
    have hrel : ∀ g : (cube a₀ n) → ℝ, g ⬝ᵥ (U *ᵥ g) = 1 → |g ⬝ᵥ (Y *ᵥ g)| ≤ C₀ := fun g hg => hconst g hg.le
    intro g
    rcases (hU0 g).lt_or_eq with h | h
    · set s := g ⬝ᵥ (U *ᵥ g) with hs
      have hr : (√s)⁻¹ * (√s)⁻¹ = s⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt h.le]
      have h2 := hrel ((√s)⁻¹ • g) (by rw [smul_form, hr, ← hs, inv_mul_cancel₀ h.ne'])
      rw [smul_form, hr, abs_mul, abs_of_pos (inv_pos.2 h), inv_mul_le_iff₀ h, mul_comm] at h2
      exact h2
    · rw [← h, mul_zero]
      have h1 : ∀ z : ℝ, z ^ 2 * |g ⬝ᵥ (Y *ᵥ g)| ≤ C₀ := by
        intro z
        have h2 := hconst (z • g) (by rw [smul_form, ← h, mul_zero]; exact zero_le_one)
        rwa [smul_form, ← sq, abs_mul, abs_of_nonneg (sq_nonneg z)] at h2
      refine le_of_not_gt fun hpos => ?_
      have h2 := h1 (√((C₀ + 1) / |g ⬝ᵥ (Y *ᵥ g)|))
      rw [Real.sq_sqrt (div_nonneg (by linarith) hpos.le), div_mul_cancel₀ _ hpos.ne'] at h2
      linarith
  -- the parameters
  obtain ⟨q, hq⟩ : ∃ q, q = Real.log J ^ (12 : ℝ) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = q ^ (1 / 3 : ℝ) := ⟨_, rfl⟩
  obtain ⟨hq1, hr1, hr3, hq2, hr2, hrneg, hr13, hlogr, h47⟩ := q_facts hlog hlog24 hq hr
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = √(150 / cstar * (Real.log q / Real.log J)) := ⟨_, rfl⟩
  obtain ⟨hρ0, hρh, hρ2, hρ47⟩ := rho_facts hcs hlog hloglog hκ1 hq hq1 hρ
  have hlq0 : 0 < Real.log q := Real.log_pos hq1
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = √|Cs| / r := ⟨_, rfl⟩
  have hσ0 : 0 ≤ σ := hσ ▸ div_nonneg (Real.sqrt_nonneg _) hr0.le
  have hσ2 : σ ^ 2 = |Cs| / r ^ 2 := by rw [hσ, div_pow, Real.sq_sqrt (abs_nonneg _)]
  have hσh : σ ≤ 1 / 2 := by
    rw [hσ, div_le_iff₀ hr0]
    linarith
  -- the main estimate
  have hmain : ∀ f : (cube a₀ n) → ℝ, f ⬝ᵥ (U *ᵥ f) = 1 →
      |f ⬝ᵥ (Y *ᵥ f)| ≤ e + ((3 + 3 * C₀) * ρ + K / r) := by
    intro f hf
    obtain ⟨hW2, hWw, hWg4, hWg⟩ := hminb f hf.le
    obtain ⟨w, hw⟩ : ∃ w, w = generalMinimizer (walkMatrix c (cube a₀ n)) (tauOf J) Pm f := ⟨_, rfl⟩
    rw [← hw] at hW2 hWw hWg4 hWg
    obtain ⟨w', hw'⟩ : ∃ w', w' = f - w := ⟨_, rfl⟩
    rw [← hw'] at hW2
    have hobj1 : w' ⬝ᵥ (Pm *ᵥ w') + J ^ 2 * edgeForm c w = 1 := by
      rw [← hf, hUeq, ← hw, ← hw']
    obtain ⟨A, hA1, hA2, hA3⟩ := exists_band hJ1 hlog0 hq1 w
    have hJA : J ≤ A := by
      have := Real.rpow_le_rpow_of_exponent_le hJ1 (show (1 : ℝ) ≤ 1.02 by norm_num)
      rw [Real.rpow_one] at this
      exact this.trans hA1
    have hA : 1 ≤ A := hJ1.trans hJA
    have hA0 : 0 < A := zero_lt_one.trans_le hA
    obtain ⟨w₁, hw₁⟩ : ∃ w₁, w₁ = bandLow A q w := ⟨_, rfl⟩
    obtain ⟨w₀, hw₀⟩ : ∃ w₀, w₀ = bandMid A q w := ⟨_, rfl⟩
    obtain ⟨w₂, hw₂⟩ : ∃ w₂, w₂ = bandHigh A q w := ⟨_, rfl⟩
    obtain ⟨v, hv⟩ : ∃ v, v = w₁ + w₂ := ⟨_, rfl⟩
    have hsplit : w = w₁ + w₀ + w₂ := by
      rw [hw₁, hw₀, hw₂]
      exact band_split hA0 hq1.le w
    have hvw : v = w - w₀ := by
      rw [hv, hsplit]
      abel
    have hgv : gradSq v ≤ G / J ^ 2 := by
      have h1 : gradSq w₁ ≤ gradSq w := hw₁ ▸ gradSq_band_le w _
      have h2 : gradSq w₂ ≤ gradSq w := hw₂ ▸ gradSq_band_le w _
      have h3 := gradSq_add_le w₁ w₂
      have h4 : G / J ^ 2 = 4 * (1 / cstar / J ^ 2) := by
        rw [hG]
        ring
      rw [hv, h4]
      linarith
    have hg0 : J ^ 2 * gradSq w₀ ≤ ρ ^ 2 := by
      have h1 : gradSq w₀ ≤ 150 * Real.log q / Real.log J * (1 / cstar / J ^ 2) :=
        (hw₀ ▸ hA3).trans (mul_le_mul_of_nonneg_left hWg
          (div_nonneg (mul_nonneg (by norm_num) hlq0.le) hlog0.le))
      refine (mul_le_mul_of_nonneg_left h1 (sq_nonneg J)).trans_eq ?_
      rw [hρ2]
      field_simp
    obtain ⟨f', hf'⟩ : ∃ f', f' = v + w' := ⟨_, rfl⟩
    have hff' : f = f' + w₀ := by
      rw [hf', hvw, hw']
      abel
    have hf'v : ∑ x, (f' - v) x ^ 2 ≤ 2 := by
      have e : f' - v = w' := by
        rw [hf']
        abel
      rw [e]
      exact hW2
    obtain ⟨hres0, hmean0⟩ := hbase f' v hf'v hgv
    -- the tests
    obtain ⟨ι, hι, ψ, cen, hfam⟩ := hcuts A hA (cube a₀ n)
    have hne : ∀ I : Fin 3 → Finset ℤ, ∃ x : Fin 3 → ℤ, I ∈ auxBoxes P → x ∈ productBox I ∧ x ∈ cube a₀ n := by
      intro I
      by_cases hI : I ∈ auxBoxes P
      swap
      · exact ⟨0, fun h => absurd h hI⟩
      have h := box_card_ge hP hJ0.le hI
      obtain ⟨x, hx⟩ := card_pos.1 (show 0 < (productBox I).card by
        exact_mod_cast (pow_pos hJ0 3).trans_le h)
      obtain ⟨lo, hi, -, hbx, hsub, -⟩ := box_data hP hI
      exact ⟨x, fun _ => ⟨hx, hsub (hbx ▸ hx)⟩⟩
    choose xQ hxQ using hne
    obtain ⟨u, hu⟩ : ∃ u : ι → Fin 3 → ℝ, u = fun i => evenGradMean a₀ n w₁ (realBox (cen i) (5 * A)) := ⟨_, rfl⟩
    obtain ⟨φ, hφdef⟩ : ∃ φ, φ = smoothedTriangle κ A q := ⟨_, rfl⟩
    have hθ : ∀ i, ∃ θ : ℝ, (1 - q ^ (-(1 / 3 : ℝ)) / 5) *
        ∑ p ∈ (auxBoxes P ×ˢ auxBoxes P : Finset ((Fin 3 → Finset ℤ) × (Fin 3 → Finset ℤ))), ψ i (xQ p.1) ^ 2 * (|fterm Y f' v p.1 p.2| + |mterm Pm w' p.1 p.2|) ≤
        ∑ p ∈ (auxBoxes P ×ˢ auxBoxes P : Finset ((Fin 3 → Finset ℤ) × (Fin 3 → Finset ℤ))),
          slopeMultiplier φ (ψ i) (u i) θ (xQ p.1) ^ 2 * (|fterm Y f' v p.1 p.2| + |mterm Pm w' p.1 p.2|) := fun i => by
      rw [hφdef]
      exact exists_phase hκ hA0 hq1.le (ψ i) (u i) _ (fun p : (Fin 3 → Finset ℤ) × (Fin 3 → Finset ℤ) => xQ p.1) _ fun p _ =>
        add_nonneg (abs_nonneg _) (abs_nonneg _)
    choose θ hθ using hθ
    obtain ⟨t, ht⟩ : ∃ t : ι → (Fin 3 → ℤ) → ℝ, t = fun i => slopeMultiplier φ (ψ i) (u i) (θ i) := ⟨_, rfl⟩
    obtain ⟨wt, hwt⟩ : ∃ wt : ι → (cube a₀ n) → ℝ, wt = fun i => localTrial (slopeBump φ (ψ i) (u i) (θ i)) (t i) w₂ :=
      ⟨_, rfl⟩
    obtain ⟨fi, hfi⟩ : ∃ fi : ι → (cube a₀ n) → ℝ, fi = fun i => localTest (slopeBump φ (ψ i) (u i) (θ i)) (t i) w₂ w' :=
      ⟨_, rfl⟩
    obtain ⟨tt, htt⟩ : ∃ tt : ι → (Fin 3 → Finset ℤ) → ℝ, tt = fun i I => t i (xQ I) := ⟨_, rfl⟩
    -- (14.24)
    obtain ⟨htψ0, hmult0⟩ := mult_bounds hfam hκ hKκ hBm hP hJ1 hA1 hA0 hq0 hr1 hr3 hr2 hq2 u θ xQ hxQ
    rw [← hφdef] at htψ0 hmult0
    have htψ : ∀ i x, t i x ^ 2 ≤ ψ i x ^ 2 := by
      rw [ht]
      exact htψ0
    have ht1 : ∀ x : (cube a₀ n), ∑ i, t i x.1 ^ 2 ≤ 1 := fun x =>
      (sum_le_sum fun i _ => htψ i x.1).trans (hfam.1 x.1 x.2).le
    have htt1 : ∀ I ∈ auxBoxes P, ∑ i, tt i I ^ 2 ≤ 1 := fun I hI => by
      rw [htt]
      exact ht1 ⟨xQ I, (hxQ I hI).2⟩
    have hmult : ∀ I ∈ auxBoxes P, ∀ I' ∈ auxBoxes P, ∀ x : (cube a₀ n), x.1 ∈ productBox I' →
        ∑ i, (t i x.1 - tt i I) ^ 2 ≤ 32 * Bm ^ 3 / r ^ 2 * (1 + (onorm (boff P I I') : ℝ)) ^ 2 := by
      rw [htt, ht]
      exact hmult0
    have hmultc : ∀ I ∈ auxBoxes P, ∀ I' ∈ auxBoxes P,
        ∑ i, (tt i I' - tt i I) ^ 2 ≤ 32 * Bm ^ 3 / r ^ 2 * (1 + (onorm (boff P I I') : ℝ)) ^ 2 := by
      intro I hI I' hI'
      have h := hmult I hI I' hI' ⟨xQ I', (hxQ I' hI').2⟩ (hxQ I' hI').1
      simpa only [htt] using h
    -- the phases
    have hTsum : ∑ I ∈ auxBoxes P, ∑ I' ∈ auxBoxes P, |fterm Y f' v I I'| ≤ C₀ := by
      rw [hC₀, hX]
      exact sum_abs_cellTerm_le (Z := Y) (f := f') (u := fun I => smean (productBox I) v) hP hJ1 hD0 hR0
        (abs_nonneg Cdec) hYb hres0 hmean0
    have hWsum : ∑ I ∈ auxBoxes P, ∑ I' ∈ auxBoxes P, |mterm Pm w' I I'| ≤ 128 * Cp := by
      refine (sum_abs_mass_le hP hCp0 hPb w').trans ?_
      have := mul_le_mul_of_nonneg_left hW2 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 64) hCp0)
      linarith
    have hphase := phase_sum (B := auxBoxes P) (T := fterm Y f' v) (W := mterm Pm w')
      (ψs := fun i I => ψ i (xQ I)) (ts := tt) hr0
      (fun i => by
        have h := hθ i
        rw [hr13] at h
        rw [htt, ht]
        exact h)
      (fun I hI => hfam.1 _ (hxQ I hI).2) hTsum hWsum
    rw [hC₀, hX] at hphase
    -- the local tests
    have hfiw : ∀ i, (fun x : (cube a₀ n) => fi i x) - wt i = (fun x : (cube a₀ n) => t i x.1) * w' := by
      intro i
      funext x
      rw [hfi, hwt]
      simp only [Pi.sub_apply, Pi.mul_apply, localTest, localTrial]
      ring
    have hloc' : ∀ i, |fi i ⬝ᵥ (Y *ᵥ fi i)| ≤ e * (fi i ⬝ᵥ (U *ᵥ fi i)) := by
      intro i
      have hsupp : IsSupportedInBox (J ^ (1.05 : ℝ)) (fi i) := by
        refine supported_of_cutoff hfam hJ0 hJ4 hA0 hA2 i (fi i) fun x hx h0 => hx ?_
        rw [hfi]
        simp [localTest, slopeBump, ht, slopeMultiplier, h0]
      have h := hloc (fi i) hsupp
      rwa [hform] at h
    have hsl' := hsl J hJJ₁ a₀ n hn c hc hdeg Pm hPt hPr hPlow hPup P hP f ((hform f).trans hf) A hA1 hA2 ι ψ cen
      hfam xQ (fun I hI => (hxQ I hI).1) θ
    have hmeanE : ∀ (I : Fin 3 → Finset ℤ) (g : cube a₀ n → ℝ),
        (∑ x : cube a₀ n, if x.1 ∈ productBox I then g x else 0) /
          ((Finset.univ.filter fun x : cube a₀ n => x.1 ∈ productBox I).card : ℝ) = smean (productBox I) g := by
      intro I g
      change _ = (∑ x ∈ Finset.univ.filter (fun x : cube a₀ n => x.1 ∈ productBox I), g x) / _
      rw [sum_filter]
      rfl
    have hwmin : generalMinimizer (walkMatrix c (cube a₀ n)) (tauOf J) Pm f = w := hw.symm
    have hwsub : (f - w : cube a₀ n → ℝ) = w' := hw'.symm
    have hb1 : bandLow (Λ := cube a₀ n) A q w = w₁ := hw₁.symm
    have hb2 : bandHigh (Λ := cube a₀ n) A q w = w₂ := hw₂.symm
    have hu' : ∀ i, evenGradMean a₀ n w₁ (realBox (cen i) (5 * A)) = u i := fun i => by rw [hu]
    dsimp only at hsl'
    simp only [← hq, hwmin, hwsub, hb1, hb2, hmeanE, ← hφdef, hu'] at hsl'
    have hbb : ∀ i, localTest (slopeBump φ (ψ i) (u i) (θ i)) (slopeMultiplier φ (ψ i) (u i) (θ i)) w₂ w' = fi i :=
      fun i => by rw [hfi, ht]
    have hww : ∀ i, localTrial (slopeBump φ (ψ i) (u i) (θ i)) (slopeMultiplier φ (ψ i) (u i) (θ i)) w₂ = wt i :=
      fun i => by rw [hwt, ht]
    have htm : ∀ i, slopeMultiplier φ (ψ i) (u i) (θ i) = t i := fun i => by rw [ht]
    simp only [hbb, hww] at hsl'
    simp only [htm, ← hv, ← hf'] at hsl'
    obtain ⟨hgrad, hres, hmean⟩ := slope_terms (P := P) (s := t) (tt := tt) (xQ := xQ) (Cs := Cs) (r := r) (σ := σ)
      (fun i I => by rw [htt]) hrneg hσ2 hsl'.1 hsl'.2
    -- `f'` and the discarded band
    have hf'Y := core_bound (Cs := Cs) (e := e) hcells hP hJ1 hc0 hc2 (abs_nonneg Cdec) hCp0 hBm0 hR0 hD0 hr1 hρ0.le
      hσ0 (by linarith) he0 he1 hYt hY1 hYb hPb hUle hvw hW2 hobj1 hWw hg0 hres0 hmean0
      (t := t) ht1 htt1 hmult hmultc hfiw hgrad hres hmean hloc' hphase
    rw [← hX, ← hC₀] at hf'Y
    have hw₀U : w₀ ⬝ᵥ (U *ᵥ w₀) ≤ ρ ^ 2 := by
      refine (hUle w₀ w₀).trans ?_
      rw [sub_self, Matrix.mulVec_zero, dotProduct_zero, zero_add]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) hg0
      refine sum_le_sum fun x _ => sum_le_sum fun k _ => ?_
      exact mul_le_of_le_one_left (sq_nonneg _) ((hc2 _ _).trans (by norm_num))
    have hfY := abs_form_le_discard hYt hUt hC₀0 hquad hff' hf hρ0 (by linarith) hw₀U
    have hfin : 3 * σ + 64 * Cp * (2 + 128 * Bm ^ 3) / r +
        224 * |Cdec| * (X + 128 * |Cs| + 128 * Bm ^ 3 * R) / r + (C₀ + 128 * Cp) / r = K / r := by
      rw [hK, hσ]
      ring
    linarith
  -- the relative norm
  have hk : 0 ≤ e + ((3 + 3 * C₀) * ρ + K / r) :=
    add_nonneg he0 (add_nonneg (mul_nonneg (by linarith) hρ0.le) (div_nonneg hK0 hr0.le))
  rw [hUc]
  refine (relNorm_le_of_form hYt hUt hk (abs_form_le_mul hU0 hquad hmain)).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [show Numbers.gluingIncrementExp = 0.47 from rfl]
  have h1 := mul_le_mul_of_nonneg_left hρ47 (show 0 ≤ 3 + 3 * C₀ by linarith)
  have h2 := mul_le_mul_of_nonneg_left h47 hK0
  rw [← div_eq_mul_inv] at h2
  linarith

end QD.M9Symmetric
