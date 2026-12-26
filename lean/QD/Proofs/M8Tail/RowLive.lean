module

public import QD.Proofs.M8Tail.Step1Noise
public import QD.Proofs.M8Tail.Step1Resid
public import QD.Proofs.M8Tail.WardWeight
public import QD.Proofs.M8Tail.OpTrans
public import QD.Lib.UpperUniqueHermitian

/-!
# The rates of Step 1 at a live state, in either orientation (proof of Lemma 13.9)

At a state `(t, H, H_r)` of `liveSet` (`H`, `H_r` Hermitian), with `G₁`, `G₂` the resolvent of every upper solution of `H` and
its adjoint (as `stretch_ito` gives them), and `w = Im g_r` for the reference upper solution `g_r` of `H_r` at its time:
`live_rates` gives the noise rate `∑ᵢ|(op Xᵢ' u)_x|² ≤ CR¹²υh⁶K²` (`QD.M3Noise.Stmt`), the residual bound
`|(op Z u)_x| ≤ CR^{1000}υh⁴K` (`QD.M3Residual.Stmt`) and the Ward rate `∑ₓ|(op X S)_{yx}|wₓ ≤ 2(1 - t)⁻¹w_y`
(`ward_weight_row`, `ward_weight_row_transpose`, with `ε = 2bR²` from `|g - g_r| ≤ b`), for `op = opM tr`. `live_weight`:
`(2R²)⁻¹ ≤ w ≤ R² + 1`.
-/

@[expose] public section

open scoped Matrix

namespace QD.M8Tail

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The reference weight is comparable to `1`, and close to `Im g` (`ε = 2bR²`). -/
lemma live_weight {R b : ℝ} (hR : 0 < R) (hb : b ≤ (R ^ 2)⁻¹ / 6) {g gr : Λ → ℂ}
    (hlow : ∀ x, (R ^ 2)⁻¹ ≤ (g x).im) (hup : ∀ x, (g x).im ≤ R ^ 2) (hcl : ∀ x, ‖g x - gr x‖ ≤ b) (x : Λ) :
    (R ^ 2)⁻¹ / 2 ≤ (gr x).im ∧ (gr x).im ≤ R ^ 2 + 1 ∧
      (1 - 2 * b * R ^ 2) * (gr x).im ≤ (g x).im ∧ (g x).im ≤ (1 + 2 * b * R ^ 2) * (gr x).im := by
  have hd : |(g x).im - (gr x).im| ≤ b := by
    rw [← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans (hcl x)
  rw [abs_le] at hd
  have hR2 : 0 < (R ^ 2)⁻¹ := by positivity
  have hR1 : (R ^ 2)⁻¹ ≤ 1 → b ≤ 1 := fun h => by linarith
  have hw : (R ^ 2)⁻¹ / 2 ≤ (gr x).im := by linarith [hlow x]
  have hbw : b ≤ 2 * b * R ^ 2 * (gr x).im := by
    have hb0 : 0 ≤ b := by linarith [hd.1, hd.2]
    have : 1 ≤ 2 * R ^ 2 * (gr x).im := by
      have h2 : 2 * R ^ 2 * ((R ^ 2)⁻¹ / 2) = 1 := by field_simp
      nlinarith
    nlinarith
  refine ⟨hw, ?_, by nlinarith, by nlinarith⟩
  have h6 : b ≤ 1 := by
    by_cases h : (R ^ 2)⁻¹ ≤ 6
    · linarith
    · push Not at h
      have : R ^ 2 * (R ^ 2)⁻¹ = 1 := by field_simp
      have hR2' : R ^ 2 < 1 / 6 := by
        by_contra hc
        push Not at hc
        nlinarith
      linarith [hup x, hlow x, sq_nonneg R]
  linarith [hup x]

/-- **The rates of Step 1 at a live state.** -/
theorem live_rates (hNoise : QD.M3Noise.Stmt) (hRes : QD.M3Residual.Stmt) {cstar a b : ℝ} (hc0 : 0 < cstar)
    (hc1 : cstar ≤ 1 / 12) (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) :
    ∃ C L₀ ε₂₀ : ℝ, 0 < C ∧ 2 ≤ L₀ ∧ 0 < ε₂₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∀ ε₂ : ℝ, 0 < ε₂ → ε₂ ≤ ε₂₀ →
      ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
      ∀ cd : Cond, (∀ x j, cstar ≤ cd x j) → (∀ x, cd.degree x ≤ 1 / 2) → ∀ M : ℕ, 1 ≤ M →
      ∀ z : ℂ, z.re ∈ Set.Icc a b → 0 < z.im → z.im ≤ 1 → ∀ υ : ℝ, 0 < υ → υ ≤ 1 →
      ∀ (tr b' B t₀ t₁ : ℝ) (p : LiveState Λ M),
        p ∈ liveSet (walkMatrix cd Λ) z (scStieltjes z) tr (M8.radius L) ε₂ υ b' B t₀ t₁ →
        p.2.1.IsHermitian → p.2.2.IsHermitian → 0 ≤ p.1 → p.1 < 1 → 0 ≤ tr → tr ≤ 1 →
        b' ≤ (M8.radius L ^ 2)⁻¹ / 6 →
        Real.log ((n : ℝ) + M) ≤ M8.radius L → L / 2 ≤ heightLength (1 - p.1) z.im →
        ∀ (G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ),
          (∀ g, IsUpperSolution p.2.1 (walkMatrix cd Λ) p.1 z g →
            G₁ = shiftedResolvent p.2.1 (walkMatrix cd Λ) p.1 z g ∧
            G₂ = (shiftedResolvent p.2.1 (walkMatrix cd Λ) p.1 z g)ᴴ) →
        ∀ gr : Λ → ℂ, IsUpperSolution p.2.2 (walkMatrix cd Λ) tr z gr → ∀ op : Bool,
        (∀ (u : Λ → ℂ) (Ku : ℝ), 0 < Ku → (∀ x, ‖u x‖ ≤ Ku) → ∀ x : Λ,
          ∑ ι, ‖(opM op (pairNoise (walkMatrix cd Λ) p.1 G₁ G₂ ι) *ᵥ u) x‖ ^ 2 ≤
              C * M8.radius L ^ 12 * υ * heightLength (1 - p.1) z.im ^ 6 * Ku ^ 2 ∧
            ‖(opM op (M3.residualDrift (walkMatrix cd Λ) p.1 G₁ G₂ Finset.univ) *ᵥ u) x‖ ≤
              C * M8.radius L ^ 1000 * υ * heightLength (1 - p.1) z.im ^ 4 * Ku) ∧
        ∀ y, ∑ x, ‖(opM op (twoRes G₁ G₂) * cplx (walkMatrix cd Λ)) y x‖ * (gr x).im ≤
          2 / (1 - p.1) * (gr y).im := by
  obtain ⟨Cn, Ln, hCn, hLn, hnoise⟩ := live_noise_rate hNoise hc0 hc1 ha hab hb
  obtain ⟨Cr, Lr, ε₂₀, hCr, hLr, hε, hresid⟩ := live_resid_rate hRes hc0 hc1 ha hab hb
  refine ⟨max Cn Cr, max Ln Lr, ε₂₀, lt_max_of_lt_left hCn, le_max_of_le_left hLn, hε, ?_⟩
  intro L hL ε₂ hε2 hε2' n Λ hΛ cd hcl hcd M hM z hz hz0 hz1 υ hυ hυ1 tr b' B t₀ t₁ p hp hH hHr hp0 hp1 htr0 htr1
    hb' hlog hLh G₁ G₂ hG gr hgr op
  obtain ⟨⟨_, hpt⟩, g, G, J, K, gr', Gr, hlive⟩ := hp
  rw [frozenLen_eq hpt] at hlive
  have hcf : ∀ x j, 0 ≤ cd x j := fun x j => hc0.le.trans (hcl x j)
  have hM0 : 0 < M := hM
  obtain ⟨eG, -, -, -, hup, hupr, -⟩ := hlive.spec hz0
  subst eG
  obtain ⟨e1, e2⟩ := hG g hup
  subst e1 e2
  have egr : gr' = gr := QD.Lib.UpperUniqueHermitian.upperSolution_unique hM0 hHr hcf hcd htr0 htr1 hupr hgr
  subst egr
  have hL2 : 2 ≤ L := le_trans (le_max_of_le_left hLn) hL
  have hR : 0 < M8.radius L := Real.rpow_pos_of_pos (by linarith) _
  have hh : 0 ≤ heightLength (1 - p.1) z.im := Real.rpow_nonneg (by linarith) _
  refine ⟨fun u Ku hK hu x => ⟨?_, ?_⟩, fun y => ?_⟩
  · have h := hnoise L (le_trans (le_max_left _ _) hL) n Λ hΛ cd hcl hcd M hM p.2.1 p.2.2 hH p.1 hp0 hp1.le z hz hz0
      hz1 υ hυ hυ1 _ tr ε₂ b' B _ g gr' _ Gr J K hlive hlog hLh rfl u Ku hK hu x
    have hC : Cn * M8.radius L ^ 12 * υ * heightLength (1 - p.1) z.im ^ 6 * Ku ^ 2 ≤
        max Cn Cr * M8.radius L ^ 12 * υ * heightLength (1 - p.1) z.im ^ 6 * Ku ^ 2 := by
      gcongr
      exact le_max_left _ _
    cases op
    · exact h.1.trans hC
    · exact h.2.trans hC
  · have h := hresid L (le_trans (le_max_right _ _) hL) ε₂ hε2 hε2' n Λ hΛ cd hcl hcd M hM p.2.1 p.2.2 hH p.1 hp0
      hp1.le z hz hz0 hz1 υ hυ hυ1 tr b' B _ g gr' _ Gr J K hlive hlog hLh rfl u Ku hK.le hu x
    have hC : Cr * M8.radius L ^ 1000 * υ * heightLength (1 - p.1) z.im ^ 4 * Ku ≤
        max Cn Cr * M8.radius L ^ 1000 * υ * heightLength (1 - p.1) z.im ^ 4 * Ku := by
      gcongr
      exact le_max_right _ _
    cases op
    · exact h.1.trans hC
    · exact h.2.trans hC
  · have hS := QD.Lib.Walk.walkMatrix_nonneg hcf hcd (Λ := Λ)
    have hw := live_weight hR hb' hlive.imLow hlive.imUp hlive.close
    have hε0 : 0 ≤ 2 * b' * M8.radius L ^ 2 := by
      have := (hw y).1
      have hb0 : 0 ≤ b' := le_trans (norm_nonneg _) (hlive.close y)
      positivity
    have hε3 : 2 * b' * M8.radius L ^ 2 ≤ 1 / 3 := by
      have : 2 * b' * M8.radius L ^ 2 ≤ 2 * ((M8.radius L ^ 2)⁻¹ / 6) * M8.radius L ^ 2 := by gcongr
      refine this.trans_eq ?_
      field_simp
      norm_num
    cases op
    · exact ward_weight_row hM0 hH hS hp0 hp1 hup hε0 hε3 (fun x => (hw x).2.2.1) (fun x => (hw x).2.2.2) y
    · exact ward_weight_row_transpose hM0 hH hS hp0 hp1 hup hε0 hε3 (fun x => (hw x).2.2.1) (fun x => (hw x).2.2.2) y

end QD.M8Tail
