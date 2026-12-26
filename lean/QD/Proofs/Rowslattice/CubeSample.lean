module

public import QD.Proofs.Rowslattice.CubeDatum
public import QD.Defs.M13.Solution

/-!
# Proposition 18.2, piece (a): the observation at one mesh datum from the conclusions of the inputs at one sample

proof of Proposition 18.2. At one sample and one mesh datum `(E, z₁, z₂, up₁, up₂, f, x, y)` (`z_i` the upper
representatives at the common height `η`, the spectral parameters `signedParam up_i z_i`), the hypotheses are the conclusions
the inputs give there:
* `hL`: Lemma 18.7 (both sign cases: for equal signs `κ = 0`);
* `ha, hb, hE`: Lemma 18.3 (the resolvents at `s_b` and `G_1(E + ir⁻²)` against `G_{s_J}(E)`);
* `hC`: (15.1) for the blocks (`QD.Lib.CutBlock.cut_block`); `hB`: (15.2) between `E + ir⁻²` and `E + iη₀`;
* `hlx, hly`: the lag bounds of the boundary blocks `B_{xx}, B_{yy}` and (15.2) between `E + iη₀` and `E + i0`;
* `hd₁, hj₁, hd₂, hj₂`: (15.1) for vectors at `y` (parameter `z₁`) and at `x` (parameter `z₂`), with the adjoint identities.
The conclusion is `MeshOk` with an explicit `ε`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate ComplexOrder

namespace QD.Rowslattice

variable {M : ℕ} {Λ : Finset Site}

/-- **The observation at one mesh datum, at one sample.** -/
lemma meshOk_of_sample {h : Mat M} (g : QD.Lib.ResolventLimit.Good h) {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M}
    (hΦ : UnboundedSpectral.IsBorelCalculus (hamOp h).closure Φ)
    {H1 GE Ga Gb G1r : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH1 : H1.IsHermitian) {z₁ z₂ : ℂ} {η : ℝ}
    (hz₁ : z₁.im = η) (hz₂ : z₂.im = η) (hη : 0 < η) (up₁ up₂ : Bool) {x y : Site} (hx : x ∈ Λ) (hy : y ∈ Λ)
    {f : Site → ℂ} {F : ℝ} (hfF : ∀ w, ‖f w‖ ≤ F) (hF : 0 ≤ F) {W : Finset Site} (hW : ∀ w ∉ W, f w = 0)
    {E η₀ J r ε₀ e β δ K c c' : ℝ} {κ : ℂ} (hJ : 0 < J) (hε₀ : 0 ≤ ε₀) (hK : 0 ≤ K) (hc' : 0 ≤ c')
    (hκ : up₁ = up₂ → κ = 0)
    (hL : ∀ ψ₂ ψ₁ : Λ × Fin M → ℂ, (∀ a : Λ × Fin M, a.1 ≠ ⟨x, hx⟩ → ψ₂ a = 0) →
      (∀ a : Λ × Fin M, a.1 ≠ ⟨y, hy⟩ → ψ₁ a = 0) → rowForm J GE ψ₁ = 1 → rowForm J GE ψ₂ = 1 →
      ‖((r ^ 2)⁻¹ : ℂ) * M13.rowPair (rowVector (M13.signedRes up₂ ((H1 - z₂ • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹))
          (M13.signedRes up₁ ((H1 - z₁ • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹)) ψ₂ ψ₁) (fun p => f p.1) -
        (star ψ₂ ⬝ᵥ (((2 * Complex.I)⁻¹ • difOf up₁ up₂ Ga Gb) *ᵥ ψ₁)) * κ‖ ≤ ε₀)
    (ha : ‖block (Ga - GE) ⟨x, hx⟩ ⟨y, hy⟩‖ ≤ e ∧ ‖block (Ga - GE) ⟨y, hy⟩ ⟨x, hx⟩‖ ≤ e)
    (hb : ‖block (Gb - GE) ⟨x, hx⟩ ⟨y, hy⟩‖ ≤ e ∧ ‖block (Gb - GE) ⟨y, hy⟩ ⟨x, hx⟩‖ ≤ e)
    (hE : ‖block (GE - G1r) ⟨x, hx⟩ ⟨y, hy⟩‖ ≤ e ∧ ‖block (GE - G1r) ⟨y, hy⟩ ⟨x, hx⟩‖ ≤ e ∧
      ‖block (GE - G1r) ⟨x, hx⟩ ⟨x, hx⟩‖ ≤ e ∧ ‖block (GE - G1r) ⟨y, hy⟩ ⟨y, hy⟩‖ ≤ e)
    {Lr : Site → Site → Matrix (Fin M) (Fin M) ℂ}
    (hC : ‖block G1r ⟨x, hx⟩ ⟨y, hy⟩ - Lr x y‖ ≤ β ∧ ‖block G1r ⟨y, hy⟩ ⟨x, hx⟩ - Lr y x‖ ≤ β ∧
      ‖block G1r ⟨x, hx⟩ ⟨x, hx⟩ - Lr x x‖ ≤ β ∧ ‖block G1r ⟨y, hy⟩ ⟨y, hy⟩ - Lr y y‖ ≤ β)
    (hB : ∀ a ∈ ({x, y} : Set Site), ∀ b ∈ ({x, y} : Set Site),
      ‖Lr a b - resBlk ((E : ℂ) + (η₀ : ℂ) * Complex.I) a b h‖ ≤ δ)
    {Bxx Byy : Matrix (Fin M) (Fin M) ℂ}
    (hlx : ‖resBlk ((E : ℂ) + (η₀ : ℂ) * Complex.I) x x h - Bxx‖ ≤ δ ∧
      (matImPart Bxx - ((c : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosSemidef ∧
      (((c' : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) - matImPart Bxx).PosSemidef)
    (hly : ‖resBlk ((E : ℂ) + (η₀ : ℂ) * Complex.I) y y h - Byy‖ ≤ δ ∧
      (matImPart Byy - ((c : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosSemidef ∧
      (((c' : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) - matImPart Byy).PosSemidef)
    (hec : e + β + 2 * δ ≤ c)
    (hA₁ : ContinuousLinearMap.adjoint (Φ fun s => ((s : ℂ) - z₁)⁻¹) = Φ fun s => ((s : ℂ) - conj z₁)⁻¹)
    (hA₂ : ContinuousLinearMap.adjoint (Φ fun s => ((s : ℂ) - z₂)⁻¹) = Φ fun s => ((s : ℂ) - conj z₂)⁻¹)
    (hd₁ : ∀ ψ : Hil M, (∀ p : Site × Fin M, ψ p ≠ 0 → p.1 = y) → ‖Φ (fun s => ((s : ℂ) - z₁)⁻¹) ψ -
      extendCubeVec ((H1 - z₁ • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹ *ᵥ restrictToCube Λ ψ)‖ ≤ K * ‖ψ‖)
    (hj₁ : ∀ ψ : Hil M, (∀ p : Site × Fin M, ψ p ≠ 0 → p.1 = y) →
      ‖ContinuousLinearMap.adjoint (Φ fun s => ((s : ℂ) - z₁)⁻¹) ψ -
      extendCubeVec (((H1 - z₁ • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹)ᴴ *ᵥ restrictToCube Λ ψ)‖ ≤ K * ‖ψ‖)
    (hd₂ : ∀ ψ : Hil M, (∀ p : Site × Fin M, ψ p ≠ 0 → p.1 = x) → ‖Φ (fun s => ((s : ℂ) - z₂)⁻¹) ψ -
      extendCubeVec ((H1 - z₂ • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹ *ᵥ restrictToCube Λ ψ)‖ ≤ K * ‖ψ‖)
    (hj₂ : ∀ ψ : Hil M, (∀ p : Site × Fin M, ψ p ≠ 0 → p.1 = x) →
      ‖ContinuousLinearMap.adjoint (Φ fun s => ((s : ℂ) - z₂)⁻¹) ψ -
      extendCubeVec (((H1 - z₂ • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹)ᴴ *ᵥ restrictToCube Λ ψ)‖ ≤ K * ‖ψ‖) :
    MeshOk ((r ^ 2)⁻¹) η₀
      (ε₀ * ((c' + (e + β + 2 * δ)) + J ^ (-(1 / 10 ^ 10 : ℝ))) + |(r ^ 2)⁻¹| * (F * K * (η⁻¹ + η⁻¹ + K)) +
        ‖κ‖ * (2 * e + β + δ))
      ⟨M13.signedParam up₂ z₂, M13.signedParam up₁ z₁, E, W, f, x, y, κ⟩ h := by
  have hxm : x ∈ ({x, y} : Set Site) := Or.inl rfl
  have hym : y ∈ ({x, y} : Set Site) := Or.inr rfl
  set x' : Λ := ⟨x, hx⟩
  set y' : Λ := ⟨y, hy⟩
  have him : ∀ (up : Bool) (z : ℂ), z.im = η → (M13.signedParam up z).im ≠ 0 := by
    intro up z hz
    cases up
    · change (conj z).im ≠ 0
      rw [Complex.conj_im, hz]
      exact neg_ne_zero.2 hη.ne'
    · change z.im ≠ 0
      rw [hz]
      exact hη.ne'
  have hzi : ∀ z : ℂ, z.im = η → z.im ≠ 0 := fun z hz => by rw [hz]; exact hη.ne'
  have habs : ∀ z : ℂ, z.im = η → |z.im|⁻¹ = η⁻¹ := fun z hz => by rw [hz, abs_of_pos hη]
  -- Step 1
  have c₁ := cut_signed hA₁ up₁ hd₁ hj₁
  have c₂ := cut_signed hA₂ up₂ hd₂ hj₂
  have hcut := matOpNorm_siteBlock_comp_sub_le (Φ fun s => ((s : ℂ) - M13.signedParam up₁ z₁)⁻¹)
    (Φ fun s => ((s : ℂ) - M13.signedParam up₂ z₂)⁻¹)
    (M13.signedRes up₁ ((H1 - z₁ • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹))
    (M13.signedRes up₂ ((H1 - z₂ • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹)) hfF hF hK
    ((norm_signedRes_le hH1 (hzi z₁ hz₁) up₁).trans_eq (habs z₁ hz₁))
    ((norm_signedRes_le hH1 (hzi z₂ hz₂) up₂).trans_eq (habs z₂ hz₂)) hx hy c₁.1 c₂.2
  -- the bounds of the form `U`
  have hPx := diag_bounds x' hE.2.2.1 hC.2.2.1 (hB x hxm x hxm) hlx.1 hlx.2.1 hlx.2.2 hec
  have hPy := diag_bounds y' hE.2.2.2 hC.2.2.2 (hB y hym y hym) hly.1 hly.2.1 hly.2.2 hec
  -- the cube-level form bound
  have hX := leading_form J r _ _ GE (difOf up₁ up₂ Ga Gb) (fun p : Λ => f p.1) κ x' y' hL
  have hs : (((r ^ 2)⁻¹ : ℝ) : ℂ) = ((r : ℂ) ^ 2)⁻¹ := by push_cast; rfl
  have hj : 0 < J ^ (-(1 / 10 ^ 10 : ℝ)) := Real.rpow_pos_of_pos hJ _
  have hΛu : 0 ≤ c' + (e + β + 2 * δ) := by
    have := (norm_nonneg _).trans hE.1
    have := (norm_nonneg _).trans hC.1
    have := (norm_nonneg _).trans (hB x hxm x hxm)
    linarith
  by_cases hup : up₁ = up₂
  · have hκ0 := hκ hup
    have k := meshOk_of_cube (q := ⟨M13.signedParam up₂ z₂, M13.signedParam up₁ z₁, E, W, f, x, y, κ⟩) g hΦ
      (him up₂ z₂ hz₂) (him up₁ z₁ hz₁) hfF hW hx hy _ _ (difOf up₁ up₂ Ga Gb) GE GE (s := (r ^ 2)⁻¹) (η₀ := η₀)
      hj hΛu hε₀ hPx hPy (fun u v hu hv => by rw [hs]; exact hX u v hu hv) hcut le_rfl
    simp only [hκ0, norm_zero, zero_mul] at k ⊢
    exact k
  · have hdif := dif_bound hup x' y' ha hb ⟨hE.1, hE.2.1⟩ ⟨hC.1, hC.2.1⟩ ⟨hB x hxm y hym, hB y hym x hxm⟩
    rw [← matOpNorm_eq_norm'] at hdif
    exact meshOk_of_cube (q := ⟨M13.signedParam up₂ z₂, M13.signedParam up₁ z₁, E, W, f, x, y, κ⟩) g hΦ
      (him up₂ z₂ hz₂) (him up₁ z₁ hz₁) hfF hW hx hy _ _ (difOf up₁ up₂ Ga Gb) GE GE (s := (r ^ 2)⁻¹) (η₀ := η₀)
      hj hΛu hε₀ hPx hPy (fun u v hu hv => by rw [hs]; exact hX u v hu hv) hcut hdif

/-- **For equal signs the coefficient vanishes**: `Ψ_f = 0` at `(signedParam up z₁, signedParam up z₂)` for upper `z₁, z₂`. -/
lemma rowSolutionPair_signed_eq_zero (D : Matrix (Fin 3) (Fin 3) ℝ) (r : ℝ) {z₁ z₂ : ℂ} (h₁ : 0 < z₁.im) (h₂ : 0 < z₂.im)
    {up₁ up₂ : Bool} (hup : up₁ = up₂) (f : R3 → ℝ) (u : R3) :
    rowSolutionPair D r (M13.signedParam up₁ z₁) (M13.signedParam up₂ z₂) f u = 0 := by
  subst hup
  have hnot : ¬ IsOppositePair (M13.signedParam up₁ z₁) (M13.signedParam up₁ z₂) := by
    rw [IsOppositePair, not_lt]
    cases up₁
    · change 0 ≤ (conj z₁).im * (conj z₂).im
      rw [Complex.conj_im, Complex.conj_im, neg_mul_neg]
      positivity
    · change 0 ≤ z₁.im * z₂.im
      positivity
  rw [rowSolutionPair]
  exact ite_eq_right hnot

end QD.Rowslattice
