module

public import QD.Statements.M8.M8XjumpClaim
public import QD.Statements.M8.M8Jump
public import QD.Lib.Approx
public import QD.Lib.HeightLength
public import QD.Lib.M8Lengths
public import QD.Lib.M8Shared
public import QD.Lib.MatImPart
public import QD.Lib.OrbDisplaceZero
public import QD.Lib.OrbitalNorms
public import QD.Lib.OrdersUpTo
public import QD.Lib.Schur
public import QD.Lib.ShiftedArg
public import QD.Lib.SiteRows
public import QD.Lib.SiteTrace
public import QD.Lib.BlockNorm
public import QD.Lib.UpperUniqueHermitian
public import QD.Lib.WardIdentity
public import QD.Lib.Walk
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Proof of the claim (13.18)

§13.3: "the preceding row and column calculation". The change (and the derivative) `∂G` of the
resolvent has small site rows and columns (Lemma 13.7 at order zero). The rows and columns of the resolvent itself are bounded,
crudely, by the Ward identity: the height `Im z + τ (S Im g)ₓ` is at least `ℓ_in⁻¹ h_j⁻²`, since `Im g` is close to `Im g_{s₀}`
(clause (i) of the stopping rule), which is at least `R⁻¹` (initial estimate). The row sums of `𝒳` then follow by
Cauchy-Schwarz in the normalized traces, and the operator norm by the Schur test.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder
open Filter QD.Lib.OrbDisplaceZero QD.Lib.SiteRows

namespace QD.M8XjumpClaim

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-! ### The Ward bound -/

/-- If `Im G = X diag(d) X^*` with `d ≥ δ ≥ 0`, then `δ ‖P X‖² ≤ ‖P G P‖` for Hermitian `P`. -/
private lemma ward_bound {n : Type*} [Fintype n] [DecidableEq n] {G X P D : Matrix n n ℂ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hD : (D - (δ : ℂ) • 1).PosSemidef) (hG : matImPart G = X * D * Xᴴ) (hP : Pᴴ = P) :
    δ * ‖P * X‖ ^ 2 ≤ ‖P * G * P‖ := by
  have h1 : (matImPart G - (δ : ℂ) • (X * Xᴴ)).PosSemidef := by
    have h := hD.mul_mul_conjTranspose_same X
    rwa [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ← hG] at h
  have h2 := h1.mul_mul_conjTranspose_same P
  have e1 : P * matImPart G * P = matImPart (P * G * P) := by
    simp only [matImPart, Matrix.conjTranspose_mul, hP, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.mul_assoc]
  have e2 : P * (X * Xᴴ) * P = (P * X) * (P * X)ᴴ := by
    rw [Matrix.conjTranspose_mul, hP]
    simp only [Matrix.mul_assoc]
  rw [hP, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, e1, e2] at h2
  have h0 : 0 ≤ (δ : ℂ) • ((P * X) * (P * X)ᴴ) :=
    Matrix.nonneg_iff_posSemidef.2 ((Matrix.posSemidef_self_mul_conjTranspose _).smul (Complex.zero_le_real.2 hδ))
  have hle : (δ : ℂ) • ((P * X) * (P * X)ᴴ) ≤ matImPart (P * G * P) := Matrix.le_iff.2 h2
  have h3 := CStarAlgebra.norm_le_norm_of_le_of_nonneg hle h0
  have h4 : ‖(P * X) * (P * X)ᴴ‖ = ‖P * X‖ ^ 2 := by
    have h := Matrix.l2_opNorm_conjTranspose_mul_self (P * X)ᴴ
    rwa [Matrix.conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose, ← sq] at h
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hδ, h4] at h3
  exact h3.trans (QD.Lib.MatImPart.norm_matImPart_le _)

/-- The two Ward bounds for a shifted resolvent with heights at least `δ`. -/
private lemma resolvent_bound {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) {S : Matrix Λ Λ ℝ} {t : ℝ}
    {z : ℂ} {g : Λ → ℂ} (hg : IsUpperSolution H S t z g) {δ : ℝ} (hδ : 0 ≤ δ)
    (hw : ∀ x, δ ≤ z.im + (1 - t) * (S *ᵥ fun y => (g y).im) x) {P : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hP : Pᴴ = P) :
    δ * ‖P * shiftedResolvent H S t z g‖ ^ 2 ≤ ‖P * shiftedResolvent H S t z g * P‖ ∧
      δ * ‖shiftedResolvent H S t z g * P‖ ^ 2 ≤ ‖P * shiftedResolvent H S t z g * P‖ := by
  set w : Λ → ℝ := fun x => z.im + (1 - t) * (S *ᵥ fun y => (g y).im) x with hwdef
  have hward := QD.Lib.ward_matrix (shiftedArg H S t z g) w hg.2.1.1 (QD.Lib.ShiftedArg.arg_sub_conj H hH S t z g)
  change matImPart (shiftedResolvent H S t z g) = _ ∧ matImPart (shiftedResolvent H S t z g) = _ at hward
  change _ ∧ _ at hward
  have hD : (orbDiag (fun x => ((w x : ℝ) : ℂ)) - (δ : ℂ) • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)).PosSemidef := by
    have e : orbDiag (fun x => ((w x : ℝ) : ℂ)) - (δ : ℂ) • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) =
        Matrix.diagonal fun p => ((w p.1 - δ : ℝ) : ℂ) := by
      rw [orbDiag, Matrix.smul_one_eq_diagonal, Matrix.diagonal_sub]
      push_cast
      rfl
    rw [e]
    exact Matrix.PosSemidef.diagonal fun p => Complex.zero_le_real.2 (sub_nonneg.2 (hw p.1))
  set G := shiftedResolvent H S t z g with hG
  have hinv : (shiftedArg H S t z g)⁻¹ = G := rfl
  rw [hinv] at hward
  refine ⟨ward_bound hδ hD hward.2 hP, ?_⟩
  have h := ward_bound (X := Gᴴ) hδ hD (by rw [Matrix.conjTranspose_conjTranspose]; exact hward.1) hP
  have e : ‖P * Gᴴ‖ = ‖G * P‖ := by
    rw [← Matrix.l2_opNorm_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hP]
  rwa [e] at h

/-! ### Site rows and columns -/

/-- All site rows and columns of an orbital matrix have norm at most `c`. -/
private def SiteBound (c : ℝ) (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  ∀ x : Λ, ‖siteProj M x * Z‖ ≤ c ∧ ‖Z * siteProj M x‖ ≤ c

private lemma SiteBound.conj {c : ℝ} {Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (h : SiteBound c Z) : SiteBound c Zᴴ := by
  intro x
  have hP := QD.Lib.M8Shared.conjTranspose_siteProj (M := M) x
  have e1 : ‖siteProj M x * Zᴴ‖ = ‖Z * siteProj M x‖ := by
    rw [← Matrix.l2_opNorm_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hP]
  have e2 : ‖Zᴴ * siteProj M x‖ = ‖siteProj M x * Z‖ := by
    rw [← Matrix.l2_opNorm_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hP]
  exact ⟨e1.trans_le (h x).2, e2.trans_le (h x).1⟩

private lemma SiteBound.add {c d : ℝ} {Y Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hY : SiteBound c Y)
    (hZ : SiteBound d Z) : SiteBound (c + d) (Y + Z) := by
  intro x
  rw [Matrix.mul_add, Matrix.add_mul]
  exact ⟨(norm_add_le _ _).trans (add_le_add (hY x).1 (hZ x).1),
    (norm_add_le _ _).trans (add_le_add (hY x).2 (hZ x).2)⟩

private lemma SiteBound.mono {c d : ℝ} {Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (h : SiteBound c Z) (hcd : c ≤ d) :
    SiteBound d Z :=
  fun x => ⟨(h x).1.trans hcd, (h x).2.trans hcd⟩

/-- The three norms of `𝒳(A₁, B₁) + 𝒳(A₂, B₂)` from the site bounds of the factors. -/
private lemma three_norms [Nonempty Λ] (hM : 0 < M) {a b c d ρ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) {A₁ B₁ A₂ B₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (h1 : SiteBound a A₁) (h2 : SiteBound b B₁)
    (h3 : SiteBound c A₂) (h4 : SiteBound d B₂) (hρ : a * b + c * d ≤ ρ) :
    normOneOne (twoRes A₁ B₁ + twoRes A₂ B₂) ≤ ρ ∧ normInfInf (twoRes A₁ B₁ + twoRes A₂ B₂) ≤ ρ ∧
      matOpNorm (twoRes A₁ B₁ + twoRes A₂ B₂) ≤ ρ := by
  have hsum : ∀ (Y Y' : Matrix Λ Λ ℂ) (x : Λ), ∑ y, ‖(Y + Y') x y‖ ≤ (∑ y, ‖Y x y‖) + ∑ y, ‖Y' x y‖ := by
    intro Y Y' x
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun y _ => norm_add_le _ _
  have hrow : ∀ x, ∑ y, ‖(twoRes A₁ B₁ + twoRes A₂ B₂) x y‖ ≤ ρ := by
    intro x
    refine (hsum _ _ x).trans (le_trans (add_le_add ?_ ?_) hρ)
    · exact (sum_norm_twoRes_le hM _ _ x).trans (mul_le_mul (h1 x).1 (h2 x).2 (norm_nonneg _) ha)
    · exact (sum_norm_twoRes_le hM _ _ x).trans (mul_le_mul (h3 x).1 (h4 x).2 (norm_nonneg _) hc)
  have hcol : ∀ y, ∑ x, ‖(twoRes A₁ B₁ + twoRes A₂ B₂) x y‖ ≤ ρ := by
    intro y
    have e : ∀ x, (twoRes A₁ B₁ + twoRes A₂ B₂) x y = (twoRes B₁ A₁ + twoRes B₂ A₂) y x := by
      intro x
      rw [Matrix.add_apply, Matrix.add_apply, QD.Lib.twoRes_swap A₁ B₁, QD.Lib.twoRes_swap A₂ B₂]
      rfl
    simp only [e]
    refine (hsum _ _ y).trans (le_trans (add_le_add ?_ ?_) hρ)
    · exact (sum_norm_twoRes_le hM _ _ y).trans
        ((mul_le_mul (h2 y).1 (h1 y).2 (norm_nonneg _) hb).trans_eq (mul_comm _ _))
    · exact (sum_norm_twoRes_le hM _ _ y).trans
        ((mul_le_mul (h4 y).1 (h3 y).2 (norm_nonneg _) hd).trans_eq (mul_comm _ _))
  have hρ0 : 0 ≤ ρ := le_trans (add_nonneg (mul_nonneg ha hb) (mul_nonneg hc hd)) hρ
  exact ⟨Finset.sup'_le _ _ fun y _ => hcol y, Finset.sup'_le _ _ fun x _ => hrow x,
    QD.Lib.Schur.norm_le_of_row_col_sum _ hρ0 hrow hcol⟩

/-! ### The derivative of `𝒳` -/

private lemma hasDerivAt_twoRes_entries {A B : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {A' B' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {x : ℝ} (hA : ∀ p q, HasDerivAt (fun ε => A ε p q) (A' p q) x)
    (hB : ∀ p q, HasDerivAt (fun ε => B ε p q) (B' p q) x) :
    HasDerivAt (fun ε => Matrix.of.symm (twoRes (A ε) (B ε)))
      (Matrix.of.symm (twoRes A' (B x) + twoRes (A x) B')) x := by
  refine hasDerivAt_pi.2 fun u => hasDerivAt_pi.2 fun v => ?_
  have h : HasDerivAt (fun ε => (M : ℂ)⁻¹ * ∑ a : Fin M, ∑ b : Fin M, A ε (u, a) (v, b) * B ε (v, b) (u, a))
      ((M : ℂ)⁻¹ * ∑ a : Fin M, ∑ b : Fin M,
        (A' (u, a) (v, b) * B x (v, b) (u, a) + A x (u, a) (v, b) * B' (v, b) (u, a))) x :=
    (HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ => (hA _ _).mul (hB _ _)).const_mul _
  refine h.congr_deriv ?_
  change _ = twoRes A' (B x) u v + twoRes (A x) B' u v
  simp only [twoRes, Finset.sum_add_distrib, mul_add]

/-! ### The claim -/

theorem proof : QD.M8Jump.Stmt → QD.M8XjumpClaim.Stmt := by
  intro jump cstar hc0 hc12 a b ha hab hb Cpr hCpr c₁ C₁ hc₁ hc₁2 hC₁
  obtain ⟨μmax, hμmax, hμmax', J⟩ := jump cstar hc0 hc12 a b ha hab hb Cpr hCpr c₁ C₁ hc₁ hc₁2 hC₁
  refine ⟨μmax, hμmax, hμmax', fun μ hμ hμm => ?_⟩
  obtain ⟨μ₀max, hμ₀, hμ₀', J⟩ := J μ hμ hμm
  refine ⟨μ₀max, hμ₀, hμ₀', fun μ₀ h0 h0m => ?_⟩
  intro b₁ b₂ hb1 hb2 Cvol hCvol qpol hqpol
  obtain ⟨qs, J⟩ := J μ₀ h0 h0m b₁ b₂ hb1 hb2 Cvol hCvol qpol hqpol
  refine ⟨qs, fun qStar hqs qin cbox hcbox Cgrid hCgrid => ?_⟩
  obtain ⟨M1, J⟩ := J qStar hqs qin cbox hcbox Cgrid hCgrid
  have hev : ∀ᶠ L : ℝ in atTop, 1000 ≤ L ∧ 2 ≤ L ^ (9 / 1000 : ℝ) :=
    (eventually_ge_atTop (1000 : ℝ)).and ((tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop 2)
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.1 hev
  have hexp : (0 : ℝ) < 9 / 10 * (10 : ℝ) ^ (-9 : ℤ) := by positivity
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
    (((tendsto_rpow_atTop hexp).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop L₁ |>.and (eventually_ge_atTop 1))
  refine ⟨max M1 N₀, fun M hM Θ ℓ hset hcell E hE Λ _ hcube Λobs hobs hcubeobs cf hcf hdeg 𝒢 h𝒢 hord => ?_⟩
  rw [max_le_iff] at hM
  obtain ⟨hMJ, hMN⟩ := hM
  intro S 𝒬 ℓin s₀ sFin jfin H₀ hH₀ hr₀ hinit g₀ hg₀ t htc ht0 ht1 qm H hH hstop G gs hGs hT γ hj Y' hY' hrange N B
    assign xQ hbox Ψhat part Yt z Hu Ysub j hjle u hu0 hu1
  have hJ := J M hMJ Θ ℓ hset hcell E hE Λ hcube Λobs hobs hcubeobs cf hcf hdeg 𝒢 h𝒢 hord H₀ hH₀ hr₀ hinit g₀ hg₀ t
    htc ht0 ht1 H hH hstop G gs hGs Y' hY' hrange N B assign xQ hbox j hjle u hu0 hu1
  obtain ⟨hML, hM1⟩ := hN₀ M (by exact_mod_cast hMN)
  have hM0 : 0 < M := hM1
  obtain ⟨hlow, hLℓ, hℓ1⟩ := QD.Lib.M8Lengths.ellIn_bounds hM1 hset
  obtain ⟨h1000, h2L⟩ := hL₁ ℓin (le_trans hML hlow)
  have hL0 : 0 < ℓin := by linarith
  have hL1 : 1 ≤ ℓin := by linarith
  have hℓ0 : 0 < ℓ := by linarith
  have hcf0 : ∀ x i, 0 ≤ cf x i := fun x i => hc0.le.trans (hcf x i)
  -- the times
  have hLm : ℓin ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)
  have hℓm : 0 < ℓ ^ (-2 : ℝ) := Real.rpow_pos_of_pos hℓ0 _
  have hs₀ : s₀ = 1 - ℓin ^ (-2 : ℝ) := rfl
  have hsFin : sFin = 1 - ℓ ^ (-2 : ℝ) := rfl
  have ht00 : 0 ≤ t := by linarith
  have ht11 : t ≤ 1 := by linarith
  have hτ0 : 0 ≤ 1 - t := by linarith
  have hs00 : 0 ≤ s₀ := by linarith
  have hs01 : s₀ ≤ 1 := by
    have := Real.rpow_pos_of_pos hL0 (-2 : ℝ)
    linarith
  -- the parameter `z_j`
  have hη0 : 0 < M8.eta ℓ j := mul_pos (by positivity) hℓm
  have hzim : (M8.param E ℓ j).im = M8.eta ℓ j := by simp [M8.param]
  have hsum0 : 0 < 1 - t + M8.eta ℓ j := add_pos_of_nonneg_of_pos hτ0 hη0
  have hh0 : 0 < hj j := Real.rpow_pos_of_pos hsum0 _
  have hhsq : hj j ^ 2 * (1 - t + M8.eta ℓ j) = 1 := by
    have h : hj j ^ 2 = (1 - t + M8.eta ℓ j)⁻¹ := QD.Lib.HeightLength.heightLength_sq hsum0
    rw [h, inv_mul_cancel₀ hsum0.ne']
  -- powers of `ℓ_in`
  have hinv : ℓin⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL1
  have hκ : ℓin⁻¹ ≤ ℓin ^ (-(1 / 1000) : ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hgap : ℓin ^ (-0.01 : ℝ) + ℓin⁻¹ ≤ ℓin ^ (-(1 / 1000) : ℝ) := by
    have e1 : ℓin ^ (-(1 / 1000) : ℝ) = ℓin ^ (-0.01 : ℝ) * ℓin ^ (9 / 1000 : ℝ) := by
      rw [← Real.rpow_add hL0]
      norm_num
    have e2 : ℓin⁻¹ ≤ ℓin ^ (-0.01 : ℝ) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    have h3 := mul_le_mul_of_nonneg_left h2L (Real.rpow_nonneg hL0.le (-0.01 : ℝ))
    linarith
  have hε1 : ℓin ^ (-0.01 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)
  have hRinv : ℓin ^ (-(1 / 1000) : ℝ) ≤ (M8.radius ℓin)⁻¹ := by
    rw [M8.radius, ← Real.rpow_neg hL0.le]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  -- the initial data
  obtain ⟨g', hg', hcl⟩ := hinit.2 j hjle
  obtain rfl : g' = g₀ j := QD.Lib.UpperUniqueHermitian.upperSolution_unique hM0 hH₀ hcf0 hdeg hs00 hs01 hg' (hg₀ j hjle)
  obtain ⟨hcrude, -⟩ := hcl
  set G₀ := shiftedResolvent H₀ S s₀ (M8.param E ℓ j) (g₀ j) with hG₀
  have hentry : ∀ (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : Λ → ℂ),
      (∀ x, g x = siteTrace Z x) → ∀ x, ∀ c : ℝ, (∀ a : Fin M, c ≤ (Z (x, a) (x, a)).im) → c ≤ (g x).im := by
    intro Z g hg x c hc
    have e : (g x).im = (M : ℝ)⁻¹ * ∑ a, (Z (x, a) (x, a)).im := by
      rw [hg x, siteTrace, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.im_ofReal_mul, Complex.im_sum]
    rw [e, le_inv_mul_iff₀ (by exact_mod_cast hM0)]
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun a _ => hc a)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hdiag₀ : ∀ (x : Λ) (a : Fin M), ℓin ^ (-(1 / 1000) : ℝ) ≤ (G₀ (x, a) (x, a)).im := by
    intro x a
    have h := (hcrude.2.1 x).1.diag_nonneg (i := a)
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      QD.Lib.matImPart_diag, ← Complex.ofReal_sub, Complex.zero_le_real, sub_nonneg] at h
    exact hRinv.trans h
  have hSg : ∀ (g : Λ → ℂ), (∀ x, ℓin⁻¹ ≤ (g x).im) → ∀ x, ℓin⁻¹ ≤ (S *ᵥ fun y => (g y).im) x := by
    intro g hg x
    have h1 : ∑ y, S x y = 1 := QD.Lib.Walk.walkMatrix_row_sum x
    have h2 : ∑ y, S x y * ℓin⁻¹ ≤ ∑ y, S x y * (g y).im := Finset.sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left (hg y) (QD.Lib.Walk.walkMatrix_nonneg hcf0 hdeg x y)
    rwa [← Finset.sum_mul, h1, one_mul] at h2
  have hG₀n : ‖G₀‖ ≤ ℓin ^ 3 := by
    have him₀ : ∀ x, ℓin⁻¹ ≤ (g₀ j x).im := fun x =>
      hκ.trans (hentry G₀ (g₀ j) (hg₀ j hjle).2.1.2 x _ (hdiag₀ x))
    have hw : ∀ x, (ℓin ^ 3)⁻¹ ≤ (M8.param E ℓ j).im + (1 - s₀) * (S *ᵥ fun y => (g₀ j y).im) x := by
      intro x
      have h1 : 1 - s₀ = (ℓin ^ 2)⁻¹ := by
        rw [hs₀, sub_sub_cancel, Real.rpow_neg hL0.le, Real.rpow_two]
      have h2 := mul_le_mul_of_nonneg_left (hSg _ him₀ x) (inv_nonneg.2 (sq_nonneg ℓin))
      have h3 : (ℓin ^ 2)⁻¹ * ℓin⁻¹ = (ℓin ^ 3)⁻¹ := by
        rw [← mul_inv, ← pow_succ]
      rw [h1, hzim]
      linarith
    have h := (resolvent_bound hH₀ (hg₀ j hjle) (inv_nonneg.2 (pow_nonneg hL0.le 3)) hw
      (P := 1) Matrix.conjTranspose_one).1
    rw [Matrix.one_mul, Matrix.mul_one, ← hG₀, inv_mul_le_iff₀ (pow_pos hL0 3), sq] at h
    rcases (norm_nonneg G₀).eq_or_lt with h0 | h0
    · rw [← h0]
      positivity
    · exact le_of_mul_le_mul_right h h0
  -- the data at `t`
  obtain ⟨hup, hGj⟩ := hGs j hjle
  obtain ⟨g'', hg'', hst⟩ := hstop j hjle
  obtain rfl : g'' = gs j := QD.Lib.UpperUniqueHermitian.upperSolution_unique hM0 hH hcf0 hdeg ht00 ht11 hg'' hup
  have hclose : ∀ x y : Λ, ‖block (G j - G₀) x y‖ < ℓin ^ (-0.01 : ℝ) := by
    rw [hGj]
    exact hst.2.2.1
  have hblock : ∀ x : Λ, ‖block (G j) x x‖ ≤ 2 * ℓin ^ 3 := by
    intro x
    have e : block (G j) x x = block (G j - G₀) x x + block G₀ x x := by
      ext p q
      simp [block]
    have h1 : ‖block G₀ x x‖ ≤ ℓin ^ 3 := (QD.Lib.norm_block_le _ _ _).trans hG₀n
    have h2 : (1 : ℝ) ≤ ℓin ^ 3 := one_le_pow₀ hL1
    have h3 := norm_add_le (block (G j - G₀) x x) (block G₀ x x)
    rw [← e] at h3
    linarith [hclose x x]
  have himG : ∀ x, ℓin⁻¹ ≤ (gs j x).im := by
    intro x
    refine hentry (G j) (gs j) (fun y => by rw [hGj]; exact hup.2.1.2 y) x _ fun a => ?_
    have h1 : |((G j - G₀) (x, a) (x, a)).im| ≤ ℓin ^ (-0.01 : ℝ) :=
      (Complex.abs_im_le_norm _).trans
        ((QD.Lib.Walk.norm_entry_le_norm (block (G j - G₀) x x) a a).trans (hclose x x).le)
    rw [Matrix.sub_apply, Complex.sub_im] at h1
    have h2 := (abs_le.1 h1).1
    have h3 := hdiag₀ x a
    linarith
  have hGsite : SiteBound (ℓin ^ 3 * hj j) (G j) := by
    intro x
    have hw : ∀ y, ℓin⁻¹ * (1 - t + M8.eta ℓ j) ≤
        (M8.param E ℓ j).im + (1 - t) * (S *ᵥ fun w => (gs j w).im) y := by
      intro y
      have h1 := mul_le_mul_of_nonneg_left (hSg _ himG y) hτ0
      have h2 := mul_le_of_le_one_left hη0.le hinv
      rw [hzim]
      linarith
    have h := resolvent_bound hH hup (mul_nonneg (inv_nonneg.2 hL0.le) hsum0.le) hw
      (QD.Lib.M8Shared.conjTranspose_siteProj (M := M) x)
    rw [← hGj] at h
    have hPGP : ‖siteProj M x * G j * siteProj M x‖ ≤ 2 * ℓin ^ 3 :=
      (norm_siteProj_compress_le x _).trans (hblock x)
    have hfin : ∀ X : ℝ, 0 ≤ X → ℓin⁻¹ * (1 - t + M8.eta ℓ j) * X ^ 2 ≤ 2 * ℓin ^ 3 → X ≤ ℓin ^ 3 * hj j := by
      intro X hX hXle
      refine le_of_sq_le_sq ?_ (mul_nonneg (pow_nonneg hL0.le 3) hh0.le)
      have h1 := mul_le_mul_of_nonneg_left hXle (mul_nonneg hL0.le (sq_nonneg (hj j)))
      have e1 : ℓin * hj j ^ 2 * (ℓin⁻¹ * (1 - t + M8.eta ℓ j) * X ^ 2) = X ^ 2 := by
        have h2 : ℓin * ℓin⁻¹ = 1 := mul_inv_cancel₀ hL0.ne'
        linear_combination (hj j ^ 2 * (1 - t + M8.eta ℓ j) * X ^ 2) * h2 + X ^ 2 * hhsq
      have h3 : 2 * ℓin ^ 4 ≤ ℓin ^ 6 := by
        have h4 : (2 : ℝ) ≤ ℓin ^ 2 := by
          have := le_self_pow₀ hL1 (two_ne_zero)
          linarith
        have := mul_le_mul_of_nonneg_right h4 (pow_nonneg hL0.le 4)
        linear_combination this
      have h5 := mul_le_mul_of_nonneg_right h3 (sq_nonneg (hj j))
      rw [e1] at h1
      linear_combination h1 + h5
    exact ⟨hfin _ (norm_nonneg _) (h.1.trans hPGP), hfin _ (norm_nonneg _) (h.2.trans hPGP)⟩
  -- the change of the resolvent
  have hγ0 : γ 0 = 1 := by simp [γ, M3.jumpDenominators]
  have h0mem : (0 : Fin 3 → ℕ) ∈ M8.ordersUpTo (qm - 3) :=
    QD.Lib.OrdersUpTo.mem_ordersUpTo.2 (le_of_eq_of_le Finset.sum_const_zero (Nat.zero_le _))
  have hsmall : ∀ dG : Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
      (∀ x : Λ, matOpNorm (siteProj M x * orbDisplaceNorm γ 0 dG) + matOpNorm (orbDisplaceNorm γ 0 dG * siteProj M x) ≤
        ℓin ^ (-1000 : ℝ) * hj j) → SiteBound (ℓin ^ (-1000 : ℝ) * hj j) dG := by
    intro dG h x
    have h1 := h x
    rw [orbDisplaceNorm_zero hγ0] at h1
    change ‖siteProj M x * dG‖ + ‖dG * siteProj M x‖ ≤ _ at h1
    have := norm_nonneg (siteProj M x * dG)
    have := norm_nonneg (dG * siteProj M x)
    constructor <;> linarith
  have he0 : 0 ≤ ℓin ^ (-1000 : ℝ) * hj j := mul_nonneg (Real.rpow_nonneg hL0.le _) hh0.le
  have hK0 : 0 ≤ ℓin ^ 3 * hj j := mul_nonneg (pow_nonneg hL0.le 3) hh0.le
  have heK : ℓin ^ (-1000 : ℝ) * hj j ≤ ℓin ^ 3 * hj j := by
    refine mul_le_mul_of_nonneg_right ?_ hh0.le
    rw [← Real.rpow_natCast ℓin 3]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hnum : 4 * (ℓin ^ (-1000 : ℝ) * hj j) * (ℓin ^ 3 * hj j) ≤ ℓin ^ (-900 : ℝ) * hj j ^ 2 := by
    have h1 : 4 * (ℓin ^ (-1000 : ℝ) * ℓin ^ 3) ≤ ℓin ^ (-900 : ℝ) := by
      have h2 : ℓin ^ (-900 : ℝ) = ℓin ^ (-1000 : ℝ) * ℓin ^ 3 * ℓin ^ 97 := by
        rw [← Real.rpow_natCast ℓin 3, ← Real.rpow_natCast ℓin 97, ← Real.rpow_add hL0, ← Real.rpow_add hL0]
        norm_num
      have h3 : (4 : ℝ) ≤ ℓin ^ 97 := by
        have := le_self_pow₀ hL1 (show (97 : ℕ) ≠ 0 by norm_num)
        linarith
      rw [h2, mul_comm (4 : ℝ)]
      exact mul_le_mul_of_nonneg_left h3 (mul_nonneg (Real.rpow_nonneg hL0.le _) (pow_nonneg hL0.le 3))
    have h4 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (hj j))
    linear_combination h4
  have hchange : ∀ gu : Λ → ℂ, IsUpperSolution (Hu u) S t (z j) gu →
      SiteBound (ℓin ^ (-1000 : ℝ) * hj j) (shiftedResolvent (Hu u) S t (z j) gu - G j) ∧
        SiteBound (2 * (ℓin ^ 3 * hj j)) (shiftedResolvent (Hu u) S t (z j) gu) := by
    intro gu hgu
    have h1 := (hJ.1 gu hgu).1 0 h0mem
    have hd := hsmall _ h1.2.2
    refine ⟨hd, ?_⟩
    have h2 := (hGsite.add hd).mono (show ℓin ^ 3 * hj j + ℓin ^ (-1000 : ℝ) * hj j ≤ 2 * (ℓin ^ 3 * hj j) by
      linarith)
    rwa [add_sub_cancel] at h2
  have he2K : 0 ≤ 2 * (ℓin ^ 3 * hj j) := mul_nonneg zero_le_two hK0
  have hρ : ℓin ^ (-1000 : ℝ) * hj j * (2 * (ℓin ^ 3 * hj j)) + 2 * (ℓin ^ 3 * hj j) * (ℓin ^ (-1000 : ℝ) * hj j) ≤
      ℓin ^ (-900 : ℝ) * hj j ^ 2 := by
    linear_combination hnum
  have hρ' : ℓin ^ (-1000 : ℝ) * hj j * (2 * (ℓin ^ 3 * hj j)) + ℓin ^ 3 * hj j * (ℓin ^ (-1000 : ℝ) * hj j) ≤
      ℓin ^ (-900 : ℝ) * hj j ^ 2 := by
    have := mul_nonneg hK0 he0
    linear_combination hρ + this
  refine ⟨fun gu hgu => ?_, fun T gc hgc => ?_⟩
  · obtain ⟨hd, hGu⟩ := hchange gu hgu
    intro Gu
    change SiteBound _ (Gu - G j) at hd
    change SiteBound _ Gu at hGu
    constructor
    · rw [QD.Lib.Approx.twoRes_sub_tel, ← Matrix.conjTranspose_sub]
      exact three_norms hM0 he0 he2K hK0 he0 hd hGu.conj hGsite hd.conj hρ'
    · rw [QD.Lib.Approx.twoRes_sub_tel]
      exact three_norms hM0 he0 he2K hK0 he0 hd hGu hGsite hd hρ'
  · intro Gc
    have hgc0 : IsUpperSolution (Hu u) S t (z j) (gc 0) := by
      have h := hgc 0
      rwa [Complex.ofReal_zero, zero_smul, add_zero] at h
    have hGc0 : Gc 0 = shiftedResolvent (Hu u) S t (z j) (gc 0) := by
      change shiftedResolvent (Hu u + ((0 : ℝ) : ℂ) • Ysub T) S t (z j) (gc 0) = _
      rw [Complex.ofReal_zero, zero_smul, add_zero]
    have hGu := (hchange (gc 0) hgc0).2
    rw [← hGc0] at hGu
    obtain ⟨dG, h1, h2⟩ := hJ.2 T gc hgc
    have hd := hsmall dG (h2.1 0 h0mem).2.2
    have hder : ∀ p q, HasDerivAt (fun ε => Gc ε p q) (dG p q) 0 := fun p q =>
      hasDerivAt_pi.1 (hasDerivAt_pi.1 h1 p) q
    have hderH : ∀ p q, HasDerivAt (fun ε => (Gc ε)ᴴ p q) (dGᴴ p q) 0 := fun p q => (hder q p).star
    exact ⟨⟨_, hasDerivAt_twoRes_entries hder hderH,
        three_norms hM0 he0 he2K he2K he0 hd hGu.conj hGu hd.conj hρ⟩,
      ⟨_, hasDerivAt_twoRes_entries hder hder, three_norms hM0 he0 he2K he2K he0 hd hGu hGu hd hρ⟩⟩

end QD.M8XjumpClaim
