module

public import QD.Lib.M9TransportShared
public import QD.Statements.M1.M1Grid
public import QD.Defs.M6.Profiles
public import QD.Defs.M3.Band
public import QD.Lib.EnergyForm
public import QD.Lib.RelNormForms
public import QD.Lib.CellAverage
public import QD.Lib.PairBounds
public import QD.Lib.MomentKernel
public import QD.Lib.Semicircle
public import QD.Lib.Walk

/-!
# Lemma 14.8: change of the grid at a conjugate pair at positive height

The derivation `QD.M1Grid.Stmt → (grid change)` :
the distance of an upper parameter to the walk on the singleton grid controls the one on every grid of diameter at most
`C_grid J`. Used for the first step of the transport (proof of Lemma 14.8), where Proposition 12.4 gives the estimate on
singletons.
-/

@[expose] public section

open scoped Matrix ENNReal ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace QD.M9Transport.GridChange

/-! ### Lower bound of `Im msc` in the bulk -/

lemma im_msc_ge {z : ℂ} {A : ℝ} (hz : 0 < z.im) (hz1 : z.im ≤ 1) (hA : |z.re| ≤ A) (hA2 : A < 2) :
    √(1 - A ^ 2 / 4) / 4 ≤ (scStieltjes z).im ∧ (scStieltjes z).im ≤ 1 ∧
      (scStieltjes z).im * (1 - ‖scStieltjes z‖ ^ 2) = ‖scStieltjes z‖ ^ 2 * z.im ∧ 0 < ‖scStieltjes z‖ := by
  obtain ⟨hroot, hm1⟩ := QD.Lib.Semicircle.scStieltjes_equation hz
  set m := scStieltjes z with hm
  have hm0 : m ≠ 0 := by
    intro h0
    rw [h0] at hroot
    simp at hroot
  have hmn : 0 < ‖m‖ := norm_pos_iff.2 hm0
  have hA0 : 0 ≤ A := (abs_nonneg _).trans hA
  have hprod : m * (z + m) = -1 := by linear_combination hroot
  have hzn : ‖z + m‖ ≤ 4 := by
    have h1 : ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_pos hz] at h1
    have h2 := norm_add_le z m
    linarith
  have hm4 : 1 / 4 ≤ ‖m‖ := by
    have h1 := congrArg norm hprod
    rw [norm_mul, norm_neg, norm_one] at h1
    have h2 : ‖m‖ * ‖z + m‖ ≤ ‖m‖ * 4 := mul_le_mul_of_nonneg_left hzn hmn.le
    linarith
  have hns : Complex.normSq m = ‖m‖ ^ 2 := Complex.normSq_eq_norm_sq m
  have hns' : m.re * m.re + m.im * m.im = ‖m‖ ^ 2 := by
    rw [← hns, Complex.normSq_apply]
  have key : m * (1 + 0) + z * (‖m‖ ^ 2 : ℝ) + (‖m‖ ^ 2 : ℝ) * m + conj m - m = 0 := by
    have h2 : (m * m + z * m + 1) * conj m = 0 := by rw [hroot, zero_mul]
    have h3 : m * conj m = ((‖m‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.mul_conj, hns]
    linear_combination h2 - (m + z) * h3
  have hre := congrArg Complex.re key
  have him := congrArg Complex.im key
  simp only [add_zero, mul_one, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, Complex.conj_re, Complex.zero_re] at hre
  simp only [add_zero, mul_one, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, zero_add, Complex.conj_im, Complex.zero_im] at him
  set r := ‖m‖ ^ 2 with hr
  have hr0 : 0 < r := pow_pos hmn 2
  have hr1 : r < 1 := pow_lt_one₀ hmn.le hm1 two_ne_zero
  have hr16 : 1 / 16 ≤ r := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 4) hm4 2
    rw [hr]
    linarith
  have himeq : m.im * (1 - r) = r * z.im := by linear_combination -him
  have hreeq : m.re * (1 + r) = -(z.re * r) := by linear_combination hre
  have him0 : 0 < m.im := by
    have h1 : 0 < m.im * (1 - r) := himeq ▸ mul_pos hr0 hz
    exact pos_of_mul_pos_left h1 (by linarith)
  refine ⟨?_, ?_, himeq, hmn⟩
  · have hE : z.re ^ 2 ≤ A ^ 2 := sq_le_sq' (neg_le_of_abs_le hA) (le_of_abs_le hA)
    have h4A : 0 ≤ 1 - A ^ 2 / 4 := by nlinarith
    have hre2 : m.re ^ 2 ≤ r * (A ^ 2 / 4) := by
      have h1 : (m.re * (1 + r)) ^ 2 = z.re ^ 2 * r ^ 2 := by rw [hreeq]; ring
      have h2 : 4 * r ≤ (1 + r) ^ 2 := by linarith [sq_nonneg (1 - r)]
      have h3 : m.re ^ 2 * (4 * r) ≤ A ^ 2 * r ^ 2 := by
        calc m.re ^ 2 * (4 * r) ≤ m.re ^ 2 * (1 + r) ^ 2 := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
          _ = z.re ^ 2 * r ^ 2 := by rw [← h1]; ring
          _ ≤ A ^ 2 * r ^ 2 := mul_le_mul_of_nonneg_right hE (sq_nonneg _)
      have h4 : (m.re ^ 2 * 4) * r ≤ (A ^ 2 * r) * r := by linear_combination h3
      have := le_of_mul_le_mul_right h4 hr0
      linarith
    have h5 : (1 - A ^ 2 / 4) / 16 ≤ m.im ^ 2 := by
      have h6 := mul_le_mul_of_nonneg_right hr16 h4A
      linarith
    have h7 := Real.sqrt_le_sqrt h5
    rw [Real.sqrt_sq him0.le, Real.sqrt_div h4A] at h7
    have h16 : √(16 : ℝ) = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
    rw [h16] at h7
    exact h7
  · have := Complex.abs_im_le_norm m
    rw [abs_of_pos him0] at this
    linarith

lemma abs_le_aux {x a b : ℝ} (h : x ∈ Set.Icc a b) : |x| ≤ max |a| |b| := abs_le_max_abs_abs h.1 h.2

/-- `λ = |m|⁻²`. -/
noncomputable def lam_of (m : ℂ) : ℝ := (‖m‖ ^ 2)⁻¹

/-! ### Functional calculus of `1 - S` -/

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The Euclidean length. -/
noncomputable def nm (f : n → ℂ) : ℝ := ‖WithLp.toLp 2 f‖

omit [DecidableEq n] in
lemma nm_nonneg (f : n → ℂ) : 0 ≤ nm f := norm_nonneg _

lemma nm_mulVec_le (A : Matrix n n ℂ) (f : n → ℂ) : nm (A *ᵥ f) ≤ ‖A‖ * nm f :=
  Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 f)

omit [DecidableEq n] in
lemma norm_dot_le (f g : n → ℂ) : ‖star f ⬝ᵥ g‖ ≤ nm f * nm g := by
  have h : star f ⬝ᵥ g = inner ℂ (WithLp.toLp 2 f) (WithLp.toLp 2 g) := by
    rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  rw [h]
  exact norm_inner_le_norm _ _

omit [DecidableEq n] in
lemma nm_add_le (f g : n → ℂ) : nm (f + g) ≤ nm f + nm g := norm_add_le _ _

omit [DecidableEq n] in
lemma nm_sub_le (f g : n → ℂ) : nm (f - g) ≤ nm f + nm g := norm_sub_le _ _

omit [DecidableEq n] in
lemma nm_sq (f : n → ℂ) : nm f ^ 2 = (star f ⬝ᵥ f).re := by
  unfold nm
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  rfl

variable {L : Matrix n n ℂ}

lemma cont (L : Matrix n n ℂ) (φ : ℝ → ℝ) : ContinuousOn φ (spectrum ℝ L) :=
  (Matrix.finite_real_spectrum (A := L)).continuousOn φ

/-- `⟨cfc φ f, cfc ψ u⟩ = ⟨f, cfc (φψ) u⟩`. -/
lemma dot_cfc_cfc (φ ψ : ℝ → ℝ) (f u : n → ℂ) :
    star (cfc φ L *ᵥ f) ⬝ᵥ (cfc ψ L *ᵥ u) = star f ⬝ᵥ (cfc (fun x => φ x * ψ x) L *ᵥ u) := by
  have h : (cfc φ L)ᴴ = cfc φ L := (cfc_predicate φ L : IsSelfAdjoint (cfc φ L))
  rw [Matrix.star_mulVec, h, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    cfc_mul φ ψ L (cont L _) (cont L _)]

lemma formRe_mono (hL : L.PosSemidef) {φ ψ : ℝ → ℝ} (h : ∀ x, 0 ≤ x → φ x ≤ ψ x) (f : n → ℂ) :
    (star f ⬝ᵥ (cfc φ L *ᵥ f)).re ≤ (star f ⬝ᵥ (cfc ψ L *ᵥ f)).re := by
  have hle : cfc φ L ≤ cfc ψ L :=
    cfc_mono (fun x hx => h x (spectrum_nonneg_of_nonneg (Matrix.nonneg_iff_posSemidef.2 hL) hx)) (cont L _) (cont L _)
  have h2 := (Matrix.le_iff.1 hle).re_dotProduct_nonneg f
  rw [Matrix.sub_mulVec, dotProduct_sub, map_sub] at h2
  exact sub_nonneg.1 h2

lemma formLen_sq (hL : L.PosSemidef) {φ : ℝ → ℝ} (h : ∀ x, 0 ≤ x → 0 ≤ φ x) (f : n → ℂ) :
    QD.Lib.RelNormForms.formLen (cfc φ L) f ^ 2 = (star f ⬝ᵥ (cfc φ L *ᵥ f)).re := by
  refine Real.sq_sqrt ?_
  have h0 := formRe_mono hL (φ := fun _ => 0) (ψ := φ) h f
  rwa [cfc_const_zero, Matrix.zero_mulVec, dotProduct_zero, Complex.zero_re] at h0

/-- A bound `‖cfc χ f‖ ≤ k ‖Φ^{1/2} f‖` from `χ² ≤ k² φ`. -/
lemma nm_cfc_le (hL : L.PosSemidef) {χ φ : ℝ → ℝ} {k : ℝ} (hk : 0 ≤ k) (hφ : ∀ x, 0 ≤ x → 0 ≤ φ x)
    (h : ∀ x, 0 ≤ x → χ x * χ x ≤ k ^ 2 * φ x) (f : n → ℂ) :
    nm (cfc χ L *ᵥ f) ≤ k * QD.Lib.RelNormForms.formLen (cfc φ L) f := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hk (QD.Lib.RelNormForms.formLen_nonneg _ _)) ?_
  rw [mul_pow, formLen_sq hL hφ, nm_sq, dot_cfc_cfc]
  refine (formRe_mono hL (ψ := fun x => k ^ 2 * φ x) h f).trans_eq ?_
  rw [cfc_const_mul (k ^ 2) φ L (cont L _), Matrix.smul_mulVec, dotProduct_smul, Complex.smul_re, smul_eq_mul]

/-- A form dominated by `k φ` is bounded in the `φ`-norm. -/
lemma norm_form_cfc_le (hL : L.PosSemidef) {χ φ : ℝ → ℝ} {k : ℝ} (hk : 0 ≤ k) (hφ : ∀ x, 0 ≤ x → 0 ≤ φ x)
    (hχ : ∀ x, 0 ≤ x → 0 ≤ χ x) (h : ∀ x, 0 ≤ x → χ x ≤ k * φ x) (f u : n → ℂ) :
    ‖star f ⬝ᵥ (cfc χ L *ᵥ u)‖ ≤
      k * QD.Lib.RelNormForms.formLen (cfc φ L) f * QD.Lib.RelNormForms.formLen (cfc φ L) u := by
  have hsq : cfc χ L = cfc (fun x => √(χ x) * √(χ x)) L :=
    cfc_congr fun x hx => (Real.mul_self_sqrt
      (hχ x (spectrum_nonneg_of_nonneg (Matrix.nonneg_iff_posSemidef.2 hL) hx))).symm
  rw [hsq, ← dot_cfc_cfc]
  refine (norm_dot_le _ _).trans ?_
  have hb : ∀ v : n → ℂ, nm (cfc (fun x => √(χ x)) L *ᵥ v) ≤ √k * QD.Lib.RelNormForms.formLen (cfc φ L) v := by
    refine fun v => nm_cfc_le hL (Real.sqrt_nonneg _) hφ (fun x hx => ?_) v
    rw [Real.mul_self_sqrt (hχ x hx), Real.sq_sqrt hk]
    exact h x hx
  refine (mul_le_mul (hb f) (hb u) (nm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (QD.Lib.RelNormForms.formLen_nonneg _ _))).trans_eq ?_
  rw [mul_mul_mul_comm, Real.mul_self_sqrt hk, mul_assoc]

/-- Splitting `f` at the energy `τ`: a Poincaré bound for `D` gives a bound in the energy form. -/
lemma diff_le (hL : L.PosSemidef) {τ η G : ℝ} (hτ : 0 < τ) (hη : 0 < η) (hG : 0 ≤ G) (D : Matrix n n ℂ)
    (hD : ∀ w : n → ℂ, nm (D *ᵥ w) ≤ G * √((star w ⬝ᵥ (L *ᵥ w)).re)) (f : n → ℂ) :
    nm (D *ᵥ f) ≤ (G * √τ + ‖D‖) * QD.Lib.RelNormForms.formLen (cfc (fun x : ℝ => (x + η) / (x + (η + τ))) L) f := by
  set φ : ℝ → ℝ := fun x => (x + η) / (x + (η + τ)) with hφ
  have hpos1 : ∀ x : ℝ, 0 ≤ x → 0 < x + τ := fun x hx => add_pos_of_nonneg_of_pos hx hτ
  have hpos2 : ∀ x : ℝ, 0 ≤ x → 0 < x + (η + τ) := fun x hx => add_pos_of_nonneg_of_pos hx (add_pos hη hτ)
  have hφ0 : ∀ x : ℝ, 0 ≤ x → 0 ≤ φ x := fun x hx => div_nonneg (add_nonneg hx hη.le) (hpos2 x hx).le
  have h4 : ∀ x : ℝ, 0 ≤ x → x / (x + τ) ≤ φ x := by
    intro x hx
    rw [hφ, div_le_div_iff₀ (hpos1 x hx) (hpos2 x hx)]
    have := mul_pos hη hτ
    linear_combination this.le
  have h3 : ∀ x : ℝ, 0 ≤ x → x / (x + τ) ≤ 1 := fun x hx => (div_le_one (hpos1 x hx)).2 (le_add_of_nonneg_right hτ.le)
  have h5 : ∀ x : ℝ, 0 ≤ x → τ / (x + τ) ≤ 1 := fun x hx => (div_le_one (hpos1 x hx)).2 (le_add_of_nonneg_left hx)
  have hsa : IsSelfAdjoint L := hL.isHermitian
  set e := QD.Lib.RelNormForms.formLen (cfc φ L) f with he
  have he0 : 0 ≤ e := QD.Lib.RelNormForms.formLen_nonneg _ _
  set lo : n → ℂ := cfc (fun x : ℝ => τ / (x + τ)) L *ᵥ f with hlo
  set hi : n → ℂ := cfc (fun x : ℝ => x / (x + τ)) L *ᵥ f with hhi
  have hsum : f = lo + hi := by
    have h1 : cfc (fun x : ℝ => τ / (x + τ)) L + cfc (fun x : ℝ => x / (x + τ)) L = 1 := by
      rw [← cfc_add _ _ _ (cont _ _) (cont _ _), ← cfc_one ℝ L hsa]
      refine cfc_congr fun x hx => ?_
      have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg (Matrix.nonneg_iff_posSemidef.2 hL) hx
      simp only [Pi.one_apply]
      rw [← add_div, add_comm τ x, div_self (hpos1 x hx0).ne']
    rw [hlo, hhi, ← Matrix.add_mulVec, h1, Matrix.one_mulVec]
  have hhib : nm hi ≤ 1 * e := by
    refine nm_cfc_le hL zero_le_one hφ0 (fun x hx => ?_) f
    rw [one_pow, one_mul]
    exact (mul_le_of_le_one_left (div_nonneg hx (hpos1 x hx).le) (h3 x hx)).trans (h4 x hx)
  have hlob : √((star lo ⬝ᵥ (L *ᵥ lo)).re) ≤ √τ * e := by
    refine Real.sqrt_le_iff.2 ⟨mul_nonneg (Real.sqrt_nonneg _) he0, ?_⟩
    rw [mul_pow, Real.sq_sqrt hτ.le, he, formLen_sq hL hφ0]
    have h1 : L *ᵥ lo = cfc (fun x : ℝ => x * (τ / (x + τ))) L *ᵥ f := by
      have h2 : cfc (fun x : ℝ => x) L = L := cfc_id' ℝ L hsa
      rw [hlo, Matrix.mulVec_mulVec, cfc_mul (fun x : ℝ => x) _ L (cont _ _) (cont _ _), h2]
    rw [h1, hlo, dot_cfc_cfc]
    refine (formRe_mono hL (ψ := fun x => τ * φ x) (fun x hx => ?_) f).trans_eq ?_
    · calc τ / (x + τ) * (x * (τ / (x + τ)))
          = τ * ((τ / (x + τ)) * (x / (x + τ))) := by ring
        _ ≤ τ * (1 * φ x) := mul_le_mul_of_nonneg_left
            (mul_le_mul (h5 x hx) (h4 x hx) (div_nonneg hx (hpos1 x hx).le) zero_le_one) hτ.le
        _ = τ * φ x := by rw [one_mul]
    · rw [cfc_const_mul τ φ L (cont _ _), Matrix.smul_mulVec, dotProduct_smul, Complex.smul_re, smul_eq_mul]
  have h1 : nm (D *ᵥ lo) ≤ G * (√τ * e) := (hD lo).trans (mul_le_mul_of_nonneg_left hlob hG)
  have h2 : nm (D *ᵥ hi) ≤ ‖D‖ * e := by
    refine (nm_mulVec_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rwa [one_mul] at hhib
  conv_lhs => rw [hsum, Matrix.mulVec_add]
  refine (nm_add_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
  ring

/-! ### The change of the grid -/

/-- The grid change bound: the distance of an upper parameter to the walk on the singleton grid controls the one on
every grid of diameter at most `C_grid J`. -/
def GridChangeBound : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∀ Cgrid : ℝ, 0 < Cgrid →
  ∃ C μ₀ : ℝ, 0 < C ∧ 0 < μ₀ ∧
  ∀ Λ : Finset (Fin 3 → ℤ), IsBox Λ →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ J : ℝ, 2 ≤ J →
  ∀ 𝒢 : Finpartition Λ, (M3.gridDiameter 𝒢 : ℝ) ≤ Cgrid * J →
  ∀ z : ℂ, z.re ∈ Set.Icc a b → 0 < z.im → z.im ≤ 1 →
  ∀ (g : Λ → ℂ) (X : Matrix Λ Λ ℂ) (μ : ℝ), 0 < μ → μ ≤ μ₀ →
    let S := walkMatrix c Λ
    let d : Matrix Λ Λ ℂ → ℝ≥0∞ := fun 𝒬 =>
      distFromWalk S 𝒬 (timeOf J) z (conj z) (scStieltjes z) (scStieltjes (conj z)) g (fun x => conj (g x)) X
    d (cellAverage (M6.singletonGrid Λ)) ≤ ENNReal.ofReal μ →
    d (cellAverage 𝒢) ≤ ENNReal.ofReal (C * μ)

/-- Lemma 5.15 gives the grid change bound. -/
theorem grid_change : QD.M1Grid.Stmt → GridChangeBound := by
  intro hM1 cstar hc0 hc12 a b ha hab hb Cgrid hCg
  obtain ⟨_c₀, CP, _, hCP, hgridlem⟩ := hM1 cstar hc0 hc12 1 le_rfl
  set A : ℝ := max |a| |b| with hAd
  have hA0 : 0 ≤ A := (abs_nonneg a).trans (le_max_left _ _)
  have hA2 : A < 2 := max_lt (abs_lt.2 ⟨ha, by linarith⟩) (abs_lt.2 ⟨by linarith, hb⟩)
  set κ : ℝ := √(1 - A ^ 2 / 4) / 4 with hκd
  have hκ : 0 < κ := by
    have : 0 < 1 - A ^ 2 / 4 := by nlinarith
    exact div_pos (Real.sqrt_pos.2 this) (by norm_num)
  set K₁ : ℝ := 2 * (CP * max 1 Cgrid + 1) / κ with hK₁
  have hmax : (1 : ℝ) ≤ max 1 Cgrid := le_max_left _ _
  have hK₁0 : 0 < K₁ := by
    refine div_pos (mul_pos two_pos ?_) hκ
    have := mul_nonneg hCP.le (zero_le_one.trans hmax)
    linarith
  set C₃ : ℝ := 1 + 2 * (2 / κ) * K₁ + 2 * K₁ + (2 / κ + 1) * (2 * K₁) + 3 * K₁ ^ 2 with hC₃
  have hC₃0 : 0 < C₃ := by
    have h2 : 0 < 2 / κ := div_pos two_pos hκ
    rw [hC₃]
    positivity
  refine ⟨2 + C₃, min 1 (κ / 2), by linarith, lt_min one_pos (half_pos hκ), ?_⟩
  intro Λ hΛ c hc hd J hJ 𝒢 h𝒢 z hzre hz hz1 g X μ hμ hμle S d hsing
  have hμ1 : μ ≤ 1 := hμle.trans (min_le_left _ _)
  have hμκ : μ ≤ κ / 2 := hμle.trans (min_le_right _ _)
  have hJ0 : 0 < J := by linarith
  -- the parameter
  have hzA : |z.re| ≤ A := abs_le_aux hzre
  obtain ⟨hVκ, hV1, hVeq, hmn⟩ := im_msc_ge hz hz1 hzA hA2
  set m := scStieltjes z with hm
  set V : ℝ := m.im with hV
  set η : ℝ := z.im with hη
  have hV0 : 0 < V := hκ.trans_le hVκ
  set τ : ℝ := J ^ (-2 : ℝ) with hτd
  have hτ : 0 < τ := Real.rpow_pos_of_pos hJ0 _
  have hτJ : τ = (J ^ 2)⁻¹ := by
    rw [hτd, Real.rpow_neg hJ0.le, Real.rpow_two]
  have hτ2 : τ ≤ 1 / 2 := by
    rw [hτJ, one_div]
    exact inv_anti₀ two_pos (by nlinarith)
  have h1s : 1 - timeOf J = τ := by
    unfold timeOf
    rw [hτd]
    ring
  have hmc : scStieltjes (conj z) = conj m := QD.Lib.Semicircle.scStieltjes_conj z
  have hΔ : specGap z (conj z) = (η : ℂ) := by
    rw [specGap, Complex.sub_conj]
    field_simp
    push_cast [hη]
    ring
  have hvs : vStarPair m (conj m) = (V : ℂ) := by
    rw [vStarPair, Complex.sub_conj]
    field_simp
    push_cast [hV]
    ring
  set w : Λ → ℂ := fun x => (((g x).im - V : ℝ) : ℂ) with hw
  have htg : (fun x => traceGap g (fun x => conj (g x)) x - (V : ℂ)) = w := by
    funext x
    simp only [traceGap, hw, Complex.sub_conj]
    push_cast
    field_simp
  set cc : ℝ := τ / (η + τ * V) with hcc
  have hden : 0 < η + τ * V := add_pos hz (mul_pos hτ hV0)
  have hcc0 : 0 ≤ cc := div_nonneg hτ.le hden.le
  have hccV : cc ≤ 1 / V := by
    rw [hcc, div_le_div_iff₀ hden hV0]
    linarith
  set N : Matrix Λ Λ ℂ := (cc : ℂ) • Matrix.diagonal w with hN
  have hT : ∀ Q : Matrix Λ Λ ℂ, transformT Q τ (η : ℂ) (V : ℂ) (traceGap g fun x => conj (g x)) = 1 + N * Q := by
    intro Q
    rw [transformT, htg, hN, Matrix.smul_mul]
    congr 2
    push_cast [hcc]
    rfl
  have hTref : ∀ Q : Matrix Λ Λ ℂ, transformT Q τ (η : ℂ) (V : ℂ) (fun _ => (V : ℂ)) = 1 := by
    intro Q
    simp [transformT]
  -- the walk
  have hcf : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  set Sc : Matrix Λ Λ ℂ := cplx S with hSc
  have hSc1 : ‖Sc‖ ≤ 1 := QD.Lib.Moment.norm_cplx_walkMatrix_le hcf hd
  set Lp : Matrix Λ Λ ℂ := 1 - Sc with hLp
  have hL : Lp.PosSemidef := by
    obtain ⟨-, -, -, -, -, h, -⟩ := QD.Lib.Walk.walkMatrix_facts (Λ := Λ) (cf := c) hcf hd
    exact h
  have hScT : Scᵀ = Sc := by
    ext x y
    simp only [hSc, cplx, Matrix.transpose_apply, Matrix.map_apply, S, QD.Lib.Walk.walkMatrix_symm y x]
  have hScH : Scᴴ = Sc := by
    ext x y
    simp only [hSc, cplx, Matrix.conjTranspose_apply, Matrix.map_apply, S, QD.Lib.Walk.walkMatrix_symm y x,
      Complex.star_def, Complex.conj_ofReal]
  set K : Matrix Λ Λ ℂ := walkKernel S (timeOf J) m (conj m) with hK
  set ℰ : Matrix Λ Λ ℂ := energyForm S τ η with hℰ
  have hsa : IsSelfAdjoint Lp := hL.isHermitian
  -- the three terms on the singleton grid
  have hd1 : ∀ Q : Matrix Λ Λ ℂ, d Q =
      ENNReal.ofReal (matOpNorm (Matrix.diagonal w * Q)) + ENNReal.ofReal ((τ + η) * matOpNorm (X - K)) +
        relNorm ℰ (centredC S τ X (1 + N * Q) - centredC S τ K 1) := by
    intro Q
    change distFromWalk S Q (timeOf J) z (conj z) m (scStieltjes (conj z)) g (fun x => conj (g x)) X = _
    rw [hmc, distFromWalk, distOpp, h1s, hΔ, hvs, hT, hTref, htg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hz]
  rw [hd1, QD.Lib.M9TransportShared.cellAverage_singletonGrid_eq_one, Matrix.mul_one, Matrix.mul_one] at hsing
  have hw1 : ‖Matrix.diagonal w‖ ≤ μ := by
    have h := (le_self_add.trans le_self_add).trans hsing
    exact (ENNReal.ofReal_le_ofReal_iff hμ.le).1 h
  have hX1 : (τ + η) * ‖X - K‖ ≤ μ := by
    have h := (le_add_self.trans le_self_add).trans hsing
    exact (ENNReal.ofReal_le_ofReal_iff hμ.le).1 h
  have hE1 : relNorm ℰ (centredC S τ X (1 + N) - centredC S τ K 1) ≤ ENNReal.ofReal μ := le_add_self.trans hsing
  -- norms
  have hN1 : ‖N‖ ≤ μ / V := by
    rw [hN, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hcc0]
    refine (mul_le_mul hccV hw1 (norm_nonneg _) (by positivity)).trans_eq ?_
    ring
  have hN2 : ‖N‖ ≤ 1 / 2 := by
    refine hN1.trans ?_
    rw [div_le_iff₀ hV0]
    linarith
  set Q : Matrix Λ Λ ℂ := cellAverage 𝒢 with hQ
  have hQ1 : ‖Q‖ ≤ 1 := QD.Lib.PairBounds.norm_cellAverage_le 𝒢
  -- the first term
  have hfirst : matOpNorm (Matrix.diagonal w * Q) ≤ μ := by
    change ‖Matrix.diagonal w * Q‖ ≤ μ
    refine (norm_mul_le _ _).trans ((mul_le_mul hw1 hQ1 (norm_nonneg _) hμ.le).trans_eq (mul_one μ))
  -- the energy form
  set φ : ℝ → ℝ := fun x => (x + η) / (x + (η + τ)) with hφ
  have hℰc : ℰ = cfc φ Lp := by
    have h := (QD.Lib.EnergyForm.isUnit_add_and_eq_cfc hL η (b := η + τ) (add_pos hz hτ)).2
    rw [← h, hℰ, energyForm]
  have hφ0 : ∀ x : ℝ, 0 ≤ x → 0 ≤ φ x := fun x hx =>
    div_nonneg (add_nonneg hx hz.le) (add_nonneg hx (add_pos hz hτ).le)
  set e : (Λ → ℂ) → ℝ := fun f => QD.Lib.RelNormForms.formLen ℰ f with he
  have he0 : ∀ f, 0 ≤ e f := fun f => QD.Lib.RelNormForms.formLen_nonneg _ _
  -- the difference of the transforms
  set D : Matrix Λ Λ ℂ := N * (Q - 1) with hD
  have hD1 : D *ᵥ (fun _ => 1) = 0 := by
    have h : (Q - 1) *ᵥ (fun _ => (1 : ℂ)) = 0 := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, hQ]
      exact sub_eq_zero.2 (QD.Lib.cellAverage_mulVec_one (𝒢 := 𝒢))
    rw [hD, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
  set R : ℝ := max 1 (Cgrid * J) with hR
  have hDR : SiteHasRange R D := by
    intro x y hxy
    have hxy1 : (1 : ℝ) < supDist x.1 y.1 := (le_max_left _ _).trans_lt hxy
    have hne : x ≠ y := by
      rintro rfl
      rw [QD.Lib.Walk.supDist_self] at hxy1
      norm_num at hxy1
    have hpart : 𝒢.part x.1 ≠ 𝒢.part y.1 := by
      intro h
      have hx := 𝒢.mem_part x.2
      have hy : y.1 ∈ 𝒢.part x.1 := h ▸ 𝒢.mem_part y.2
      have h1 : supDist x.1 y.1 ≤ M3.gridDiameter 𝒢 := by
        refine le_trans ?_ (Finset.le_sup (f := fun Q => Q.sup fun x => Q.sup fun y => supDist x y)
          (𝒢.part_mem.2 x.2))
        exact le_trans (Finset.le_sup (f := fun y => supDist x.1 y) hy)
          (Finset.le_sup (f := fun x => (𝒢.part _).sup fun y => supDist x y) hx)
      have h2 : (supDist x.1 y.1 : ℝ) ≤ Cgrid * J := le_trans (by exact_mod_cast h1) h𝒢
      exact absurd ((le_max_right _ _).trans_lt hxy) (not_lt.2 h2)
    have hQxy : Q x y = 0 := by
      rw [hQ, cellAverage, ite_eq_right hpart]
    have : D x y = (cc : ℂ) * w x * ((Q - 1) x y) := by
      rw [hD, hN, Matrix.smul_mul, Matrix.smul_apply, Matrix.diagonal_mul, smul_eq_mul, mul_assoc]
    rw [this, Matrix.sub_apply, hQxy, Matrix.one_apply_ne hne]
    ring
  have hDn : ‖D‖ ≤ 2 * (μ / V) := by
    have h1 : ‖Q - 1‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      have : ‖(1 : Matrix Λ Λ ℂ)‖ ≤ 1 := by
        rw [Matrix.cstar_norm_def, map_one]
        exact ContinuousLinearMap.norm_id_le
      linarith
    rw [hD]
    refine (norm_mul_le _ _).trans ((mul_le_mul hN1 h1 (norm_nonneg _) (by positivity)).trans_eq ?_)
    ring
  have hRτ : R * √τ ≤ max 1 Cgrid := by
    have h1 : √τ = J⁻¹ := by
      rw [hτJ, Real.sqrt_inv, Real.sqrt_sq hJ0.le]
    rw [h1, ← div_eq_mul_inv, div_le_iff₀ hJ0, hR]
    refine max_le ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hJ0.le)
    exact one_le_mul_of_one_le_of_one_le hmax (by linarith)
  set Kμ : ℝ := K₁ * μ with hKμ
  have hKμ0 : 0 ≤ Kμ := mul_nonneg hK₁0.le hμ.le
  have hDe : ∀ f, nm (D *ᵥ f) ≤ Kμ * e f := by
    intro f
    have hG : 0 ≤ CP * R * ‖D‖ :=
      mul_nonneg (mul_nonneg hCP.le (zero_le_one.trans (le_max_left _ _))) (norm_nonneg _)
    have hP : ∀ w : Λ → ℂ, nm (D *ᵥ w) ≤ CP * R * ‖D‖ * √((star w ⬝ᵥ (Lp *ᵥ w)).re) := by
      intro w
      have h := (hgridlem Λ hΛ c hc hd).1 R (le_max_left _ _) D hD1 hDR w
      unfold nm
      rw [EuclideanSpace.norm_eq]
      exact h
    have h := diff_le hL hτ hz hG D hP f
    change nm (D *ᵥ f) ≤ (CP * R * ‖D‖ * √τ + ‖D‖) * QD.Lib.RelNormForms.formLen (cfc φ Lp) f at h
    rw [← hℰc] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (he0 _))
    have h4 : ‖D‖ ≤ 2 * (μ / κ) := by
      refine hDn.trans ?_
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hμ.le hκ hVκ) zero_le_two
    have h5 : 0 ≤ CP * max 1 Cgrid + 1 :=
      add_nonneg (mul_nonneg hCP.le (zero_le_one.trans hmax)) zero_le_one
    have h6 : CP * R * ‖D‖ * √τ + ‖D‖ ≤ (CP * max 1 Cgrid + 1) * ‖D‖ := by
      have h7 := mul_le_mul_of_nonneg_left hRτ (mul_nonneg hCP.le (norm_nonneg D))
      linear_combination h7
    refine h6.trans ((mul_le_mul_of_nonneg_left h4 h5).trans_eq ?_)
    rw [hKμ, hK₁]
    ring
  -- the transfer factor
  have hKb : τ * ‖K‖ ≤ 1 := by
    set lam : ℝ := (‖m‖ ^ 2)⁻¹ with hlam
    have hm1 : ‖m‖ < 1 := (QD.Lib.Semicircle.scStieltjes_equation hz).2
    have hlam1 : 1 ≤ lam := (one_le_inv₀ (pow_pos hmn 2)).2 (pow_le_one₀ hmn.le hm1.le)
    have hs0 : 0 ≤ timeOf J := by linarith
    have hlt : timeOf J < lam := by linarith
    have h := (QD.Lib.Moment.walkKernel_bound (Λ := Λ) hcf hd hs0 hlt).2
    have hKe : K = ((lam : ℂ) • (1 : Matrix Λ Λ ℂ) - ((timeOf J : ℝ) : ℂ) • cplx (walkMatrix c Λ))⁻¹ := by
      rw [hK, walkKernel, QD.Lib.Moment.walkLambda_conj]
    rw [← hKe] at h
    have h2 : (lam - timeOf J)⁻¹ ≤ τ⁻¹ := inv_anti₀ hτ (by linarith)
    refine (mul_le_mul_of_nonneg_left (h.trans h2) hτ.le).trans_eq ?_
    exact mul_inv_cancel₀ hτ.ne'
  set B : Matrix Λ Λ ℂ := 1 - (τ : ℂ) • (X * Sc) with hB
  have hBn : ‖B‖ ≤ 3 := by
    have h1 : ‖(1 : Matrix Λ Λ ℂ)‖ ≤ 1 := by
      rw [Matrix.cstar_norm_def, map_one]
      exact ContinuousLinearMap.norm_id_le
    have h2 : ‖(τ : ℂ) • (X * Sc)‖ ≤ τ * ‖X‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ]
      refine mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans ?_) hτ.le
      exact (mul_le_mul_of_nonneg_left hSc1 (norm_nonneg _)).trans_eq (mul_one _)
    have h3 : τ * ‖X‖ ≤ 2 := by
      have h4 : ‖X‖ ≤ ‖X - K‖ + ‖K‖ := by
        have := norm_add_le (X - K) K
        rwa [sub_add_cancel] at this
      have h5 : τ * ‖X - K‖ ≤ 1 := by
        refine le_trans ?_ (hX1.trans hμ1)
        exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      have h6 := mul_le_mul_of_nonneg_left h4 hτ.le
      rw [mul_add] at h6
      linarith
    rw [hB]
    exact (norm_sub_le _ _).trans (by linarith)
  -- the reference form
  set χ : ℝ → ℝ := fun x => (x + (lam_of m - 1)) / (lam_of m - timeOf J + timeOf J * x) with hχ
  have hlamV : lam_of m - 1 = η / V := by
    have hr : ‖m‖ ^ 2 ≠ 0 := (pow_pos hmn 2).ne'
    unfold lam_of
    rw [eq_div_iff hV0.ne', sub_mul, one_mul, sub_eq_iff_eq_add, inv_mul_eq_iff_eq_mul₀ hr]
    linear_combination hVeq
  have hηV : η ≤ η / V := by
    rw [le_div_iff₀ hV0]
    exact mul_le_of_le_one_right hz.le hV1
  have hs2 : 1 / 2 ≤ timeOf J := by linarith
  have hden' : ∀ x : ℝ, 0 ≤ x → 0 < lam_of m - timeOf J + timeOf J * x := by
    intro x hx
    have h1 : 0 < η / V := div_pos hz hV0
    have h2 := mul_nonneg (show (0 : ℝ) ≤ timeOf J by linarith) hx
    linarith
  have hCref : centredC S τ K 1 = cfc χ Lp := by
    set lam : ℝ := lam_of m with hlam
    have hs0 : 0 ≤ timeOf J := by linarith
    have h1 : 0 < η / V := div_pos hz hV0
    have hlt : timeOf J < lam := by linarith
    have hunit := (QD.Lib.Moment.walkKernel_bound (Λ := Λ) hcf hd hs0 hlt).1
    have hKe : K = ((lam : ℂ) • (1 : Matrix Λ Λ ℂ) - ((timeOf J : ℝ) : ℂ) • Sc)⁻¹ := by
      rw [hK, walkKernel, QD.Lib.Moment.walkLambda_conj, hlam]
      rfl
    have haff : ∀ p q : ℝ, cfc (fun x : ℝ => p + q * x) Lp = (p : ℂ) • 1 + (q : ℂ) • Lp := by
      intro p q
      rw [cfc_const_add p (fun x : ℝ => q * x) Lp (cont _ _) hsa,
        cfc_const_mul_id q Lp hsa, Algebra.algebraMap_eq_smul_one, Complex.coe_smul, Complex.coe_smul]
    have hW : cfc (fun x : ℝ => (lam - timeOf J) + timeOf J * x) Lp =
        (lam : ℂ) • (1 : Matrix Λ Λ ℂ) - ((timeOf J : ℝ) : ℂ) • Sc := by
      rw [haff, hLp]
      push_cast
      module
    have hnum : cfc (fun x : ℝ => (lam - 1) + 1 * x) Lp = (lam : ℂ) • (1 : Matrix Λ Λ ℂ) - Sc := by
      rw [haff, hLp]
      push_cast
      module
    have hmul : cfc χ Lp * ((lam : ℂ) • (1 : Matrix Λ Λ ℂ) - ((timeOf J : ℝ) : ℂ) • Sc) =
        (lam : ℂ) • (1 : Matrix Λ Λ ℂ) - Sc := by
      rw [← hW, ← hnum, ← cfc_mul _ _ Lp (cont _ _) (cont _ _)]
      refine cfc_congr fun x hx => ?_
      have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg (Matrix.nonneg_iff_posSemidef.2 hL) hx
      simp only [hχ]
      rw [div_mul_cancel₀ _ (hden' x hx0).ne', one_mul, add_comm]
    have hdet := (Matrix.isUnit_iff_isUnit_det _).1 hunit
    change IsUnit ((lam : ℂ) • (1 : Matrix Λ Λ ℂ) - ((timeOf J : ℝ) : ℂ) • Sc) at hunit
    have hdet' := (Matrix.isUnit_iff_isUnit_det _).1 hunit
    have hC : centredC S τ K 1 = 1 - (τ : ℂ) • (K * Sc) := by
      simp [centredC, transformS, hSc]
    have hKW : K * ((lam : ℂ) • (1 : Matrix Λ Λ ℂ) - ((timeOf J : ℝ) : ℂ) • Sc) = 1 := by
      rw [hKe]
      exact Matrix.nonsing_inv_mul _ hdet'
    have hWK : ((lam : ℂ) • (1 : Matrix Λ Λ ℂ) - ((timeOf J : ℝ) : ℂ) • Sc) * K = 1 := by
      rw [hKe]
      exact Matrix.mul_nonsing_inv _ hdet'
    have hcomm : K * Sc = Sc * K := by
      set Wk : Matrix Λ Λ ℂ := (lam : ℂ) • (1 : Matrix Λ Λ ℂ) - ((timeOf J : ℝ) : ℂ) • Sc with hWk
      have h2 : Sc * Wk = Wk * Sc := by
        rw [hWk, mul_sub, sub_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
          Matrix.mul_one, Matrix.one_mul]
      calc K * Sc = K * Sc * (Wk * K) := by rw [hWK, Matrix.mul_one]
        _ = K * (Sc * Wk) * K := by simp only [Matrix.mul_assoc]
        _ = (K * Wk) * (Sc * K) := by rw [h2]; simp only [Matrix.mul_assoc]
        _ = Sc * K := by rw [hKW, Matrix.one_mul]
    have hτs : (τ : ℂ) = 1 - ((timeOf J : ℝ) : ℂ) := by
      rw [← h1s]
      push_cast
      ring
    have key : centredC S τ K 1 * ((lam : ℂ) • (1 : Matrix Λ Λ ℂ) - ((timeOf J : ℝ) : ℂ) • Sc) =
        (lam : ℂ) • (1 : Matrix Λ Λ ℂ) - Sc := by
      rw [hC, sub_mul, one_mul, Matrix.smul_mul, hcomm, Matrix.mul_assoc, hKW, Matrix.mul_one, hτs]
      module
    have h3 := key.trans hmul.symm
    have h4 := congrArg (· * ((lam : ℂ) • (1 : Matrix Λ Λ ℂ) - ((timeOf J : ℝ) : ℂ) • Sc)⁻¹) h3
    simpa only [Matrix.mul_nonsing_inv_cancel_right _ _ hdet'] using h4
  have hRef : ∀ f u : Λ → ℂ, ‖star f ⬝ᵥ (centredC S τ K 1 *ᵥ u)‖ ≤ 2 / κ * e f * e u := by
    intro f u
    rw [hCref, he]
    change _ ≤ 2 / κ * QD.Lib.RelNormForms.formLen ℰ f * QD.Lib.RelNormForms.formLen ℰ u
    rw [hℰc]
    have h1 : 0 < η / V := div_pos hz hV0
    refine norm_form_cfc_le hL (div_nonneg zero_le_two hκ.le) hφ0 (fun x hx => ?_) (fun x hx => ?_) f u
    · exact div_nonneg (by linarith) (hden' x hx).le
    · have hd2 : 0 < x + (η + τ) := add_pos_of_nonneg_of_pos hx (add_pos hz hτ)
      have hnum : x + (lam_of m - 1) ≤ (x + η) / κ := by
        rw [hlamV, le_div_iff₀ hκ, add_mul]
        refine add_le_add (mul_le_of_le_one_right hx (hVκ.trans hV1)) ?_
        refine (mul_le_mul_of_nonneg_left hVκ h1.le).trans_eq (div_mul_cancel₀ _ hV0.ne')
      have hdn : (x + (η + τ)) / 2 ≤ lam_of m - timeOf J + timeOf J * x := by
        have h3 := mul_le_mul_of_nonneg_right hs2 hx
        have h4 : lam_of m - timeOf J = η / V + τ := by linarith
        linarith
      simp only [hχ, hφ]
      refine (div_le_div₀ (div_nonneg (by linarith) hκ.le) hnum (by linarith) hdn).trans_eq ?_
      field_simp
  -- the singleton error
  set T₁ : Matrix Λ Λ ℂ := 1 + N with hT₁
  set E : Matrix Λ Λ ℂ := centredC S τ X T₁ - centredC S τ K 1 with hE
  have hEf : ∀ f u : Λ → ℂ, ‖star f ⬝ᵥ (E *ᵥ u)‖ ≤ μ * e f * e u := fun f u =>
    QD.Lib.RelNormForms.norm_form_le_of_relNorm_le hμ.le hE1 f u
  set A₁ : Matrix Λ Λ ℂ := 1 + Sc * N with hA₁
  have hSN : ‖Sc * N‖ ≤ 1 / 2 := by
    refine (norm_mul_le _ _).trans ?_
    refine (mul_le_mul hSc1 hN2 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hunitT : IsUnit T₁ := by
    have h := isUnit_one_sub_of_norm_lt_one (x := -N) (by rw [norm_neg]; linarith)
    rwa [sub_neg_eq_add] at h
  have hunitA : IsUnit A₁ := by
    have h := isUnit_one_sub_of_norm_lt_one (x := -(Sc * N)) (by rw [norm_neg]; linarith)
    rwa [sub_neg_eq_add] at h
  have hdetT := (Matrix.isUnit_iff_isUnit_det _).1 hunitT
  have hdetA := (Matrix.isUnit_iff_isUnit_det _).1 hunitA
  set Y : Matrix Λ Λ ℂ := T₁⁻¹ * D with hY
  set Wm : Matrix Λ Λ ℂ := A₁⁻¹ * (Sc * D) with hWm
  have hTY : T₁ * Y = D := by rw [hY, Matrix.mul_nonsing_inv_cancel_left _ _ hdetT]
  have hAW : A₁ * Wm = Sc * D := by rw [hWm, Matrix.mul_nonsing_inv_cancel_left _ _ hdetA]
  have hYe : ∀ u, nm (Y *ᵥ u) ≤ 2 * (Kμ * e u) := by
    intro u
    have h1 : Y *ᵥ u = D *ᵥ u - N *ᵥ (Y *ᵥ u) := by
      have h2 : Y + N * Y = D := by rw [← hTY, hT₁, add_mul, one_mul]
      rw [Matrix.mulVec_mulVec, ← Matrix.sub_mulVec, ← h2, add_sub_cancel_right]
    have h3 : nm (Y *ᵥ u) ≤ nm (D *ᵥ u) + nm (N *ᵥ (Y *ᵥ u)) := by
      conv_lhs => rw [h1]
      exact nm_sub_le _ _
    have h4 := (nm_mulVec_le N (Y *ᵥ u)).trans (mul_le_mul_of_nonneg_right hN2 (nm_nonneg _))
    have h5 := hDe u
    linarith
  have hNY : ∀ u, nm (N *ᵥ (Y *ᵥ u)) ≤ Kμ * e u := by
    intro u
    have h4 := (nm_mulVec_le N (Y *ᵥ u)).trans (mul_le_mul_of_nonneg_right hN2 (nm_nonneg _))
    have h5 := hYe u
    linarith
  have hSD : ∀ f, nm (Sc *ᵥ (D *ᵥ f)) ≤ Kμ * e f := by
    intro f
    refine (nm_mulVec_le _ _).trans ?_
    refine (mul_le_mul_of_nonneg_right hSc1 (nm_nonneg _)).trans ?_
    rw [one_mul]
    exact hDe f
  have hWe : ∀ f, nm (Wm *ᵥ f) ≤ 2 * (Kμ * e f) := by
    intro f
    have h1 : Wm *ᵥ f = Sc *ᵥ (D *ᵥ f) - (Sc * N) *ᵥ (Wm *ᵥ f) := by
      have h2 : Wm + Sc * N * Wm = Sc * D := by rw [← hAW, hA₁, add_mul, one_mul]
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.sub_mulVec, ← h2, add_sub_cancel_right]
    have h3 : nm (Wm *ᵥ f) ≤ nm (Sc *ᵥ (D *ᵥ f)) + nm ((Sc * N) *ᵥ (Wm *ᵥ f)) := by
      conv_lhs => rw [h1]
      exact nm_sub_le _ _
    have h4 := (nm_mulVec_le (Sc * N) (Wm *ᵥ f)).trans (mul_le_mul_of_nonneg_right hSN (nm_nonneg _))
    have h5 := hSD f
    linarith
  have heU : ∀ u : Λ → ℂ, e u ≤ nm u := by
    intro u
    have h := nm_cfc_le hL (χ := φ) (φ := fun _ => 1) (k := 1) zero_le_one (fun _ _ => zero_le_one)
    have h1 : e u ^ 2 ≤ nm u ^ 2 := by
      rw [he]
      change QD.Lib.RelNormForms.formLen ℰ u ^ 2 ≤ _
      rw [hℰc, formLen_sq hL hφ0, nm_sq]
      refine (formRe_mono hL (ψ := fun _ => 1) (fun x hx => ?_) u).trans_eq ?_
      · rw [hφ]
        exact (div_le_one (add_pos_of_nonneg_of_pos hx (add_pos hz hτ))).2 (by linarith)
      · rw [cfc_const_one ℝ Lp hsa, Matrix.one_mulVec]
    exact le_of_pow_le_pow_left₀ two_ne_zero (nm_nonneg _) h1
  -- the difference of the comparison matrices
  have hAT : A₁ᵀ = 1 + N * Sc := by
    rw [hA₁, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_mul, hScT]
    congr 2
    rw [hN, Matrix.transpose_smul, Matrix.diagonal_transpose]
  have hC1 : centredC S τ X T₁ = A₁ᵀ * B * T₁ := by
    have : transformS S T₁ = A₁ := by
      rw [transformS, hT₁, add_sub_cancel_left, hA₁]
    rw [centredC, this]
  have hC' : centredC S τ X (1 + N * Q) = (A₁ + Sc * D)ᵀ * B * (T₁ + D) := by
    have h1 : 1 + N * Q = T₁ + D := by
      rw [hT₁, hD, mul_sub, mul_one]
      abel
    have h2 : transformS S (1 + N * Q) = A₁ + Sc * D := by
      rw [transformS, add_sub_cancel_left, hA₁, hD, mul_sub, mul_one, mul_sub]
      change 1 + Sc * (N * Q) = _
      abel
    rw [centredC, h2, h1]
  have hsplit : centredC S τ X (1 + N * Q) - centredC S τ K 1 =
      E + centredC S τ K 1 * D - centredC S τ K 1 * (N * Y) + E * Y + Wmᴴ * centredC S τ K 1 + Wmᴴ * E +
        (Sc * D)ᵀ * B * D := by
    have hAtBD : A₁ᵀ * B * D = centredC S τ X T₁ * Y := by
      rw [hC1, Matrix.mul_assoc (A₁ᵀ * B), hTY]
    have hYD : Y = D - N * Y := by
      rw [← hTY, hT₁, add_mul, one_mul, add_sub_cancel_right]
    have hDH : Dᴴ = Dᵀ := by
      have hDre : ∀ x y, conj (D x y) = D x y := by
        intro x y
        have hQre : conj (Q x y) = Q x y := by
          rw [hQ, QD.Lib.cellAverage_eq_cplx]
          exact Complex.conj_ofReal _
        have h1re : conj ((1 : Matrix Λ Λ ℂ) x y) = (1 : Matrix Λ Λ ℂ) x y := by
          rw [Matrix.one_apply]
          split_ifs <;> simp
        rw [hD, hN, Matrix.smul_mul, Matrix.smul_apply, Matrix.diagonal_mul, smul_eq_mul, Matrix.sub_apply,
          map_mul, map_mul, map_sub, hQre, h1re, Complex.conj_ofReal, hw]
        simp only [Complex.conj_ofReal]
      ext x y
      exact hDre y x
    have hAH : A₁ᴴ = A₁ᵀ := by
      rw [hAT, hA₁, Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_mul, hScH]
      congr 2
      rw [hN, Matrix.conjTranspose_smul, Matrix.diagonal_conjTranspose]
      congr 1
      · exact Complex.conj_ofReal _
      · congr 1
        funext x
        exact Complex.conj_ofReal _
    have hSDT : (Sc * D)ᵀ * B * T₁ = Wmᴴ * centredC S τ X T₁ := by
      have h1 : (Sc * D)ᵀ = Wmᴴ * A₁ᵀ := by
        have h2 : (Sc * D)ᴴ = (Sc * D)ᵀ := by
          rw [Matrix.conjTranspose_mul, Matrix.transpose_mul, hDH, hScH, hScT]
        rw [← h2, ← hAW, Matrix.conjTranspose_mul, hAH]
      rw [h1, hC1]
      simp only [Matrix.mul_assoc]
    have hexp : (A₁ + Sc * D)ᵀ * B * (T₁ + D) =
        centredC S τ X T₁ + A₁ᵀ * B * D + (Sc * D)ᵀ * B * T₁ + (Sc * D)ᵀ * B * D := by
      rw [hC1, Matrix.transpose_add]
      noncomm_ring
    have hC1E : centredC S τ X T₁ = centredC S τ K 1 + E := by
      rw [hE]
      abel
    have h3 : centredC S τ X T₁ * Y = centredC S τ K 1 * D - centredC S τ K 1 * (N * Y) + E * Y := by
      rw [hC1E, add_mul, ← mul_sub, ← hYD]
    rw [hC', hexp, hAtBD, hSDT, h3, hC1E, mul_add]
    abel
  -- the bound of the third term
  have hthird : relNorm ℰ (centredC S τ X (1 + N * Q) - centredC S τ K 1) ≤ ENNReal.ofReal (C₃ * μ) := by
    refine QD.Lib.RelNormForms.relNorm_le_of_norm_form_le (mul_nonneg hC₃0.le hμ.le) fun f u => ?_
    change _ ≤ C₃ * μ * e f * e u
    set Cr := centredC S τ K 1 with hCr
    have h2κ : 0 ≤ 2 / κ := div_nonneg zero_le_two hκ.le
    have t1 : ‖star f ⬝ᵥ (E *ᵥ u)‖ ≤ μ * e f * e u := hEf f u
    have t2 : ‖star f ⬝ᵥ ((Cr * D) *ᵥ u)‖ ≤ 2 / κ * e f * (Kμ * e u) := by
      rw [← Matrix.mulVec_mulVec]
      exact (hRef _ _).trans (mul_le_mul_of_nonneg_left ((heU _).trans (hDe u)) (mul_nonneg h2κ (he0 _)))
    have t3 : ‖star f ⬝ᵥ ((Cr * (N * Y)) *ᵥ u)‖ ≤ 2 / κ * e f * (Kμ * e u) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      exact (hRef _ _).trans (mul_le_mul_of_nonneg_left ((heU _).trans (hNY u)) (mul_nonneg h2κ (he0 _)))
    have t4 : ‖star f ⬝ᵥ ((E * Y) *ᵥ u)‖ ≤ μ * e f * (2 * (Kμ * e u)) := by
      rw [← Matrix.mulVec_mulVec]
      exact (hEf _ _).trans (mul_le_mul_of_nonneg_left ((heU _).trans (hYe u)) (mul_nonneg hμ.le (he0 _)))
    have hadj : ∀ Z : Matrix Λ Λ ℂ, star f ⬝ᵥ ((Wmᴴ * Z) *ᵥ u) = star (Wm *ᵥ f) ⬝ᵥ (Z *ᵥ u) := by
      intro Z
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec]
    have hWee : e (Wm *ᵥ f) ≤ 2 * (Kμ * e f) := (heU _).trans (hWe f)
    have t5 : ‖star f ⬝ᵥ ((Wmᴴ * Cr) *ᵥ u)‖ ≤ 2 / κ * (2 * (Kμ * e f)) * e u := by
      rw [hadj]
      exact (hRef _ _).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWee h2κ) (he0 _))
    have t6 : ‖star f ⬝ᵥ ((Wmᴴ * E) *ᵥ u)‖ ≤ μ * (2 * (Kμ * e f)) * e u := by
      rw [hadj]
      exact (hEf _ _).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWee hμ.le) (he0 _))
    have t7 : ‖star f ⬝ᵥ (((Sc * D)ᵀ * B * D) *ᵥ u)‖ ≤ Kμ * e f * (3 * (Kμ * e u)) := by
      have h1 : (Sc * D)ᵀ = (Sc * D)ᴴ := by
        have hDH : Dᴴ = Dᵀ := by
          ext x y
          have hQre : conj (Q y x) = Q y x := by
            rw [hQ, QD.Lib.cellAverage_eq_cplx]
            exact Complex.conj_ofReal _
          have h1re : conj ((1 : Matrix Λ Λ ℂ) y x) = (1 : Matrix Λ Λ ℂ) y x := by
            rw [Matrix.one_apply]
            split_ifs <;> simp
          change conj (D y x) = D y x
          rw [hD, hN, Matrix.smul_mul, Matrix.smul_apply, Matrix.diagonal_mul, smul_eq_mul, Matrix.sub_apply,
            map_mul, map_mul, map_sub, hQre, h1re, Complex.conj_ofReal, hw]
          simp only [Complex.conj_ofReal]
        rw [Matrix.conjTranspose_mul, Matrix.transpose_mul, hDH, hScH, hScT]
      have h2 : star f ⬝ᵥ (((Sc * D)ᵀ * B * D) *ᵥ u) = star (Sc *ᵥ (D *ᵥ f)) ⬝ᵥ (B *ᵥ (D *ᵥ u)) := by
        have e1 : ((Sc * D)ᴴ * B * D) *ᵥ u = (Sc * D)ᴴ *ᵥ (B *ᵥ (D *ᵥ u)) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        have e2 : Sc *ᵥ (D *ᵥ f) = (Sc * D) *ᵥ f := Matrix.mulVec_mulVec _ _ _
        rw [h1, e1, e2, Matrix.dotProduct_mulVec, Matrix.star_mulVec]
      rw [h2]
      refine (norm_dot_le _ _).trans (mul_le_mul (hSD f) ?_ (nm_nonneg _) (mul_nonneg hKμ0 (he0 _)))
      exact (nm_mulVec_le _ _).trans (mul_le_mul hBn (hDe u) (nm_nonneg _) (by norm_num))
    rw [hsplit]
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, dotProduct_add, dotProduct_sub]
    have n2 : ∀ p q : ℂ, ∀ x y : ℝ, ‖p‖ ≤ x → ‖q‖ ≤ y → ‖p + q‖ ≤ x + y := fun p q x y h h' =>
      (norm_add_le p q).trans (add_le_add h h')
    have n3 : ∀ p q : ℂ, ∀ x y : ℝ, ‖p‖ ≤ x → ‖q‖ ≤ y → ‖p - q‖ ≤ x + y := fun p q x y h h' =>
      (norm_sub_le p q).trans (add_le_add h h')
    refine (n2 _ _ _ _ (n2 _ _ _ _ (n2 _ _ _ _ (n2 _ _ _ _ (n3 _ _ _ _ (n2 _ _ _ _ t1 t2) t3) t4) t5) t6) t7).trans
      ?_
    have hμμ : μ * μ ≤ μ := mul_le_of_le_one_left hμ.le hμ1
    have hee : 0 ≤ e f * e u := mul_nonneg (he0 _) (he0 _)
    have hmain : μ + 2 * (2 / κ) * Kμ + 2 * μ * Kμ + (2 / κ + μ) * (2 * Kμ) + 3 * Kμ ^ 2 ≤ C₃ * μ := by
      have h1 : μ * Kμ ≤ Kμ := mul_le_of_le_one_left hKμ0 hμ1
      have h2 : Kμ ^ 2 ≤ K₁ ^ 2 * μ := by
        rw [hKμ, mul_pow, sq μ]
        exact mul_le_mul_of_nonneg_left hμμ (sq_nonneg _)
      have h3 : (2 / κ + μ) * (2 * Kμ) ≤ (2 / κ + 1) * (2 * Kμ) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h4 : C₃ * μ = μ + 2 * (2 / κ) * Kμ + 2 * Kμ + (2 / κ + 1) * (2 * Kμ) + 3 * (K₁ ^ 2 * μ) := by
        rw [hC₃, hKμ]
        ring
      rw [h4]
      linarith
    have := mul_le_mul_of_nonneg_right hmain hee
    linear_combination this
  -- the sum of the three terms
  rw [hd1]
  have h2 : (τ + η) * matOpNorm (X - K) ≤ μ := hX1
  refine (add_le_add (add_le_add (ENNReal.ofReal_le_ofReal hfirst) (ENNReal.ofReal_le_ofReal h2)) hthird).trans_eq ?_
  rw [← ENNReal.ofReal_add hμ.le hμ.le, ← ENNReal.ofReal_add (add_nonneg hμ.le hμ.le) (mul_nonneg hC₃0.le hμ.le)]
  congr 1
  ring

end QD.M9Transport.GridChange
