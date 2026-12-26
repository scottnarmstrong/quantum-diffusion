module

public import QD.Proofs.IncrementsTime.Average
public import QD.Statements.M15.AvNormClaim

/-!
# Lemma 20.4: splitting at an intermediate time

Source: (Step 3): the difference between `Φ₁Φ₂` and `(Φ₁)_{≤R}(Φ₂)_{≤R}`, estimated by
stationarity (the claim `AvNormClaim`).
-/

@[expose] public section

open MeasureTheory UnboundedSpectral
open scoped InnerProductSpace ENNReal

namespace QD.IncrementsTime

open QD.Lib.ResolventLimit QD.Lib.ColumnParseval QD.Lib.MatrixCalculus

variable {M : ℕ}

/-- The indicator of the sites farther than `4R` from `x₀`. -/
noncomputable def tailW (R : ℝ) (x₀ x : Site) : ℝ :=
  if 4 * R < Site.norm (x - x₀) then 1 else 0

lemma tailW_nonneg (R : ℝ) (x₀ x : Site) : 0 ≤ tailW R x₀ x := by
  unfold tailW
  split_ifs <;> norm_num

lemma tailW_le_one (R : ℝ) (x₀ x : Site) : tailW R x₀ x ≤ 1 := by
  unfold tailW
  split_ifs <;> norm_num

lemma norm_sub_toE (x y : Site) : Site.norm (x - y) = ‖Site.toE x - Site.toE y‖ := by
  rw [Site.norm]
  congr 1
  ext i
  simp [Site.toE]

lemma mass_tail_le_one (R : ℝ) (x₀ : Site) (T : Hil M →L[ℂ] Hil M) :
    mass (tailW R x₀) x₀ T ≤ mass (fun _ => 1) x₀ T := by
  refine mul_le_mul_right (ENNReal.tsum_le_tsum fun x => ENNReal.ofReal_le_ofReal ?_) _
  exact mul_le_mul_of_nonneg_right (tailW_le_one R x₀ x) (sq_nonneg _)

/-- Far from `x₀` the weight `(1 + |x - x₀|)^{2k}` is at least `R^{2k}`. -/
lemma one_le_far (k : ℕ) {R : ℝ} (hR : 0 < R) {x₀ x : Site} (h : R ≤ Site.norm (x - x₀)) :
    1 ≤ (R ^ (2 * k))⁻¹ * wk k x₀ x := by
  rw [le_inv_mul_iff₀ (pow_pos hR _), mul_one]
  exact pow_le_pow_left₀ hR.le (h.trans (le_add_of_nonneg_left zero_le_one)) _

/-! ### Covariance -/

/-- Translating the sample and both sites does not change the blocks, on the good matrices. -/
def Shifty (T : Cond × Mat M → Hil M →L[ℂ] Hil M) : Prop :=
  ∀ (v : Site) (s : Cond × Mat M), QD.Lib.ResolventLimit.Good s.2 → ∀ (x y : Site) (o o' : Fin M),
    ent (T (translate v s.1, shiftH v s.2)) (x, o) (y, o') = ent (T s) (x + v, o) (y + v, o')

lemma shifty_psi {f : ℝ → ℂ} (hf : Continuous f) (hc : HasCompactSupport f) :
    Shifty (M := M) fun s => psi s.2 f :=
  fun v _ g x y o o' => psi_shift g v hf hc x y o o'

lemma shifty_one : Shifty (M := M) fun _ => 1 := by
  intro v s _ x y o o'
  change ⟪basisVec x o, basisVec y o'⟫_ℂ = ⟪basisVec (x + v) o, basisVec (y + v) o'⟫_ℂ
  rw [← reindexHil_symm_basis v x o, ← reindexHil_symm_basis v y o']
  exact ((reindexHil (shiftIdx M v)).symm.inner_map_map _ _).symm

lemma Shifty.sub {T T' : Cond × Mat M → Hil M →L[ℂ] Hil M} (h : Shifty T) (h' : Shifty T') :
    Shifty fun s => T s - T' s := by
  intro v s g x y o o'
  have k := h v s g x y o o'
  have k' := h' v s g x y o o'
  simp only [ent, sub_apply, inner_sub_right] at k k' ⊢
  rw [k, k']

/-! ### The splitting -/

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {c : Ω → Cond} {H : Ω → Mat M}

/-- The column of a bounded measurable random operator has a finite average. -/
lemma fin_column {X : Ω → Hil M →L[ℂ] Hil M} (hX : EntryMeasurable X) {B : ℝ} (hB : ∀ w, ‖X w‖ ≤ B) (y : Site) :
    Integrable (fun w => (M : ℝ)⁻¹ * ∑' x : Site, hsNorm (siteBlock M (X w) x y) ^ 2) P ∧
      ∫⁻ w, mass (fun _ => 1) y (X w) ∂P =
        ENNReal.ofReal (∫ w, (M : ℝ)⁻¹ * ∑' x : Site, hsNorm (siteBlock M (X w) x y) ^ 2 ∂P) := by
  have hm : Measurable fun w => (M : ℝ)⁻¹ * ∑' x : Site, hsNorm (siteBlock M (X w) x y) ^ 2 :=
    (Measurable.tsum fun x => measurable_hsNorm_sq hX x y).const_mul _
  have h0 : ∀ w, 0 ≤ (M : ℝ)⁻¹ * ∑' x : Site, hsNorm (siteBlock M (X w) x y) ^ 2 := fun w =>
    mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (tsum_nonneg fun _ => sq_nonneg _)
  have hi : Integrable (fun w => (M : ℝ)⁻¹ * ∑' x : Site, hsNorm (siteBlock M (X w) x y) ^ 2) P := by
    refine Integrable.of_bound hm.aestronglyMeasurable (B ^ 2) (ae_of_all _ fun w => ?_)
    rw [Real.norm_of_nonneg (h0 w)]
    exact (column_le (X w) y).trans (pow_le_pow_left₀ (norm_nonneg _) (hB w) 2)
  refine ⟨hi, ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h0)]
  exact lintegral_congr fun w => mass_eq_ofReal y (X w)

/-- **Splitting** (proof of Lemma 20.4), for two bounded covariant random operators. -/
lemma split_ops (hAv : QD.AvNormClaim.Stmt)
    {μc : Measure Cond} {cstar : ℝ} {Rdep : ℕ} (hlaw : IsAdmissibleLaw μc cstar Rdep) (hmap : P.map c = μc)
    (hH : IsConditionalHamiltonian M P c H) (hgood : ∀ᵐ w ∂P, QD.Lib.ResolventLimit.Good (H w))
    {Kc : ℝ} (hKc : 0 ≤ Kc) (hcut : ∀ (M : ℕ) (R : ℝ) (T : Hil M →L[ℂ] Hil M), ∃ C : Hil M →L[ℂ] Hil M,
      ‖C‖ ≤ Kc * ‖T‖ ∧ ∀ a b : Site × Fin M, ent C a b = (cutW R a.1 b.1 : ℂ) * ent T a b)
    (Φ₁ Φ₂ : Cond × Mat M → Hil M →L[ℂ] Hil M) (mΦ₁ : EntryMeasurable Φ₁) (mΦ₂ : EntryMeasurable Φ₂) (sΦ₁ : Shifty Φ₁)
    (sΦ₂ : Shifty Φ₂) {b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (nΦ₁ : ∀ s, ‖Φ₁ s‖ ≤ b₁)
    (nΦ₂ : ∀ s, ‖Φ₂ s‖ ≤ b₂) (k : ℕ) {R : ℝ} (hR : 0 < R) (x₀ : Site) :
    ∫⁻ w, mass (tailW R x₀) x₀ (Φ₁ (c w, H w) ∘L Φ₂ (c w, H w)) ∂P ≤ ENNReal.ofReal (2 * (R ^ (2 * k))⁻¹) *
      (ENNReal.ofReal (b₂ ^ 2) * ∫⁻ w, mass (wk k 0) 0 (Φ₁ (c w, H w)) ∂P +
        ENNReal.ofReal ((Kc * b₁) ^ 2) * ∫⁻ w, mass (wk k 0) 0 (Φ₂ (c w, H w)) ∂P) := by
  let smp : Ω → Cond × Mat M := fun w => (c w, H w)
  change ∫⁻ w, mass (tailW R x₀) x₀ (Φ₁ (smp w) ∘L Φ₂ (smp w)) ∂P ≤ ENNReal.ofReal (2 * (R ^ (2 * k))⁻¹) *
    (ENNReal.ofReal (b₂ ^ 2) * ∫⁻ w, mass (wk k 0) 0 (Φ₁ (smp w)) ∂P +
      ENNReal.ofReal ((Kc * b₁) ^ 2) * ∫⁻ w, mass (wk k 0) 0 (Φ₂ (smp w)) ∂P)
  have hsm : Measurable smp := hH.1.prodMk hH.2.1
  choose C₁ hC₁n hC₁e using fun s => hcut M R (Φ₁ s)
  choose C₂ hC₂n hC₂e using fun s => hcut M R (Φ₂ s)
  have mC₁ : EntryMeasurable C₁ := fun a b => by
    change Measurable fun s => ent (C₁ s) a b
    simp only [hC₁e]
    exact (mΦ₁ a b).const_mul _
  have mC₂ : EntryMeasurable C₂ := fun a b => by
    change Measurable fun s => ent (C₂ s) a b
    simp only [hC₂e]
    exact (mΦ₂ a b).const_mul _
  obtain ⟨D₁, hD₁⟩ : ∃ D : Cond × Mat M → Hil M →L[ℂ] Hil M, ∀ s, D s = Φ₁ s - C₁ s := ⟨_, fun _ => rfl⟩
  obtain ⟨D₂, hD₂⟩ : ∃ D : Cond × Mat M → Hil M →L[ℂ] Hil M, ∀ s, D s = Φ₂ s - C₂ s := ⟨_, fun _ => rfl⟩
  have eD₁ : D₁ = fun s => Φ₁ s - C₁ s := funext hD₁
  have eD₂ : D₂ = fun s => Φ₂ s - C₂ s := funext hD₂
  have mD₁ : EntryMeasurable D₁ := by
    rw [eD₁]
    exact entryMeas_sub mΦ₁ mC₁
  have mD₂ : EntryMeasurable D₂ := by
    rw [eD₂]
    exact entryMeas_sub mΦ₂ mC₂
  obtain ⟨A, hAd⟩ : ∃ A : Cond × Mat M → Hil M →L[ℂ] Hil M, ∀ s, A s = D₁ s ∘L Φ₂ s := ⟨_, fun _ => rfl⟩
  obtain ⟨B, hBd⟩ : ∃ B : Cond × Mat M → Hil M →L[ℂ] Hil M, ∀ s, B s = C₁ s ∘L D₂ s := ⟨_, fun _ => rfl⟩
  have eA : A = fun s => D₁ s ∘L Φ₂ s := funext hAd
  have eB : B = fun s => C₁ s ∘L D₂ s := funext hBd
  have mA : EntryMeasurable A := by
    rw [eA]
    exact mD₁.comp mΦ₂
  have mB : EntryMeasurable B := by
    rw [eB]
    exact mC₁.comp mD₂
  have nC₁ : ∀ s, ‖C₁ s‖ ≤ Kc * b₁ := fun s => (hC₁n s).trans (mul_le_mul_of_nonneg_left (nΦ₁ s) hKc)
  have nC₂ : ∀ s, ‖C₂ s‖ ≤ Kc * b₂ := fun s => (hC₂n s).trans (mul_le_mul_of_nonneg_left (nΦ₂ s) hKc)
  have nD₁ : ∀ s, ‖D₁ s‖ ≤ b₁ + Kc * b₁ := fun s => by
    rw [hD₁]
    exact (norm_sub_le _ _).trans (add_le_add (nΦ₁ s) (nC₁ s))
  have nD₂ : ∀ s, ‖D₂ s‖ ≤ b₂ + Kc * b₂ := fun s => by
    rw [hD₂]
    exact (norm_sub_le _ _).trans (add_le_add (nΦ₂ s) (nC₂ s))
  have nA : ∀ s, ‖A s‖ ≤ (b₁ + Kc * b₁) * b₂ := fun s => by
    rw [hAd]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (nD₁ s) (nΦ₂ s) (norm_nonneg _) ((norm_nonneg _).trans (nD₁ s)))
  have nB : ∀ s, ‖B s‖ ≤ Kc * b₁ * (b₂ + Kc * b₂) := fun s => by
    rw [hBd]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (nC₁ s) (nD₂ s) (norm_nonneg _) (mul_nonneg hKc hb₁))
  have sC₁ : Shifty C₁ := fun v s g x y o o' => by
    rw [hC₁e, hC₁e, sΦ₁ v s g, cutW_shift]
  have sC₂ : Shifty C₂ := fun v s g x y o o' => by
    rw [hC₂e, hC₂e, sΦ₂ v s g, cutW_shift]
  have sD₁ : Shifty D₁ := by
    rw [eD₁]
    exact sΦ₁.sub sC₁
  have sD₂ : Shifty D₂ := by
    rw [eD₂]
    exact sΦ₂.sub sC₂
  obtain ⟨-, -, hcc, hd⟩ := hAv μc cstar Rdep hlaw M Ω P c H inferInstance hmap hH
  have cov : ∀ T : Cond × Mat M → Hil M →L[ℂ] Hil M, Shifty T → ∃ θ : Site → ℂ, (∀ v, ‖θ v‖ = 1) ∧
      ∀ v : Site, ∀ᵐ w ∂P, ∀ x y : Site,
        siteBlock M (T (translate v (smp w).1, fun a b => (smp w).2 (a.1 + v, a.2) (b.1 + v, b.2))) x y =
          θ v • siteBlock M (T (smp w)) (x + v) (y + v) := by
    intro T hT
    refine ⟨fun _ => 1, fun _ => norm_one, fun v => hgood.mono fun w g x y => ?_⟩
    rw [one_smul]
    ext o o'
    exact hT v (smp w) g x y o o'
  have fin : ∀ T : Cond × Mat M → Hil M →L[ℂ] Hil M, EntryMeasurable T → ∀ K : ℝ, (∀ s, ‖T s‖ ≤ K) → ∀ y : Site,
      Integrable (fun w => (M : ℝ)⁻¹ * ∑' x : Site, hsNorm (siteBlock M (T (smp w)) x y) ^ 2) P ∧
      ∫⁻ w, mass (fun _ => 1) y (T (smp w)) ∂P =
        ENNReal.ofReal (∫ w, (M : ℝ)⁻¹ * ∑' x : Site, hsNorm (siteBlock M (T (smp w)) x y) ^ 2 ∂P) :=
    fun T hT K hK y => fin_column (fun a b => (hT a b).comp hsm) (fun w => hK (smp w)) y
  have finAt : ∀ T : Cond × Mat M → Hil M →L[ℂ] Hil M, EntryMeasurable T → ∀ K : ℝ, (∀ s, ‖T s‖ ≤ K) →
      (∀ᵐ w ∂P, Summable fun x : Site => hsNorm (siteBlock M (T (smp w)) x 0) ^ 2) ∧
        Integrable (fun w => (M : ℝ)⁻¹ * ∑' x : Site, hsNorm (siteBlock M (T (smp w)) x 0) ^ 2) P :=
    fun T hT K hK => ⟨ae_of_all _ fun w => summable_column _ _, (fin T hT K hK 0).1⟩
  -- the columns of `A` and `B` at `x₀` are those at `0`
  have colx : ∀ T : Cond × Mat M → Hil M →L[ℂ] Hil M, EntryMeasurable T → Shifty T → ∀ K : ℝ, (∀ s, ‖T s‖ ≤ K) →
      ∫⁻ w, mass (fun _ => 1) x₀ (T (smp w)) ∂P = ENNReal.ofReal (avNormSq P fun w => T (smp w)) := by
    intro T hT hsT K hK
    have k := ((hcc T (fun x y => measurable_siteBlock hT x y) (cov T hsT) (finAt T hT K hK)).1 x₀).2
    rw [(fin T hT K hK x₀).2]
    exact congrArg ENNReal.ofReal k
  have av0 : ∀ T : Cond × Mat M → Hil M →L[ℂ] Hil M, EntryMeasurable T → ∀ K : ℝ, (∀ s, ‖T s‖ ≤ K) →
      ENNReal.ofReal (avNormSq P fun w => T (smp w)) = ∫⁻ w, mass (fun _ => 1) 0 (T (smp w)) ∂P :=
    fun T hT K hK => (fin T hT K hK 0).2.symm
  have avn : ∀ T : Cond × Mat M → Hil M →L[ℂ] Hil M, 0 ≤ avNormSq P fun w => T (smp w) := fun T =>
    integral_nonneg fun _ => mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (tsum_nonneg fun _ => sq_nonneg _)
  have sq_le : ∀ {x y b : ℝ}, 0 ≤ x → 0 ≤ y → √x ≤ b * √y → x ≤ b ^ 2 * y := by
    intro x y b hx hy h
    have k := pow_le_pow_left₀ (Real.sqrt_nonneg x) h 2
    rwa [mul_pow, Real.sq_sqrt hx, Real.sq_sqrt hy] at k
  have one_meas : EntryMeasurable (fun _ : Cond × Mat M => (1 : Hil M →L[ℂ] Hil M)) := fun _ _ => measurable_const
  have one_norm : ‖(1 : Hil M →L[ℂ] Hil M)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have avA : avNormSq P (fun w => A (smp w)) ≤ b₂ ^ 2 * avNormSq P fun w => D₁ (smp w) := by
    have e3 : (fun s => (1 : Hil M →L[ℂ] Hil M) ∘L D₁ s ∘L Φ₂ s) = A := funext fun s => by
      rw [hAd]
      rfl
    have k := (hd (fun _ => 1) D₁ Φ₂ 1 b₂ (fun x y => measurable_siteBlock one_meas x y)
      (fun x y => measurable_siteBlock mD₁ x y) (fun x y => measurable_siteBlock mΦ₂ x y)
      (cov (fun _ => 1) shifty_one) (cov D₁ sD₁) (cov Φ₂ sΦ₂) (ae_of_all _ fun _ => one_norm)
      (ae_of_all _ fun w => nΦ₂ (smp w)) (finAt D₁ mD₁ _ nD₁)).2
    rw [one_mul] at k
    have k' : √(avNormSq P fun w => A (smp w)) ≤ b₂ * √(avNormSq P fun w => D₁ (smp w)) := by
      rw [← e3]
      exact k
    exact sq_le (avn A) (avn D₁) k'
  have avB : avNormSq P (fun w => B (smp w)) ≤ (Kc * b₁) ^ 2 * avNormSq P fun w => D₂ (smp w) := by
    have e3 : (fun s => C₁ s ∘L D₂ s ∘L (1 : Hil M →L[ℂ] Hil M)) = B := funext fun s => by
      rw [hBd]
      rfl
    have k := (hd C₁ D₂ (fun _ => 1) (Kc * b₁) 1 (fun x y => measurable_siteBlock mC₁ x y)
      (fun x y => measurable_siteBlock mD₂ x y) (fun x y => measurable_siteBlock one_meas x y)
      (cov C₁ sC₁) (cov D₂ sD₂) (cov (fun _ => 1) shifty_one) (ae_of_all _ fun w => nC₁ (smp w))
      (ae_of_all _ fun _ => one_norm) (finAt D₂ mD₂ _ nD₂)).2
    rw [mul_one] at k
    have k' : √(avNormSq P fun w => B (smp w)) ≤ Kc * b₁ * √(avNormSq P fun w => D₂ (smp w)) := by
      rw [← e3]
      exact k
    exact sq_le (avn B) (avn D₂) k'
  have sAB : Shifty A ∧ Shifty B := by
    have key : ∀ T T' : Cond × Mat M → Hil M →L[ℂ] Hil M, Shifty T → Shifty T' →
        EntryMeasurable T → EntryMeasurable T' → Shifty fun s => T s ∘L T' s := by
      intro T T' hT hT' _ _ v s g x y o o'
      have g' : QD.Lib.ResolventLimit.Good (shiftH v s.2) := QD.Lib.GoodShift.good_translate g v
      have e := hasSum_ent_comp (T (translate v s.1, shiftH v s.2)) (T' (translate v s.1, shiftH v s.2))
        (x, o) (y, o')
      have e' := hasSum_ent_comp (T s) (T' s) (x + v, o) (y + v, o')
      rw [← (shiftIdx M v).hasSum_iff] at e'
      refine e.unique (e'.congr_fun fun d => ?_)
      obtain ⟨z, p⟩ := d
      change _ = ent (T' s) (z + v, p) (y + v, o') * ent (T s) (x + v, o) (z + v, p)
      rw [hT' v s g, hT v s g]
    rw [eA, eB]
    exact ⟨key _ _ sD₁ sΦ₂ mD₁ mΦ₂, key _ _ sC₁ sD₂ mC₁ mD₂⟩
  -- the cut operators
  have cutcol : ∀ (Φ C : Cond × Mat M → Hil M →L[ℂ] Hil M),
      (∀ s a b, ent (C s) a b = (cutW R a.1 b.1 : ℂ) * ent (Φ s) a b) → ∀ s,
      mass (fun _ => 1) 0 (Φ s - C s) ≤ ENNReal.ofReal (R ^ (2 * k))⁻¹ * mass (wk k 0) 0 (Φ s) := by
    intro Φ C hC s
    unfold mass
    rw [mul_left_comm, ← ENNReal.tsum_mul_left (a := ENNReal.ofReal (R ^ (2 * k))⁻¹)]
    refine mul_le_mul_right (ENNReal.tsum_le_tsum fun x => ?_) _
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 (pow_nonneg hR.le _)), one_mul]
    refine ENNReal.ofReal_le_ofReal ?_
    have hent : ∀ o o' : Fin M, ent (Φ s - C s) (x, o) (0, o') =
        ((1 - cutW R x 0 : ℝ) : ℂ) * ent (Φ s) (x, o) (0, o') := by
      intro o o'
      have e : ent (Φ s - C s) (x, o) (0, o') = ent (Φ s) (x, o) (0, o') - ent (C s) (x, o) (0, o') := by
        simp only [ent, sub_apply, inner_sub_right]
      rw [e, hC]
      push_cast
      ring
    have hw : 0 ≤ (R ^ (2 * k))⁻¹ * wk k 0 x :=
      mul_nonneg (inv_nonneg.2 (pow_nonneg hR.le _)) (zero_le_one.trans (one_le_wk k 0 x))
    rw [← mul_assoc]
    by_cases hx : ‖Site.toE x - Site.toE 0‖ ≤ R
    · have e0 : hsNorm (siteBlock M (Φ s - C s) x 0) ^ 2 = 0 := by
        simp only [hsNorm_siteBlock_sq, inner_eq_ent, hent, cutW_eq_one hR hx, sub_self, Complex.ofReal_zero, zero_mul, norm_zero,
          ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]
      rw [e0]
      exact mul_nonneg hw (sq_nonneg _)
    · have h1 : hsNorm (siteBlock M (Φ s - C s) x 0) ^ 2 ≤ hsNorm (siteBlock M (Φ s) x 0) ^ 2 := by
        simp only [hsNorm_siteBlock_sq, inner_eq_ent]
        refine Finset.sum_le_sum fun o _ => Finset.sum_le_sum fun o' _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        rw [hent, norm_mul, Complex.norm_real]
        refine mul_le_of_le_one_left (norm_nonneg _) ?_
        have m := cutW_mem R x 0
        rw [Real.norm_of_nonneg (by linarith only [m.2])]
        linarith only [m.1]
      have h2 : 1 ≤ (R ^ (2 * k))⁻¹ * wk k 0 x := by
        refine one_le_far k hR ?_
        rw [norm_sub_toE]
        exact (not_le.1 hx).le
      exact h1.trans (le_mul_of_one_le_left (sq_nonneg _) h2)
  have cutint : ∀ (Φ C : Cond × Mat M → Hil M →L[ℂ] Hil M), EntryMeasurable Φ →
      (∀ s a b, ent (C s) a b = (cutW R a.1 b.1 : ℂ) * ent (Φ s) a b) →
      ∫⁻ w, mass (fun _ => 1) 0 (Φ (smp w) - C (smp w)) ∂P ≤
        ENNReal.ofReal (R ^ (2 * k))⁻¹ * ∫⁻ w, mass (wk k 0) 0 (Φ (smp w)) ∂P := by
    intro Φ C _ hC
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono fun w => cutcol Φ C hC (smp w)
  -- the far column of the product
  have far : ∀ w, mass (tailW R x₀) x₀ (Φ₁ (smp w) ∘L Φ₂ (smp w)) ≤
      ENNReal.ofReal 2 * (mass (fun _ => 1) x₀ (A (smp w)) + mass (fun _ => 1) x₀ (B (smp w))) := by
    intro w
    refine mass_le_two zero_le_two (fun _ => zero_le_one) (fun _ => zero_le_one) fun x => ?_
    rw [one_mul, one_mul]
    unfold tailW
    split_ifs with hx
    swap
    · rw [zero_mul]
      exact mul_nonneg zero_le_two (add_nonneg (sq_nonneg _) (sq_nonneg _))
    rw [one_mul]
    refine hsNorm_sq_le_two fun o o' => ?_
    have hzero : ent (C₁ (smp w) ∘L C₂ (smp w)) (x, o) (x₀, o') = 0 := by
      refine (hasSum_ent_comp (C₁ (smp w)) (C₂ (smp w)) (x, o) (x₀, o')).unique
        (hasSum_zero.congr_fun fun d => ?_)
      rw [hC₁e, hC₂e]
      by_cases k1 : cutW R x d.1 = 0
      · rw [k1, Complex.ofReal_zero, zero_mul, mul_zero]
      by_cases k2 : cutW R d.1 x₀ = 0
      · rw [k2, Complex.ofReal_zero, zero_mul, zero_mul]
      have d1 := lt_of_cutW_ne_zero hR k1
      have d2 := lt_of_cutW_ne_zero hR k2
      rw [norm_sub_toE] at hx
      have t := norm_sub_le_norm_sub_add_norm_sub (Site.toE x) (Site.toE d.1) (Site.toE x₀)
      exact absurd hx (not_lt.2 (by linarith only [d1, d2, t]))
    have hsum : Φ₁ (smp w) ∘L Φ₂ (smp w) = A (smp w) + B (smp w) + C₁ (smp w) ∘L C₂ (smp w) := by
      simp only [hAd, hBd, hD₁, hD₂, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
      abel
    have e : ent (Φ₁ (smp w) ∘L Φ₂ (smp w)) (x, o) (x₀, o') =
        ent (A (smp w)) (x, o) (x₀, o') + ent (B (smp w)) (x, o) (x₀, o') := by
      have e0 : ∀ T T' : Hil M →L[ℂ] Hil M, ent (T + T') (x, o) (x₀, o') =
          ent T (x, o) (x₀, o') + ent T' (x, o) (x₀, o') := fun T T' => by
        simp only [ent, add_apply, inner_add_right]
      rw [hsum, e0, e0, hzero, add_zero]
    rw [e]
    exact norm_add_le _ _
  have hIA : ∫⁻ w, mass (fun _ => 1) x₀ (A (smp w)) ∂P ≤
      ENNReal.ofReal (b₂ ^ 2) * (ENNReal.ofReal (R ^ (2 * k))⁻¹ * ∫⁻ w, mass (wk k 0) 0 (Φ₁ (smp w)) ∂P) := by
    rw [colx A mA sAB.1 _ nA]
    refine (ENNReal.ofReal_le_ofReal avA).trans ?_
    rw [ENNReal.ofReal_mul (sq_nonneg _), av0 D₁ mD₁ _ nD₁]
    rw [eD₁]
    exact mul_le_mul_right (cutint Φ₁ C₁ mΦ₁ hC₁e) _
  have hIB : ∫⁻ w, mass (fun _ => 1) x₀ (B (smp w)) ∂P ≤
      ENNReal.ofReal ((Kc * b₁) ^ 2) *
        (ENNReal.ofReal (R ^ (2 * k))⁻¹ * ∫⁻ w, mass (wk k 0) 0 (Φ₂ (smp w)) ∂P) := by
    rw [colx B mB sAB.2 _ nB]
    refine (ENNReal.ofReal_le_ofReal avB).trans ?_
    rw [ENNReal.ofReal_mul (sq_nonneg _), av0 D₂ mD₂ _ nD₂]
    rw [eD₂]
    exact mul_le_mul_right (cutint Φ₂ C₂ mΦ₂ hC₂e) _
  refine (lintegral_mono far).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_add_left (measurable_mass (T := fun w => A (smp w)) (fun a b => (mA a b).comp hsm) _ _)]
  refine (mul_le_mul_right (add_le_add hIA hIB) _).trans_eq ?_
  rw [ENNReal.ofReal_mul zero_le_two]
  ring

/-- **Splitting** for two functions of `H`. -/
lemma split_le (hA : BorelCalculusAlgebra.Stmt) (hAv : QD.AvNormClaim.Stmt)
    {μc : Measure Cond} {cstar : ℝ} {Rdep : ℕ} (hlaw : IsAdmissibleLaw μc cstar Rdep) (hmap : P.map c = μc)
    (hH : IsConditionalHamiltonian M P c H) (hgood : ∀ᵐ w ∂P, QD.Lib.ResolventLimit.Good (H w))
    {Kc : ℝ} (hKc : 0 ≤ Kc) (hcut : ∀ (M : ℕ) (R : ℝ) (T : Hil M →L[ℂ] Hil M), ∃ C : Hil M →L[ℂ] Hil M,
      ‖C‖ ≤ Kc * ‖T‖ ∧ ∀ a b : Site × Fin M, ent C a b = (cutW R a.1 b.1 : ℂ) * ent T a b)
    {g₁ g₂ : ℝ → ℂ} (hc₁ : Continuous g₁) (hs₁ : HasCompactSupport g₁) (hc₂ : Continuous g₂)
    (hs₂ : HasCompactSupport g₂) {b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (h₁ : ∀ s, ‖g₁ s‖ ≤ b₁)
    (h₂ : ∀ s, ‖g₂ s‖ ≤ b₂) (k : ℕ) {R : ℝ} (hR : 0 < R) (x₀ : Site) :
    ∫⁻ w, mass (tailW R x₀) x₀ (psi (H w) (g₁ * g₂)) ∂P ≤ ENNReal.ofReal (2 * (R ^ (2 * k))⁻¹) *
      (ENNReal.ofReal (b₂ ^ 2) * ∫⁻ w, mass (wk k 0) 0 (psi (H w) g₁) ∂P +
        ENNReal.ofReal ((Kc * b₁) ^ 2) * ∫⁻ w, mass (wk k 0) 0 (psi (H w) g₂) ∂P) := by
  have hB₁ := bdd_of_compact hc₁ hs₁
  have hB₂ := bdd_of_compact hc₂ hs₂
  have m := split_ops (P := P) (c := c) (H := H) hAv hlaw hmap hH hgood hKc hcut (fun s => psi s.2 g₁)
    (fun s => psi s.2 g₂) (fun a b => (wmeas_psi hc₁ hs₁ a b).comp measurable_snd)
    (fun a b => (wmeas_psi hc₂ hs₂ a b).comp measurable_snd) (shifty_psi hc₁ hs₁) (shifty_psi hc₂ hs₂) hb₁
    (fun s => psi_norm hA hB₁.1 hb₁ h₁ s.2) (fun s => psi_norm hA hB₂.1 hb₂ h₂ s.2) k hR x₀
  simp only [psi_mul hA hB₁ hB₂] at m
  exact m

end QD.IncrementsTime
