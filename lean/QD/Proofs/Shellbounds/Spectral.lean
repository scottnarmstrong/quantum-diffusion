module

public import QD.Proofs.Shellbounds.Matrix
public import QD.Lib.GoodHamSet
public import UnboundedSpectral.Statements.StoneFormula

/-!
# Proposition 19.4: the resolvent on a finite set of orbitals, Ward positivity, and Stieltjes inversion

proof of Proposition 19.4 ("Stieltjes inversion, as in the proof of Lemma 15.6, and polarization show that for
`v, v'` on `𝖢⁺` the restriction to `I'` of `⟨v, 𝟙_{(·)}(H) v'⟩` is `π⁻¹⟨v, Y(λ) v'⟩ dλ` with `Y(λ) = [Im G]_{𝖢⁺𝖢⁺}(λ+i0)`. As a
limit of positive matrices, `Y(λ) ⪰ 0`"). On a good matrix the entries of the resolvent on the orbitals of a finite set `P` form the
matrix `entMat P h (E, q)`, their boundary values `bvMat P h E`.
-/

@[expose] public section

open MeasureTheory UnboundedSpectral Filter Topology QD.Lib.GoodHamSet QD.Lib.ResolventLimit
open scoped Matrix InnerProductSpace ComplexOrder

namespace QD.Shellbounds

variable {M : ℕ}

/-- The orbitals of a finite set of sites. -/
def orb (P : Finset Site) : Finset (Site × Fin M) :=
  P ×ˢ Finset.univ

lemma mem_orb {P : Finset Site} (a : P × Fin M) : ((a.1.1, a.2) : Site × Fin M) ∈ orb P :=
  Finset.mem_product.2 ⟨a.1.2, Finset.mem_univ _⟩

/-- The entries of the resolvent at `E + iq` on the orbitals of `P`. -/
noncomputable def entMat (P : Finset Site) (h : Mat M) (p : ℝ × ℝ) : Matrix (P × Fin M) (P × Fin M) ℂ :=
  fun a b => ent (a.1.1, a.2) (b.1.1, b.2) h p

/-- The boundary values of the entries of the resolvent on the orbitals of `P`. -/
noncomputable def bvMat (P : Finset Site) (h : Mat M) (E : ℝ) : Matrix (P × Fin M) (P × Fin M) ℂ :=
  fun a b => bv (a.1.1, a.2) (b.1.1, b.2) h E

/-- The calculus at `s ↦ (s - z)⁻¹`. -/
noncomputable def calcRes (Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M) (z : ℂ) : Hil M →L[ℂ] Hil M :=
  Φ fun s => ((s : ℂ) - z)⁻¹

lemma inner_extend {P : Finset Site} (T : Hil M →L[ℂ] Hil M) (v v' : P × Fin M → ℂ) :
    ⟪extendCubeVec v, T (extendCubeVec v')⟫_ℂ =
      ∑ a, ∑ b, starRingEnd ℂ (v a) * v' b * ⟪basisVec a.1.1 a.2, T (basisVec b.1.1 b.2)⟫_ℂ := by
  simp only [extendCubeVec, map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- The bilinear form of the imaginary part, as a double sum. -/
lemma dot_matImPart {n : Type*} [Fintype n] (A : Matrix n n ℂ) (v v' : n → ℂ) :
    star v ⬝ᵥ (matImPart A *ᵥ v') =
      ∑ a, ∑ b, (starRingEnd ℂ (v a) * v' b * (2 * Complex.I)⁻¹) * (A a b - starRingEnd ℂ (A b a)) := by
  simp only [dotProduct, Matrix.mulVec, matImPart, Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply,
    smul_eq_mul, Finset.mul_sum, Pi.star_apply, Complex.star_def]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- The bilinear form of the imaginary part, as a sum over pairs. -/
lemma dot_matImPart' {n : Type*} [Fintype n] (A : Matrix n n ℂ) (v v' : n → ℂ) :
    star v ⬝ᵥ (matImPart A *ᵥ v') =
      ∑ p : n × n, (starRingEnd ℂ (v p.1) * v' p.2 * (2 * Complex.I)⁻¹) * (A p.1 p.2 - starRingEnd ℂ (A p.2 p.1)) := by
  rw [dot_matImPart, Fintype.sum_prod_type]

/-- **The form of Stone's formula** at a positive height is the form of the imaginary part of `entMat`. -/
lemma form_eq {P : Finset Site} {h : Mat M} (g : QD.Lib.ResolventLimit.Good h) {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M}
    (hΦ : IsBorelCalculus (hamOp h).closure Φ) (v v' : P × Fin M → ℂ) {x q : ℝ} (hq : q ≠ 0) :
    (⟪extendCubeVec v, calcRes Φ ((x : ℂ) + (q : ℂ) * Complex.I) (extendCubeVec v')⟫_ℂ -
        starRingEnd ℂ ⟪extendCubeVec v', calcRes Φ ((x : ℂ) + (q : ℂ) * Complex.I) (extendCubeVec v)⟫_ℂ) /
      (2 * Complex.I) = star v ⬝ᵥ (matImPart (entMat P h (x, q)) *ᵥ v') := by
  have he : ∀ a b : P × Fin M, ⟪basisVec a.1.1 a.2, calcRes Φ ((x : ℂ) + (q : ℂ) * Complex.I) (basisVec b.1.1 b.2)⟫_ℂ =
      entMat P h (x, q) a b := fun a b => (ent_eq g hΦ (a.1.1, a.2) (b.1.1, b.2) (p := (x, q)) hq).symm
  rw [inner_extend, inner_extend, dot_matImPart]
  simp only [he, map_sum, map_mul, Complex.conj_conj]
  conv_lhs => arg 1; arg 2; rw [Finset.sum_comm]
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [div_eq_mul_inv]
  ring

/-- **Ward positivity**: the imaginary part of the resolvent on `P` is positive semidefinite at positive heights. -/
lemma posSemidef_entMat (hSA : SelfAdjointResolvent.Stmt) {P : Finset Site} {h : Mat M}
    (g : QD.Lib.ResolventLimit.Good h) {x q : ℝ} (hq : 0 < q) : (matImPart (entMat P h (x, q))).PosSemidef := by
  obtain ⟨Φ, hΦ⟩ := g.exists_calculus
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (QD.Lib.ImaginaryTools.isHermitian_matImPart _) fun v => ?_
  rw [← form_eq g hΦ v v hq.ne']
  set z : ℂ := (x : ℂ) + (q : ℂ) * Complex.I with hz
  have hzim : z.im = q := by simp [hz]
  obtain ⟨-, -, -, hw⟩ := QD.Lib.DiagonalResolvent.calculus_resolvent hSA hΦ (z := z) (by rw [hzim]; exact hq.ne')
  set w := ⟪extendCubeVec v, calcRes Φ z (extendCubeVec v)⟫_ℂ with hwdef
  have h1 : (w - starRingEnd ℂ w) / (2 * Complex.I) = (w.im : ℂ) := by
    rw [div_eq_inv_mul, ← QD.Lib.ImaginaryTools.two_I_inv_mul w]
    rfl
  rw [h1]
  have h2 : w.im = z.im * ‖calcRes Φ z (extendCubeVec v)‖ ^ 2 := hw (extendCubeVec v)
  rw [h2, hzim]
  exact_mod_cast mul_nonneg hq.le (sq_nonneg _)

/-- **The resolvent identity on the entries**: `|G_ab(s + iη) - G_ab(E + iη)| ≤ |s - E| η⁻²`. -/
lemma norm_ent_sub_le (hSA : SelfAdjointResolvent.Stmt) {h : Mat M} (g : QD.Lib.ResolventLimit.Good h)
    (a b : Site × Fin M) {s E η : ℝ} (hη : 0 < η) :
    ‖ent a b h (s, η) - ent a b h (E, η)‖ ≤ |s - E| * (η⁻¹ * η⁻¹) := by
  obtain ⟨Φ, hΦ⟩ := g.exists_calculus
  set z : ℂ := upper s η with hz
  set w : ℂ := upper E η with hw
  have hzim : z.im = η := upper_im s η
  have hwim : w.im = η := upper_im E η
  obtain ⟨-, hnz, hid, -⟩ := QD.Lib.DiagonalResolvent.calculus_resolvent hSA hΦ (z := z) (by rw [hzim]; exact hη.ne')
  obtain ⟨-, hnw, -, -⟩ := QD.Lib.DiagonalResolvent.calculus_resolvent hSA hΦ (z := w) (by rw [hwim]; exact hη.ne')
  rw [hzim, abs_of_pos hη] at hnz
  rw [hwim, abs_of_pos hη] at hnw
  rw [ent_eq g hΦ a b (p := (s, η)) hη.ne', ent_eq g hΦ a b (p := (E, η)) hη.ne', ← inner_sub_right]
  change ‖⟪basisVec a.1 a.2, (calcRes Φ z - calcRes Φ w) (basisVec b.1 b.2)⟫_ℂ‖ ≤ _
  have hzw : z - w = ((s - E : ℝ) : ℂ) := by
    rw [hz, hw, upper, upper]
    push_cast
    ring
  have hb : ∀ c : Site × Fin M, ‖basisVec (M := M) c.1 c.2‖ = 1 := fun c => by
    rw [basisVec, lp.norm_single (by norm_num), norm_one]
  have hid' := hid w (by rw [hwim]; exact hη.ne')
  change calcRes Φ z - calcRes Φ w = (z - w) • (calcRes Φ z * calcRes Φ w) at hid'
  calc ‖⟪basisVec a.1 a.2, (calcRes Φ z - calcRes Φ w) (basisVec b.1 b.2)⟫_ℂ‖
      ≤ ‖basisVec (M := M) a.1 a.2‖ * (‖calcRes Φ z - calcRes Φ w‖ * ‖basisVec (M := M) b.1 b.2‖) :=
        (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
    _ = ‖calcRes Φ z - calcRes Φ w‖ := by rw [hb, hb, one_mul, mul_one]
    _ ≤ |s - E| * (η⁻¹ * η⁻¹) := by
        rw [hid', norm_smul, hzw, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans (mul_le_mul hnz hnw (norm_nonneg _)
          (inv_nonneg.2 hη.le))) (abs_nonneg _)

/-- **Stieltjes inversion on `P`** (proof of Proposition 19.4): with uniform boundary values on `[a, b]`, the measure
`⟨v, 𝟙_B(H) v'⟩` of a
Borel `B ⊆ [a, b]` is `π⁻¹ ∫_B ⟨v, Im G(λ+i0) v'⟩ dλ`. -/
theorem inner_indicator_eq (hSA : SelfAdjointResolvent.Stmt) (hStone : StoneFormula.Stmt) {P : Finset Site} {h : Mat M}
    (g : QD.Lib.ResolventLimit.Good h) {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} (hΦ : IsBorelCalculus (hamOp h).closure Φ)
    {a b : ℝ} (hunif : ∀ x y : P × Fin M, TendstoUniformlyOn (fun q E => entMat P h (E, q) x y) (fun E => bvMat P h E x y)
      (𝓝[>] 0) (Set.Icc a b))
    (v v' : P × Fin M → ℂ) {B : Set ℝ} (hB : MeasurableSet B) (hBsub : B ⊆ Set.Icc a b) :
    ⟪extendCubeVec v, Φ (B.indicator 1) (extendCubeVec v')⟫_ℂ =
      ((Real.pi : ℂ))⁻¹ * ∫ s in B, star v ⬝ᵥ (matImPart (bvMat P h s) *ᵥ v') := by
  have hfam : IsResolventFamily (hamOp h).closure (calcRes Φ) := fun z hz =>
    (QD.Lib.DiagonalResolvent.calculus_resolvent hSA hΦ hz).1
  set L : ℝ → ℂ := fun s => star v ⬝ᵥ (matImPart (bvMat P h s) *ᵥ v') with hL
  have hT0 : TendstoUniformlyOn (fun q x => star v ⬝ᵥ (matImPart (entMat P h (x, q)) *ᵥ v')) L (𝓝[>] 0)
      (Set.Icc a b) := by
    simp only [hL, dot_matImPart']
    exact tendstoUniformlyOn_sum_mul _ fun p => (hunif p.1 p.2).sub (tendstoUniformlyOn_conj (hunif p.2 p.1))
  have hT : TendstoUniformlyOn
      (fun (η : ℝ) (x : ℝ) =>
        (⟪extendCubeVec v, calcRes Φ ((x : ℂ) + (η : ℂ) * Complex.I) (extendCubeVec v')⟫_ℂ -
            starRingEnd ℂ ⟪extendCubeVec v', calcRes Φ ((x : ℂ) + (η : ℂ) * Complex.I) (extendCubeVec v)⟫_ℂ) /
          (2 * Complex.I)) L (𝓝[>] 0) (Set.Icc a b) := by
    refine hT0.congr (eventually_nhdsWithin_of_forall fun q hq x _ => ?_)
    exact (form_eq g hΦ v v' (ne_of_gt (Set.mem_Ioi.1 hq))).symm
  have hF : Measurable (B.indicator (1 : ℝ → ℂ)) := measurable_const.indicator hB
  have hbd : ∃ C : ℝ, ∀ s, ‖B.indicator (1 : ℝ → ℂ) s‖ ≤ C := ⟨1, fun s => by
    by_cases hs : s ∈ B
    · simp [Set.indicator_of_mem hs]
    · simp [Set.indicator_of_notMem hs]⟩
  have h0 : ∀ s, s ∉ Set.Icc a b → B.indicator (1 : ℝ → ℂ) s = 0 := fun s hs =>
    Set.indicator_of_notMem (fun h' => hs (hBsub h')) _
  rw [hStone (Hil M) (hamOp h).closure Φ hΦ (calcRes Φ) hfam (extendCubeVec v) (extendCubeVec v') a b L hT _ hF hbd h0]
  have e1 : (fun x => B.indicator (1 : ℝ → ℂ) x * L x) = B.indicator L := by
    funext x
    by_cases hx : x ∈ B
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx]
  rw [e1, integral_indicator hB, Measure.restrict_restrict hB, Set.inter_eq_left.2 hBsub]

end QD.Shellbounds
