module

public import QD.Lib.StatLattice

/-!
# Library: the bounds (16.18) on the stationary space (proof of Proposition 16.1)

"The bounds (16.18) pass to the stationary space … The same argument with two fields gives self-adjointness": from the
facts of `EllipticClaim` at the samples with (C3), the invariance of the law of the inputs under the translations and the
square
integrability of `B_J F`, the stationary form `⟨F, B_J G⟩_st` is symmetric, `c_*/2`-coercive and bounded by `2`
(`formSetting_of_avg`, `avgSetting_of`). Hence `‖B_J F‖_st ≤ 2‖F‖_st` (`stNorm_statApply_le`) and
`‖(Id - 4B_J/(4 + c_*))F‖_st ≤ q‖F‖_st` with `q = (4 - c_*)/(4 + c_*)` (`stNorm_contract_le`). The averaging argument is moved
unchanged from the proof of Proposition 16.1, for Lemma 16.9.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace QD.Lib.HomogStat

open QD.Lib.StatField QD.Lib.StatLattice

variable {M : ℕ} {P : Measure (Input M)} {sol : UpperSolMap M} {E J : ℝ} {N : ℕ} {c ε : ℝ}

/-- The stationary form is coercive with constant `c`, bounded by `2` and symmetric on square integrable fields. -/
structure FormSetting (P : Measure (Input M)) (sol : UpperSolMap M) (E J : ℝ) (N : ℕ) (c : ℝ) : Prop
    extends RowSetting P sol E J N where
  pos : 0 < c
  coer : ∀ F, L2Field P F → c * stInner P F F ≤ bform sol E J P F F
  bdd : ∀ F, L2Field P F → bform sol E J P F F ≤ 2 * stInner P F F
  symm : ∀ F G, L2Field P F → L2Field P G → bform sol E J P F G = bform sol E J P G F

/-- The hypotheses of the averaging argument: the row setting, `N ≥ 1`, the facts of `EllipticClaim` at almost every sample
with
translation covariance of the entries, and `0 ≤ c_{0,e_i} ≤ 1` almost surely. -/
structure AvgSetting (P : Measure (Input M)) (sol : UpperSolMap M) (E J : ℝ) (N : ℕ) (c ε : ℝ) : Prop
    extends RowSetting P sol E J N where
  one_le : 1 ≤ N
  good : ∀ᵐ ω ∂P, SampleOK sol E J N c ε ω ∧
    ∀ z x a y b, statKernel sol E J (inputShift z ω) x a y b = statKernel sol E J ω (x + z) a (y + z) b
  cond : ∀ᵐ ω ∂P, ∀ i, 0 ≤ ω.1 0 i ∧ ω.1 0 i ≤ 1

lemma integral_shift_sum (hsh : ∀ z, MeasurePreserving (inputShift z) P P) (T : Finset Site) {h : Input M → ℝ}
    (hh : Integrable h P) :
    Integrable (fun ω => ∑ x ∈ T, h (inputShift x ω)) P ∧
      ∫ ω, ∑ x ∈ T, h (inputShift x ω) ∂P = T.card * ∫ ω, h ω ∂P := by
  have hi : ∀ x, Integrable (fun ω => h (inputShift x ω)) P := fun x => (hsh x).integrable_comp_of_integrable hh
  refine ⟨integrable_finsetSum _ fun x _ => hi x, ?_⟩
  rw [integral_finsetSum _ fun x _ => hi x,
    Finset.sum_congr rfl fun x _ => (hsh x).integral_comp (shiftEquiv x).measurableEmbedding h, Finset.sum_const,
    nsmul_eq_mul]

/-! ### The ratio of volumes -/

/-- `|[-k, k]³|`. -/
noncomputable def ocard (k : ℕ) : ℝ := ((sbox k).card : ℝ)

/-- The relative volume `(|Λ| - |Λ°|)/|Λ|` of the boundary strip. -/
noncomputable def delta (N k : ℕ) : ℝ := (ocard (k + N) - ocard k) / ocard (k + N)

lemma card_eq (k : ℕ) : ((sbox k).card : ℝ) = ocard k :=
  rfl

lemma ocard_eq (k : ℕ) : ocard k = (2 * (k : ℝ) + 1) ^ 3 := by
  rw [ocard, sbox_card]
  push_cast
  ring

lemma ocard_pos (k : ℕ) : 0 < ocard k := by
  rw [ocard_eq]
  positivity

lemma delta_pos (hN : 1 ≤ N) (k : ℕ) : 0 < delta N k := by
  refine div_pos ?_ (ocard_pos _)
  rw [ocard_eq, ocard_eq, sub_pos]
  have : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : 2 * (k : ℝ) + 1 < 2 * ((k + N : ℕ) : ℝ) + 1 := by push_cast; linarith
  exact pow_lt_pow_left₀ h1 (by positivity) three_ne_zero

lemma ratio_tendsto (N : ℕ) : Tendsto (fun k => ocard k / ocard (k + N)) atTop (𝓝 1) := by
  have h : Tendsto (fun k : ℕ => (2 * (N : ℝ)) / (2 * (k : ℝ) + 2 * N + 1)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun k => ?_) tendsto_natCast_atTop_atTop)
    have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
    have := (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
    linarith
  have h2 := (tendsto_const_nhds (x := (1 : ℝ)).sub h).pow 3
  rw [sub_zero, one_pow] at h2
  refine h2.congr fun k => ?_
  have hk : (0 : ℝ) < 2 * (k : ℝ) + 2 * N + 1 := by positivity
  rw [ocard_eq, ocard_eq, ← div_pow]
  congr 1
  push_cast
  field_simp
  ring

lemma delta_tendsto (N : ℕ) : Tendsto (fun k => 2 * √(delta N k)) atTop (𝓝 0) := by
  have h : Tendsto (fun k => delta N k) atTop (𝓝 0) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub (ratio_tendsto N)
    rw [sub_self] at this
    refine this.congr fun k => ?_
    rw [delta, sub_div, div_self (ocard_pos _).ne']
  have h2 := ((Real.continuous_sqrt.tendsto 0).comp h).const_mul 2
  rw [Real.sqrt_zero, mul_zero] at h2
  exact h2

lemma lim_ge {X Y Z : ℝ} {r e : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 1)) (he : Tendsto e atTop (𝓝 0))
    (h : ∀ k, Y ≤ r k * X + e k * Z) : Y ≤ X := by
  have := (hr.mul_const X).add (he.mul_const Z)
  rw [one_mul, zero_mul, add_zero] at this
  exact ge_of_tendsto' this h

lemma lim_le {X Y Z : ℝ} {r e : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 1)) (he : Tendsto e atTop (𝓝 0))
    (h : ∀ k, r k * X ≤ Y + e k * Z) : X ≤ Y := by
  have := (hr.mul_const X).sub (he.mul_const Z)
  rw [one_mul, zero_mul, sub_zero] at this
  exact le_of_tendsto' this fun k => by linarith [h k]

/-- With `t = δ^{-1/2}` the boundary terms `t⁻¹|Λ| + t|Λ \ Λ°|` are `2√δ |Λ|`. -/
private lemma strip_add (hN : 1 ≤ N) (k : ℕ) (a b : ℝ) :
    (a + 1 / (1 / √(delta N k))) * ocard (k + N) * b + 1 / √(delta N k) * (ocard (k + N) - ocard k) * b =
      (a + 2 * √(delta N k)) * ocard (k + N) * b := by
  have hd := delta_pos hN k
  have e1 : (ocard (k + N) - ocard k) = delta N k * ocard (k + N) := by
    rw [delta]
    field_simp [(ocard_pos (k + N)).ne']
  have e2 : 1 / √(delta N k) * delta N k = √(delta N k) := by
    rw [one_div, ← div_eq_inv_mul, Real.div_sqrt]
  rw [one_div_one_div, e1, ← mul_assoc (1 / √(delta N k)), e2]
  ring

private lemma strip_sub (hN : 1 ≤ N) (k : ℕ) (a b : ℝ) :
    (a - 1 / (1 / √(delta N k))) * ocard (k + N) * b - 1 / √(delta N k) * (ocard (k + N) - ocard k) * b =
      (a - 2 * √(delta N k)) * ocard (k + N) * b := by
  have h := strip_add hN k (-a) b
  linear_combination -h

/-! ### The stationary bounds -/

section Avg

variable (hA : AvgSetting P sol E J N c ε)
include hA

private lemma int_interior {F G : Input M → Option (Fin 3) → ℝ} (hF : L2Field P F) (hG : L2Field P G) (k : ℕ) :
    Integrable (interior sol E J F G k) P ∧ ∫ ω, interior sol E J F G k ω ∂P = ocard k * bform sol E J P F G :=
  integral_shift_sum hA.shift (sbox k) (integrable_inner hF (hA.memLp G hG))

private lemma int_nsum {F : Input M → Option (Fin 3) → ℝ} (hF : L2Field P F) (T : Finset Site) :
    Integrable (nsum F T) P ∧ ∫ ω, nsum F T ω ∂P = (T.card : ℝ) * stInner P F F :=
  integral_shift_sum hA.shift T (integrable_inner hF hF)

omit hA in
private lemma card_strip (k : ℕ) : ((sbox (k + N) \ sbox k).card : ℝ) = ocard (k + N) - ocard k := by
  rw [Finset.card_sdiff_of_subset (sbox_sub k N), Nat.cast_sub (Finset.card_le_card (sbox_sub k N))]
  rfl

private lemma t_pos (k : ℕ) : 0 < 1 / √(delta N k) :=
  one_div_pos.2 (Real.sqrt_pos.2 (delta_pos hA.one_le k))

/-- Coercivity on the stationary space. -/
theorem avg_coer {F : Input M → Option (Fin 3) → ℝ} (hF : L2Field P F) :
    c * stInner P F F ≤ bform sol E J P F F := by
  refine lim_ge (Z := stInner P F F) (ratio_tendsto N) (delta_tendsto N) fun k => ?_
  set t := 1 / √(delta N k) with ht
  have hI := int_interior hA hF hF k
  have hS := int_nsum hA hF (sbox (k + N))
  have hB := int_nsum hA hF (sbox (k + N) \ sbox k)
  have h := integral_mono_ae ((hS.1.const_mul (c - 1 / t)).sub (hB.1.const_mul t)) hI.1
    (by filter_upwards [hA.good] with ω hω using pt_coer hω.1 hω.2 F k (t_pos hA k))
  simp only [Pi.sub_apply] at h
  rw [integral_sub (hS.1.const_mul _) (hB.1.const_mul _), integral_const_mul, integral_const_mul, hS.2, hB.2, hI.2,
    card_strip] at h
  simp only [card_eq] at h
  have h3 := strip_sub hA.one_le k c (stInner P F F)
  rw [← ht] at h3
  have hs := ocard_pos (k + N)
  rw [div_mul_eq_mul_div, ← sub_le_iff_le_add, le_div_iff₀ hs]
  linarith

/-- Boundedness on the stationary space. -/
theorem avg_bdd {F : Input M → Option (Fin 3) → ℝ} (hF : L2Field P F) :
    bform sol E J P F F ≤ 2 * stInner P F F := by
  refine lim_le (Z := stInner P F F) (ratio_tendsto N) (delta_tendsto N) fun k => ?_
  set t := 1 / √(delta N k) with ht
  have hI := int_interior hA hF hF k
  have hS := int_nsum hA hF (sbox (k + N))
  have hB := int_nsum hA hF (sbox (k + N) \ sbox k)
  have h := integral_mono_ae hI.1 ((hS.1.const_mul (2 + 1 / t)).add (hB.1.const_mul t))
    (by filter_upwards [hA.good] with ω hω using pt_bdd hω.1 hω.2 F k (t_pos hA k))
  simp only [Pi.add_apply] at h
  rw [integral_add (hS.1.const_mul _) (hB.1.const_mul _), integral_const_mul, integral_const_mul, hS.2, hB.2, hI.2,
    card_strip] at h
  simp only [card_eq] at h
  have h3 := strip_add hA.one_le k 2 (stInner P F F)
  rw [← ht] at h3
  have hs := ocard_pos (k + N)
  rw [div_mul_eq_mul_div, div_le_iff₀ hs]
  linarith

private lemma int_dfun {F : Input M → Option (Fin 3) → ℝ} (hF : L2Field P F) : Integrable (dfun F) P := by
  have hm : ∀ i : Fin 3, Measurable fun ω : Input M => ω.1 0 i := fun i => by fun_prop
  have hi : ∀ i : Fin 3, Integrable (fun ω => ω.1 0 i * (F ω (some i) * F ω (some i))) P := fun i =>
    ((hF (some i)).integrable_mul (hF (some i))).bdd_mul (c := 1) (hm i).aestronglyMeasurable (by
      filter_upwards [hA.cond] with ω hω
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [(hω i).1, (hω i).2])
  refine (integrable_finsetSum Finset.univ fun i _ => (hi i)).add ((hF none).integrable_mul (hF none)) |>.congr ?_
  exact ae_of_all _ fun ω => by simp only [dfun, mul_assoc, Pi.add_apply, Pi.mul_apply]

/-- The distance to `diag(c, 1)` on the stationary space. -/
theorem avg_diag {F : Input M → Option (Fin 3) → ℝ} (hF : L2Field P F) :
    |bform sol E J P F F - ∫ ω, dfun F ω ∂P| ≤ ε * stInner P F F := by
  have key : ∀ k, |ocard k * bform sol E J P F F - ocard (k + N) * ∫ ω, dfun F ω ∂P| ≤
      (ε + 1 / (1 / √(delta N k))) * ocard (k + N) * stInner P F F +
        1 / √(delta N k) * (ocard (k + N) - ocard k) * stInner P F F := by
    intro k
    set t := 1 / √(delta N k) with ht
    have hI := int_interior hA hF hF k
    have hS := int_nsum hA hF (sbox (k + N))
    have hB := int_nsum hA hF (sbox (k + N) \ sbox k)
    have hD := integral_shift_sum hA.shift (sbox (k + N)) (int_dfun hA hF)
    have hR := (hS.1.const_mul (ε + 1 / t)).add (hB.1.const_mul t)
    have hpt : ∀ᵐ ω ∂P, |interior sol E J F F k ω - ∑ x ∈ sbox (k + N), dfun F (inputShift x ω)| ≤
        (ε + 1 / t) * nsum F (sbox (k + N)) ω + t * nsum F (sbox (k + N) \ sbox k) ω := by
      filter_upwards [hA.good] with ω hω using pt_diag hω.1 hω.2 F k (t_pos hA k)
    have h1 := integral_mono_ae (hI.1.sub hD.1) hR (by
      filter_upwards [hpt] with ω h
      simp only [Pi.add_apply, Pi.sub_apply]
      exact (abs_le.1 h).2)
    have h2 := integral_mono_ae (hD.1.sub hI.1) hR (by
      filter_upwards [hpt] with ω h
      simp only [Pi.add_apply, Pi.sub_apply]
      linarith [(abs_le.1 h).1])
    simp only [Pi.add_apply, Pi.sub_apply] at h1 h2
    rw [integral_sub hI.1 hD.1, integral_add (hS.1.const_mul _) (hB.1.const_mul _), integral_const_mul,
      integral_const_mul, hS.2, hB.2, hI.2, hD.2, card_strip] at h1
    rw [integral_sub hD.1 hI.1, integral_add (hS.1.const_mul _) (hB.1.const_mul _), integral_const_mul,
      integral_const_mul, hS.2, hB.2, hI.2, hD.2, card_strip] at h2
    simp only [card_eq] at h1 h2
    rw [abs_le]
    constructor <;> linarith
  have hb := stInner_self_nonneg (P := P) F
  have key' : ∀ k, |ocard k / ocard (k + N) * bform sol E J P F F - ∫ ω, dfun F ω ∂P| ≤
      ε * stInner P F F + 2 * √(delta N k) * stInner P F F := by
    intro k
    have h := key k
    rw [strip_add hA.one_le k] at h
    have hs := ocard_pos (k + N)
    have e : ocard k / ocard (k + N) * bform sol E J P F F - ∫ ω, dfun F ω ∂P =
        (ocard k * bform sol E J P F F - ocard (k + N) * ∫ ω, dfun F ω ∂P) / ocard (k + N) := by
      field_simp
    rw [e, abs_div, abs_of_pos hs, div_le_iff₀ hs]
    linarith
  rw [abs_le]
  constructor
  · have := lim_ge (X := bform sol E J P F F) (Y := ∫ ω, dfun F ω ∂P - ε * stInner P F F) (Z := stInner P F F)
      (ratio_tendsto N) (delta_tendsto N) fun k => by linarith [(abs_le.1 (key' k)).1]
    linarith
  · have := lim_le (X := bform sol E J P F F) (Y := ∫ ω, dfun F ω ∂P + ε * stInner P F F) (Z := stInner P F F)
      (ratio_tendsto N) (delta_tendsto N) fun k => by linarith [(abs_le.1 (key' k)).2]
    linarith

private lemma symm_le {F G : Input M → Option (Fin 3) → ℝ} (hF : L2Field P F) (hG : L2Field P G) :
    bform sol E J P F G - bform sol E J P G F ≤ 0 := by
  have hb := add_nonneg (stInner_self_nonneg (P := P) F) (stInner_self_nonneg (P := P) G)
  refine lim_le (Y := 0) (Z := stInner P F F + stInner P G G) (ratio_tendsto N) (delta_tendsto N) fun k => ?_
  set t := 1 / √(delta N k) with ht
  have hI := int_interior hA hF hG k
  have hI' := int_interior hA hG hF k
  have hSF := int_nsum hA hF (sbox (k + N))
  have hBF := int_nsum hA hF (sbox (k + N) \ sbox k)
  have hSG := int_nsum hA hG (sbox (k + N))
  have hBG := int_nsum hA hG (sbox (k + N) \ sbox k)
  have h := integral_mono_ae (hI.1.sub hI'.1) (((hSF.1.add hSG.1).const_mul (1 / t)).add ((hBF.1.add hBG.1).const_mul t))
    (by filter_upwards [hA.good] with ω hω using pt_symm hω.1 hω.2 F G k (t_pos hA k))
  simp only [Pi.add_apply, Pi.sub_apply] at h
  have i1 : Integrable (fun x => 1 / t * (nsum F (sbox (k + N)) x + nsum G (sbox (k + N)) x)) P :=
    (hSF.1.add hSG.1).const_mul (1 / t)
  have i2 : Integrable (fun x => t * (nsum F (sbox (k + N) \ sbox k) x + nsum G (sbox (k + N) \ sbox k) x)) P :=
    (hBF.1.add hBG.1).const_mul t
  rw [integral_sub hI.1 hI'.1, integral_add i1 i2,
    integral_const_mul, integral_const_mul, integral_add hSF.1 hSG.1, integral_add hBF.1 hBG.1, hSF.2, hSG.2, hBF.2,
    hBG.2, hI.2, hI'.2, card_strip] at h
  have h2 := strip_add hA.one_le k 0 (stInner P F F + stInner P G G)
  rw [← ht] at h2
  have hs := ocard_pos (k + N)
  simp only [card_eq] at h
  rw [div_mul_eq_mul_div, div_le_iff₀ hs]
  nlinarith [h, h2]

/-- Self-adjointness on the stationary space. -/
theorem avg_symm {F G : Input M → Option (Fin 3) → ℝ} (hF : L2Field P F) (hG : L2Field P G) :
    bform sol E J P F G = bform sol E J P G F := by
  have h1 := symm_le hA hF hG
  have h2 := symm_le hA hG hF
  linarith

/-- The bounds (16.18) hold on the stationary space. -/
theorem formSetting_of_avg (hc : 0 < c) : FormSetting P sol E J N c where
  toRowSetting := hA.toRowSetting
  pos := hc
  coer := fun _ hF => avg_coer hA hF
  bdd := fun _ hF => avg_bdd hA hF
  symm := fun _ _ hF hG => avg_symm hA hF hG

end Avg

/-! ### The facts of `EllipticClaim` on the samples with (C3) -/

/-- The samples satisfying (C3). -/
def C3Set (cstar : ℝ) : Set (Input M) :=
  {ω | (∀ x i, cstar ≤ ω.1 x i) ∧ ∀ x, ω.1.degree x ≤ 1 / 2}

lemma measurableSet_C3Set (cstar : ℝ) : MeasurableSet (C3Set (M := M) cstar) := by
  have h1 : ∀ x i, MeasurableSet {ω : Input M | cstar ≤ ω.1 x i} := fun x i =>
    measurableSet_le measurable_const (by fun_prop)
  have h2 : ∀ x, MeasurableSet {ω : Input M | ω.1.degree x ≤ 1 / 2} := fun x =>
    measurableSet_le (by unfold Cond.degree; fun_prop) measurable_const
  have e : C3Set (M := M) cstar = (⋂ x, ⋂ i, {ω : Input M | cstar ≤ ω.1 x i}) ∩ ⋂ x, {ω : Input M | ω.1.degree x ≤ 1 / 2} := by
    ext ω
    simp only [C3Set, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
  rw [e]
  exact (MeasurableSet.iInter fun x => MeasurableSet.iInter fun i => h1 x i).inter (MeasurableSet.iInter h2)

section Inputs

variable {μ : Measure Cond}

lemma mp_fst : MeasurePreserving Prod.fst (inputLaw μ : Measure (Input M)) μ :=
  measurePreserving_fst

lemma ae_fst {p : Cond → Prop} (h : ∀ᵐ c ∂μ, p c) : ∀ᵐ ω ∂(inputLaw μ : Measure (Input M)), p ω.1 :=
  mp_fst.quasiMeasurePreserving.ae h

end Inputs

/-- The facts of `EllipticClaim` at one sample, with `ε = CM^{-0.389}`. -/
def EllipticAt (sol : UpperSolMap M) (E J cstar ε : ℝ) (ω : Input M) : Prop :=
  (∀ p p' : EdgeScalarField Site, (Function.support fun x => ∑ c, p x c ^ 2).Finite →
      (Function.support fun x => ∑ c, p' x c ^ 2).Finite →
      |statFormB sol E J ω p p' - ∑ᶠ x : Site, ((∑ i : Fin 3, ω.1 x i * p x (some i) * p' x (some i)) + p x none * p' x none)|
        ≤ ε * √(∑ᶠ x : Site, ∑ c, p x c ^ 2) * √(∑ᶠ x : Site, ∑ c, p' x c ^ 2)) ∧
    (∀ p : EdgeScalarField Site, (Function.support fun x => ∑ c, p x c ^ 2).Finite →
      cstar / 2 * √(∑ᶠ x : Site, ∑ c, p x c ^ 2) ^ 2 ≤ statQuadB sol E J ω p ∧
        statQuadB sol E J ω p ≤ 2 * √(∑ᶠ x : Site, ∑ c, p x c ^ 2) ^ 2) ∧
    (∀ x a y b, statKernel sol E J ω x a y b = statKernel sol E J ω y b x a) ∧
    (∀ x a y b, J ^ (101 : ℝ) < (supDist x y : ℝ) → statKernel sol E J ω x a y b = 0) ∧
    ∀ z x a y b, statKernel sol E J (inputShift z ω) x a y b = statKernel sol E J ω (x + z) a (y + z) b

/-! ### One sample -/

lemma finite_of_supp {S : Finset Site} {p : EdgeScalarField Site} (hp : Supp S p) :
    (Function.support fun x => ∑ c, p x c ^ 2).Finite :=
  S.finite_toSet.subset fun x hx => by
    by_contra hxS
    exact hx (Finset.sum_eq_zero fun c _ => by rw [hp x hxS c]; ring)

lemma fnorm_sq {S : Finset Site} {p : EdgeScalarField Site} (hp : Supp S p) :
    √(∑ᶠ x : Site, ∑ c, p x c ^ 2) ^ 2 = ns S p := by
  rw [finsum_eq_sum_of_support_subset _ (s := S) fun x hx => by
      by_contra hxS
      exact hx (Finset.sum_eq_zero fun c _ => by rw [hp x hxS c]; ring),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _), ns]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun c _ => sq _

lemma diag_finsum (ω : Input M) {S : Finset Site} {p : EdgeScalarField Site} (hp : Supp S p) :
    ∑ᶠ x : Site, ((∑ i : Fin 3, ω.1 x i * p x (some i) * p x (some i)) + p x none * p x none) = diagForm ω S p :=
  finsum_eq_sum_of_support_subset _ fun x hx => by
    by_contra hxS
    exact hx (by simp [hp x hxS])

lemma sampleOK_of {sol : UpperSolMap M} {E J cstar ε : ℝ} {ω : Input M} (h : EllipticAt sol E J cstar ε ω) {N : ℕ}
    (hN : J ^ (101 : ℝ) ≤ N) (hcs : 0 ≤ cstar) : SampleOK sol E J N (cstar / 2) ε ω where
  cnn := by positivity
  range x a y b hxy := h.2.2.2.1 x a y b (lt_of_le_of_lt hN (by exact_mod_cast hxy))
  symm := h.2.2.1
  expand S p hp := quad_eq_kform sol E J ω hp
  coer S p hp := by
    have := (h.2.1 p (finite_of_supp hp)).1
    rwa [fnorm_sq hp] at this
  bdd S p hp := by
    have := (h.2.1 p (finite_of_supp hp)).2
    rwa [fnorm_sq hp] at this
  diag S p hp := by
    have := h.1 p p (finite_of_supp hp) (finite_of_supp hp)
    rwa [form_self sol E J ω hp, diag_finsum ω hp, mul_assoc, ← sq, fnorm_sq hp] at this

/-! ### The stationary setting -/

variable {μ : Measure Cond} {cstar : ℝ} {Rdep : ℕ}

lemma c3_ae (hμ : IsAdmissibleLaw μ cstar Rdep) : ∀ᵐ ω ∂(inputLaw μ : Measure (Input M)), ω ∈ C3Set cstar := by
  have := hμ.1
  exact ae_fst (M := M) hμ.2.2.2.2.2.2

lemma mp_shift (hinv : ∀ z, (inputLaw μ : Measure (Input M)).map (inputShift z) = inputLaw μ) (z : Site) :
    MeasurePreserving (inputShift z) (inputLaw μ : Measure (Input M)) (inputLaw μ) :=
  ⟨QD.Lib.InputShift.measurable_inputShift z, hinv z⟩

/-- The range `⌈J^{101}⌉` of the rows. -/
noncomputable def rangeN (J : ℝ) : ℕ := ⌈J ^ (101 : ℝ)⌉₊

lemma avgSetting_of (hμ : IsAdmissibleLaw μ cstar Rdep)
    (hinv : ∀ z, (inputLaw μ : Measure (Input M)).map (inputShift z) = inputLaw μ) {E J : ℝ} (hJ : 1 ≤ J)
    {sol : UpperSolMap M} {ε : ℝ}
    (hell : ∀ ω : Input M, (∀ x i, cstar ≤ ω.1 x i) → (∀ x, ω.1.degree x ≤ 1 / 2) → EllipticAt sol E J cstar ε ω)
    (hES : ∀ F, L2Field (inputLaw μ : Measure (Input M)) F → L2Field (inputLaw μ) (statApply sol E J F)) :
    AvgSetting (inputLaw μ : Measure (Input M)) sol E J (rangeN J) (cstar / 2) ε := by
  have hcs : 0 < cstar := hμ.2.1
  have hN : J ^ (101 : ℝ) ≤ rangeN J := Nat.le_ceil _
  have hae := c3_ae (M := M) hμ
  exact {
    shift := mp_shift hinv
    range := by
      filter_upwards [hae] with ω hω x a y b hxy
      exact (hell ω hω.1 hω.2).2.2.2.1 x a y b (lt_of_le_of_lt hN (by exact_mod_cast hxy))
    memLp := hES
    one_le := Nat.one_le_iff_ne_zero.2 (by
      rw [rangeN, ne_eq, Nat.ceil_eq_zero, not_le]
      exact Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos hJ) _)
    good := by
      filter_upwards [hae] with ω hω
      exact ⟨sampleOK_of (hell ω hω.1 hω.2) hN hcs.le, (hell ω hω.1 hω.2).2.2.2.2⟩
    cond := by
      filter_upwards [hae] with ω hω i
      refine ⟨hcs.le.trans (hω.1 0 i), ?_⟩
      have hd := hω.2 0
      unfold Cond.degree at hd
      have hpos : ∀ k : Fin 3, 0 ≤ ω.1 0 k + ω.1 (0 - coordVec k) k := fun k =>
        add_nonneg (hcs.le.trans (hω.1 _ _)) (hcs.le.trans (hω.1 _ _))
      have := Finset.single_le_sum (f := fun k => ω.1 0 k + ω.1 (0 - coordVec k) k) (fun k _ => hpos k)
        (Finset.mem_univ i)
      linarith [hcs.le.trans (hω.1 (0 - coordVec i) i)] }

/-! ### Operator bounds from the quadratic form -/

lemma stInner_add_smul_right {A B C : Input M → Option (Fin 3) → ℝ} (hA : L2Field P A) (hB : L2Field P B)
    (hC : L2Field P C) (t : ℝ) : stInner P A (B + t • C) = stInner P A B + t * stInner P A C := by
  rw [stInner_comm, stInner_add_left hB (hC.smul t) hA, stInner_smul_left, stInner_comm B, stInner_comm C]

lemma stInner_expand {A B C D : Input M → Option (Fin 3) → ℝ} (hA : L2Field P A) (hB : L2Field P B)
    (hC : L2Field P C) (hD : L2Field P D) (s : ℝ) :
    stInner P (A + s • B) (C + s • D) =
      stInner P A C + s * (stInner P A D + stInner P B C) + s ^ 2 * stInner P B D := by
  rw [stInner_add_left hA (hB.smul s) (hC.add (hD.smul s)), stInner_smul_left,
    stInner_add_smul_right hA hC hD, stInner_add_smul_right hB hC hD]
  ring

/-- **A symmetric operator whose quadratic form is at most `k` in absolute value has norm at most `k`** on the square integrable
fields: `‖T F‖_st² ≤ k² ‖F‖_st²`. -/
theorem stInner_apply_le {T : (Input M → Option (Fin 3) → ℝ) → Input M → Option (Fin 3) → ℝ}
    (hT : ∀ F, L2Field P F → L2Field P (T F))
    (hlin : ∀ F G (s : ℝ), L2Field P F → L2Field P G → T (F + s • G) =ᵐ[P] T F + s • T G)
    (hsymm : ∀ F G, L2Field P F → L2Field P G → stInner P F (T G) = stInner P G (T F))
    {k : ℝ} (hk : 0 ≤ k) (hq : ∀ F, L2Field P F → |stInner P F (T F)| ≤ k * stInner P F F)
    {F : Input M → Option (Fin 3) → ℝ} (hF : L2Field P F) :
    stInner P (T F) (T F) ≤ k ^ 2 * stInner P F F := by
  set G := T F with hG
  have hGl : L2Field P G := hT F hF
  have hTG := hT G hGl
  have hsym := hsymm F G hF hGl
  -- the quadratic form and the norm along `F + sG`
  have hQ : ∀ s : ℝ, stInner P (F + s • G) (T (F + s • G)) =
      stInner P F G + s * (stInner P F (T G) + stInner P G G) + s ^ 2 * stInner P G (T G) := fun s => by
    rw [stInner_congr (EventuallyEq.refl _ _) (hlin F G s hF hGl), stInner_expand hF hGl hGl hTG]
  have hN : ∀ s : ℝ, stInner P (F + s • G) (F + s • G) =
      stInner P F F + s * (stInner P F G + stInner P G F) + s ^ 2 * stInner P G G := fun s =>
    stInner_expand hF hGl hF hGl s
  have hb : ∀ s : ℝ, 4 * s * stInner P G G ≤ k * (2 * stInner P F F + 2 * s ^ 2 * stInner P G G) := by
    intro s
    have h1 := abs_le.1 (hq _ (hF.add (hGl.smul s)))
    have h2 := abs_le.1 (hq _ (hF.add (hGl.smul (-s))))
    rw [hQ, hN] at h1
    rw [hQ, hN] at h2
    rw [hsym] at h1 h2
    nlinarith [h1.2, h2.1]
  have ha : 0 ≤ stInner P G G := stInner_self_nonneg G
  have hf : 0 ≤ stInner P F F := stInner_self_nonneg F
  rcases hk.lt_or_eq with hk0 | hk0
  · have h := hb (1 / k)
    have e1 : 4 * (1 / k) * stInner P G G = 2 * (1 / k) * stInner P G G + 2 * (1 / k) * stInner P G G := by ring
    have e2 : k * (2 * stInner P F F + 2 * (1 / k) ^ 2 * stInner P G G) =
        2 * k * stInner P F F + 2 * (1 / k) * stInner P G G := by
      field_simp
    rw [e1, e2] at h
    have h3 : (1 / k) * stInner P G G ≤ k * stInner P F F := by linarith
    have h4 := mul_le_mul_of_nonneg_left h3 hk
    have e3 : k * ((1 / k) * stInner P G G) = stInner P G G := by field_simp
    rw [e3] at h4
    nlinarith
  · have h := hb 1
    rw [← hk0] at h ⊢
    nlinarith

variable (hF : FormSetting P sol E J N c)
include hF

lemma statApply_lin (F G : Input M → Option (Fin 3) → ℝ) (s : ℝ) :
    statApply sol E J (F + s • G) =ᵐ[P] statApply sol E J F + s • statApply sol E J G := by
  filter_upwards [hF.range] with ω hω
  funext a
  rw [statApply_add sol E J hω, statApply_smul sol E J hω]
  rfl

lemma abs_bform_le {F : Input M → Option (Fin 3) → ℝ} (hFl : L2Field P F) :
    |bform sol E J P F F| ≤ 2 * stInner P F F := by
  have h1 := hF.coer F hFl
  have h2 := hF.bdd F hFl
  have h3 := mul_nonneg hF.pos.le (stInner_self_nonneg (P := P) F)
  rw [abs_le]
  constructor <;> linarith

/-- **`‖B_J F‖_st ≤ 2‖F‖_st`** on the square integrable fields. -/
theorem stNorm_statApply_le {F : Input M → Option (Fin 3) → ℝ} (hFl : L2Field P F) :
    stNorm P (statApply sol E J F) ≤ 2 * stNorm P F := by
  have h := stInner_apply_le hF.memLp (fun F G s _ _ => statApply_lin hF F G s)
    (fun F G hF' hG' => (hF.symm F G hF' hG')) (by norm_num) (fun F hF' => abs_bform_le hF hF') hFl
  unfold stNorm
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_mul (by norm_num)]
  exact Real.sqrt_le_sqrt h

omit hF in
/-- `F - α B_J F`. -/
noncomputable def contract (sol : UpperSolMap M) (E J α : ℝ) (F : Input M → Option (Fin 3) → ℝ) :
    Input M → Option (Fin 3) → ℝ :=
  F + (-α) • statApply sol E J F

/-- **`‖(Id - 4B_J/(4 + c_*))F‖_st ≤ q‖F‖_st`, `q = (4 - c_*)/(4 + c_*)`**, when the form is `c_*/2`-coercive. -/
theorem stNorm_contract_le {cstar : ℝ} (hc : c = cstar / 2) (hcs : 0 < cstar) (hc4 : cstar ≤ 4)
    {F : Input M → Option (Fin 3) → ℝ} (hFl : L2Field P F) :
    stNorm P (F - (4 / (4 + cstar)) • statApply sol E J F) ≤ (4 - cstar) / (4 + cstar) * stNorm P F := by
  set α := 4 / (4 + cstar) with hα
  set q := (4 - cstar) / (4 + cstar) with hqdef
  have hq0 : 0 ≤ q := div_nonneg (by linarith) (by linarith)
  have hα0 : 0 ≤ α := div_nonneg (by norm_num) (by linarith)
  have hTl : ∀ F, L2Field P F → L2Field P (contract sol E J α F) := fun F h => h.add ((hF.memLp F h).smul _)
  have hlin : ∀ F G (s : ℝ), L2Field P F → L2Field P G →
      contract sol E J α (F + s • G) =ᵐ[P] contract sol E J α F + s • contract sol E J α G := by
    intro F G s _ _
    filter_upwards [statApply_lin hF F G s] with ω hω
    simp only [contract, Pi.add_apply, Pi.smul_apply, hω]
    funext a
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hexp : ∀ F G, L2Field P F → L2Field P G →
      stInner P F (contract sol E J α G) = stInner P F G + (-α) * bform sol E J P F G := fun F G hF' hG' =>
    stInner_add_smul_right hF' hG' (hF.memLp G hG') _
  have hsymm : ∀ F G, L2Field P F → L2Field P G →
      stInner P F (contract sol E J α G) = stInner P G (contract sol E J α F) := by
    intro F G hF' hG'
    rw [hexp F G hF' hG', hexp G F hG' hF', stInner_comm F G, hF.symm F G hF' hG']
  have hqb : ∀ F, L2Field P F → |stInner P F (contract sol E J α F)| ≤ q * stInner P F F := by
    intro F hF'
    rw [hexp F F hF' hF']
    have h1 := hF.coer F hF'
    have h2 := hF.bdd F hF'
    have hf := stInner_self_nonneg (P := P) F
    rw [hc] at h1
    have e1 : q = 1 - α * (cstar / 2) := by rw [hqdef, hα]; field_simp; ring
    have e2 : -q = 1 - α * 2 := by rw [hqdef, hα]; field_simp; ring
    rw [abs_le]
    constructor
    · have := mul_le_mul_of_nonneg_left h2 hα0
      nlinarith
    · have := mul_le_mul_of_nonneg_left h1 hα0
      nlinarith
  have h := stInner_apply_le hTl hlin hsymm hq0 hqb hFl
  have e : F - α • statApply sol E J F = contract sol E J α F := by
    rw [contract, neg_smul, ← sub_eq_add_neg]
  rw [e]
  unfold stNorm
  rw [← Real.sqrt_sq hq0, ← Real.sqrt_mul (sq_nonneg _)]
  exact Real.sqrt_le_sqrt h

end QD.Lib.HomogStat
