module

public import QD.Defs.M2.Directions
public import QD.Defs.M5.Gaussian
public import QD.Defs.M5.Graphs
public import QD.Lib.BondEndpoints
public import QD.Lib.ConjDirection
public import QD.Lib.CoordLaw
public import QD.Lib.M6Path
public import QD.Lib.SmoothForm
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Library: the law of `H^Λ_s` is the block Gaussian law of §9

`H^Λ_s = ∑_ι V_ι W_ι(s)` has independent Gaussian entries on and above the diagonal with variances `s S^Λ_{xy}/M`
(proof of Lemma 14.9). The coordinates `W_ι(1)` are the coefficients, along an orthonormal family,
of the standard Gaussian vector indexed by the ordered pairs of orbitals which `QD.gaussMatLaw` uses. The declarations up to
`map_input` are moved unchanged from the proof of Proposition 13.3; the laws at time `s` are added for Lemma 14.9.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ComplexConjugate RealInnerProductSpace

namespace QD.Lib.CubeLaw

open QD.Lib.BondEndpoints QD.Lib.ConjDirection

/-- The coefficients of a standard Gaussian vector along an orthonormal family are a standard Gaussian vector. -/
lemma map_stdGaussian_inner {J K : Type*} [Fintype J] [Fintype K] (e : K → EuclideanSpace ℝ J)
    (he : Orthonormal ℝ e) :
    (stdGaussian (EuclideanSpace ℝ J)).map (fun x => WithLp.toLp 2 fun k => ⟪e k, x⟫) =
      stdGaussian (EuclideanSpace ℝ K) := by
  have hc : Continuous fun x : EuclideanSpace ℝ J => WithLp.toLp 2 fun k => ⟪e k, x⟫ :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => continuous_const.inner continuous_id)
  refine Measure.ext_of_charFun (funext fun t => ?_)
  have h1 : charFun ((stdGaussian (EuclideanSpace ℝ J)).map fun x => WithLp.toLp 2 fun k => ⟪e k, x⟫) t =
      charFun (stdGaussian (EuclideanSpace ℝ J)) (∑ k, t k • e k) := by
    rw [charFun_apply, charFun_apply, integral_map hc.aemeasurable (by fun_prop)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have h : ⟪WithLp.toLp 2 (fun k => ⟪e k, x⟫), t⟫ = ⟪x, ∑ k, t k • e k⟫ := by
      rw [inner_sum, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      change t k * ⟪e k, x⟫ = ⟪x, t k • e k⟫
      rw [real_inner_smul_right, real_inner_comm x (e k)]
    simp only [h]
  have h2 : ‖∑ k, t k • e k‖ ^ 2 = ‖t‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, he.inner_sum, EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun k _ => by simp [sq]
  rw [h1, charFun_stdGaussian, charFun_stdGaussian]
  congr 2
  exact_mod_cast congrArg Neg.neg h2

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The ordered pair of orbitals of the entry which a direction fills. -/
def dirPair : CubeDirection Λ M → (Λ × Fin M) × (Λ × Fin M)
  | .inl (x, a) => ((x, a), (x, a))
  | .inr (.inl (p, _)) => ((p.1.1, p.1.2.1), (p.1.1, p.1.2.2))
  | .inr (.inr (b, a, a', _)) => ((b.1.1, a), (b.upper, a'))

/-- The sign in the coefficient of a direction. -/
def dirSign (ι : CubeDirection Λ M) : ℝ :=
  if isImag ι then -1 else 1

/-- The coefficient of the noise `g` in the direction `ι`. -/
noncomputable def noiseCoord (g : (Λ × Fin M) × (Λ × Fin M) → ℝ) (ι : CubeDirection Λ M) : ℝ :=
  if (dirPair ι).1 = (dirPair ι).2 then g (dirPair ι) else (g (dirPair ι) + dirSign ι * g (dirPair ι).swap) / √2

lemma coordVec_injective : Function.Injective coordVec := by
  intro i j h
  by_contra hne
  have := congrFun h i
  simp [coordVec, hne] at this

/-- Two bonds are not the reverse of each other. -/
lemma bond_not_reverse (b b' : BondIndex Λ) (h1 : b.1.1 = b'.upper) (h2 : b.upper = b'.1.1) : False := by
  have e1 := congrFun (congrArg Subtype.val h1) b.1.2
  have e2 := congrFun (congrArg Subtype.val h2) b.1.2
  simp only [BondIndex.upper, coordVec, Pi.add_apply, Pi.single_eq_same] at e1 e2
  have h3 : (0 : ℤ) ≤ (Pi.single b'.1.2 1 : Fin 3 → ℤ) b.1.2 := by
    rw [Pi.single_apply]
    split_ifs <;> norm_num
  omega

lemma bond_eq_of (b b' : BondIndex Λ) (h1 : b.1.1 = b'.1.1) (h2 : b.upper = b'.upper) : b = b' := by
  have e : coordVec b.1.2 = coordVec b'.1.2 := by
    have := congrArg Subtype.val h2
    simp only [BondIndex.upper, h1] at this
    exact add_left_cancel this
  exact Subtype.ext (Prod.ext h1 (coordVec_injective e))

/-- A direction is determined by its entry and its real or imaginary part. -/
lemma dir_ext {ι κ : CubeDirection Λ M} (h : dirPair ι = dirPair κ) (hi : isImag ι = isImag κ) : ι = κ := by
  rcases ι with ⟨x, a⟩ | ⟨⟨⟨x, a, b⟩, hab⟩, r⟩ | ⟨β, a, a', r⟩ <;>
  rcases κ with ⟨y, c⟩ | ⟨⟨⟨y, c, d⟩, hcd⟩, s⟩ | ⟨β', c, c', s⟩ <;>
  simp only [dirPair, isImag, Prod.mk.injEq] at h hi
  · obtain ⟨⟨rfl, rfl⟩, -⟩ := h
    rfl
  · obtain ⟨⟨rfl, rfl⟩, -, rfl⟩ := h
    exact absurd hcd (lt_irrefl _)
  · exact absurd (h.1.1.symm.trans h.2.1) ((adj_upper β').ne)
  · obtain ⟨⟨rfl, rfl⟩, -, rfl⟩ := h
    exact absurd hab (lt_irrefl _)
  · obtain ⟨⟨rfl, rfl⟩, -, rfl⟩ := h
    subst hi
    rfl
  · exact absurd (h.1.1.symm.trans h.2.1) ((adj_upper β').ne)
  · exact absurd (h.1.1.trans h.2.1.symm) ((adj_upper β).ne)
  · exact absurd (h.1.1.trans h.2.1.symm) ((adj_upper β).ne)
  · obtain ⟨⟨h1, rfl⟩, h2, rfl⟩ := h
    obtain rfl := bond_eq_of β β' h1 h2
    subst hi
    rfl

/-- Two directions fill transposed entries only on the diagonal. -/
lemma dir_swap {ι κ : CubeDirection Λ M} (h : dirPair ι = (dirPair κ).swap) : (dirPair κ).1 = (dirPair κ).2 := by
  rcases ι with ⟨x, a⟩ | ⟨⟨⟨x, a, b⟩, hab⟩, r⟩ | ⟨β, a, a', r⟩ <;>
  rcases κ with ⟨y, c⟩ | ⟨⟨⟨y, c, d⟩, hcd⟩, s⟩ | ⟨β', c, c', s⟩ <;>
  simp only [dirPair, Prod.swap_prod_mk, Prod.mk.injEq] at h ⊢
  · obtain ⟨⟨rfl, h1⟩, -, h2⟩ := h
    exact absurd (h2.symm.trans h1) hcd.ne
  · exact absurd (h.2.1.symm.trans h.1.1) ((adj_upper β').ne)
  · obtain ⟨⟨rfl, h1⟩, -, h2⟩ := h
    exact absurd (h1 ▸ h2 ▸ hab : d < c) (not_lt_of_gt hcd)
  · exact absurd (h.2.1.symm.trans h.1.1) ((adj_upper β').ne)
  · exact absurd (h.1.1.trans h.2.1.symm) ((adj_upper β).ne)
  · exact (bond_not_reverse β β' h.1.1 h.2.1).elim

lemma dirIm_of_diag {ι : CubeDirection Λ M} (h : (dirPair ι).1 = (dirPair ι).2) : isImag ι = false := by
  rcases ι with ⟨x, a⟩ | ⟨⟨⟨x, a, b⟩, hab⟩, r⟩ | ⟨β, a, a', r⟩ <;> simp only [dirPair, Prod.mk.injEq] at h
  · rfl
  · exact absurd (h.2 ▸ hab) (lt_irrefl _)
  · exact absurd h.1 ((adj_upper β).ne)

/-- The row of the coefficient map belonging to `κ`. -/
noncomputable def dirRow (κ : CubeDirection Λ M) : (Λ × Fin M) × (Λ × Fin M) → ℝ :=
  if (dirPair κ).1 = (dirPair κ).2 then Pi.single (dirPair κ) 1
  else (√2)⁻¹ • (Pi.single (dirPair κ) 1 + dirSign κ • Pi.single (dirPair κ).swap 1)

lemma sum_dirRow_mul (κ : CubeDirection Λ M) (g : (Λ × Fin M) × (Λ × Fin M) → ℝ) :
    ∑ p, dirRow κ p * g p = noiseCoord g κ := by
  have hs : ∀ q, ∑ p, (Pi.single q (1 : ℝ) : (Λ × Fin M) × (Λ × Fin M) → ℝ) p * g p = g q := fun q => by
    simp [Pi.single_apply]
  unfold dirRow noiseCoord
  split_ifs with h
  · exact hs _
  · simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_assoc, add_mul, ← Finset.mul_sum,
      Finset.sum_add_distrib, hs]
    rw [inv_mul_eq_div]

open Classical in
lemma noiseCoord_dirRow (ι κ : CubeDirection Λ M) : noiseCoord (dirRow κ) ι = if ι = κ then 1 else 0 := by
  have h2 : (√2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h20 : (√2 : ℝ) ≠ 0 := by positivity
  have hsw : ∀ q : (Λ × Fin M) × (Λ × Fin M), q.swap = q ↔ q.1 = q.2 := fun q => by
    constructor
    · exact fun h => (congrArg Prod.fst h).symm
    · exact fun h => Prod.ext h.symm h
  by_cases hικ : ι = κ
  · subst hικ
    rw [ite_eq_left rfl]
    unfold noiseCoord dirRow
    split_ifs with h
    · simp
    · have h' : (dirPair ι).swap ≠ dirPair ι := fun c => h ((hsw _).1 c)
      have hsq : dirSign ι * dirSign ι = 1 := by
        unfold dirSign
        split_ifs <;> norm_num
      simp only [Pi.smul_apply, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne h', Pi.single_eq_of_ne h'.symm,
        smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
      rw [mul_left_comm, hsq]
      field_simp
      rw [sq, h2]
      norm_num
  · rw [ite_eq_right hικ]
    by_cases hp : dirPair ι = dirPair κ
    · have hflag : isImag ι ≠ isImag κ := fun h => hικ (dir_ext hp h)
      have hd : (dirPair κ).1 ≠ (dirPair κ).2 := fun h => by
        have h' : (dirPair ι).1 = (dirPair ι).2 := by rw [hp]; exact h
        exact hflag ((dirIm_of_diag h').trans (dirIm_of_diag h).symm)
      have h' : (dirPair κ).swap ≠ dirPair κ := fun c => hd ((hsw _).1 c)
      have hsgn : dirSign ι * dirSign κ = -1 := by
        unfold dirSign
        revert hflag
        cases isImag ι <;> cases isImag κ <;> simp
      unfold noiseCoord dirRow
      rw [hp, ite_eq_right hd, ite_eq_right hd]
      simp only [Pi.smul_apply, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne h', Pi.single_eq_of_ne h'.symm,
        smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
      rw [mul_left_comm, hsgn]
      ring
    · have hz : ∀ q, q ≠ dirPair κ → q ≠ (dirPair κ).swap → dirRow κ q = 0 := by
        intro q h1 h3
        unfold dirRow
        split_ifs
        · exact Pi.single_eq_of_ne h1 _
        · simp [h1, h3]
      unfold noiseCoord
      split_ifs with h
      · refine hz _ hp fun c => ?_
        have hd := dir_swap c
        exact hp (c.trans ((hsw _).2 hd))
      · have h3 : dirPair ι ≠ (dirPair κ).swap := fun c => hp (c.trans ((hsw _).2 (dir_swap c)))
        have h4 : (dirPair ι).swap ≠ dirPair κ := fun c => h3 (by rw [← c, Prod.swap_swap])
        have h5 : (dirPair ι).swap ≠ (dirPair κ).swap := fun c => hp (Prod.swap_injective c)
        rw [hz _ hp h3, hz _ h4 h5]
        simp

/-- The coefficients of the standard Gaussian noise are independent standard Gaussians. -/
lemma map_noiseCoord :
    (stdGaussianVec ((Λ × Fin M) × (Λ × Fin M))).map (fun g (ι : CubeDirection Λ M) => noiseCoord g ι) =
      stdGaussianVec (CubeDirection Λ M) := by
  set e : CubeDirection Λ M → EuclideanSpace ℝ ((Λ × Fin M) × (Λ × Fin M)) := fun κ => WithLp.toLp 2 (dirRow κ) with he
  have hinner : ∀ (κ) (g : (Λ × Fin M) × (Λ × Fin M) → ℝ), ⟪e κ, WithLp.toLp 2 g⟫ = noiseCoord g κ := by
    intro κ g
    rw [PiLp.inner_apply, ← sum_dirRow_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    change g p * dirRow κ p = _
    exact mul_comm _ _
  have ho : Orthonormal ℝ e := by
    classical
    rw [orthonormal_iff_ite]
    intro ι κ
    rw [he]
    exact (hinner ι (dirRow κ)).trans (noiseCoord_dirRow ι κ)
  have h := map_stdGaussian_inner e ho
  rw [← map_pi_eq_stdGaussian, ← map_pi_eq_stdGaussian,
    Measure.map_map (by fun_prop) (by fun_prop)] at h
  have h' := congrArg (Measure.map (WithLp.ofLp : EuclideanSpace ℝ (CubeDirection Λ M) → CubeDirection Λ M → ℝ)) h
  rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)] at h'
  have e1 : (WithLp.ofLp ∘ (fun x => WithLp.toLp 2 fun k => ⟪e k, x⟫) ∘ WithLp.toLp 2) =
      fun g (ι : CubeDirection Λ M) => noiseCoord g ι := by
    funext g ι
    exact hinner ι g
  have e2 : ((WithLp.ofLp : EuclideanSpace ℝ (CubeDirection Λ M) → _) ∘ WithLp.toLp 2) = id := rfl
  rw [e1, e2, Measure.map_id] at h'
  exact h'

/-! ### The entries -/

lemma input_diag (S : Matrix Λ Λ ℝ) (v : CubeDirection Λ M → ℝ) (p : Λ × Fin M) :
    QD.Lib.M6Path.input S v p p = (v (.inl p) : ℂ) * (√(S p.1 p.1 / M) : ℝ) := by
  rw [QD.Lib.M6Path.input, Matrix.sum_apply, Finset.sum_eq_single (.inl p)]
  · rw [Matrix.smul_apply]
    simp only [direction, and_self, ite_true, smul_eq_mul]
  · rintro (q | ⟨⟨⟨x, a, b⟩, hab⟩, r⟩ | ⟨β, a, a', r⟩) _ hne
    · rw [Matrix.smul_apply]
      have : ¬ p = q := fun h => hne (by rw [h])
      simp [direction, this]
    · have h1 : ¬ (p = (x, a) ∧ p = (x, b)) := fun h =>
        hab.ne (congrArg Prod.snd (h.1.symm.trans h.2))
      have h2 : ¬ (p = (x, b) ∧ p = (x, a)) := fun h => h1 ⟨h.2, h.1⟩
      simp only [Matrix.smul_apply, direction, hermPair, ite_eq_right h1, ite_eq_right h2, add_zero, smul_zero]
    · have h1 : ¬ (p = (β.1.1, a) ∧ p = (β.upper, a')) := fun h =>
        (adj_upper β).ne (congrArg Prod.fst (h.1.symm.trans h.2))
      have h2 : ¬ (p = (β.upper, a') ∧ p = (β.1.1, a)) := fun h => h1 ⟨h.2, h.1⟩
      simp only [Matrix.smul_apply, direction, hermPair, ite_eq_right h1, ite_eq_right h2, add_zero, smul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The two directions of an off-diagonal entry. -/
lemma input_pair (S : Matrix Λ Λ ℝ) (v : CubeDirection Λ M → ℝ) {r t : Λ × Fin M} (ι κ : CubeDirection Λ M)
    (hne : ι ≠ κ) (w : ℝ) (hι : direction S ι r t = w) (hκ : direction S κ r t = w * Complex.I)
    (h0 : ∀ l, l ≠ ι → l ≠ κ → direction S l r t = 0) :
    QD.Lib.M6Path.input S v r t = w * ((v ι : ℂ) + Complex.I * (v κ : ℂ)) := by
  rw [QD.Lib.M6Path.input, Matrix.sum_apply,
    Finset.sum_eq_add ι κ hne (fun l _ hl => by rw [Matrix.smul_apply, h0 l hl.1 hl.2, smul_zero])
      (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h),
    Matrix.smul_apply, Matrix.smul_apply, hι, hκ, smul_eq_mul, smul_eq_mul]
  ring

lemma sqrt_half (s : ℝ) : √(s / (2 * M)) = √(s / M) / √2 := by
  rw [show s / (2 * M) = s / M / 2 by ring, Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 2)]

lemma gauss_entry (w a b : ℝ) :
    ((w / √2 : ℝ) : ℂ) * ((((a + b) / √2 : ℝ) : ℂ) + Complex.I * (((a - b) / √2 : ℝ) : ℂ)) =
      ((w / 2 : ℝ) : ℂ) * (((a + b : ℝ) : ℂ) + Complex.I * ((a - b : ℝ) : ℂ)) := by
  have h2 : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have h20 : ((√2 : ℝ) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]
    positivity
  simp only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_ofNat]
  field_simp
  rw [sq, h2]
  ring

/-- The entry of the input at a pair of distinct orbitals which carries directions. -/
lemma input_noise_pair (S : Matrix Λ Λ ℝ) (g : (Λ × Fin M) × (Λ × Fin M) → ℝ) {p q : Λ × Fin M} (hpq : p ≠ q)
    (ι κ : CubeDirection Λ M) (hne : ι ≠ κ) (hPι : dirPair ι = (p, q)) (hPκ : dirPair κ = (p, q))
    (hιm : isImag ι = false) (hκm : isImag κ = true)
    (hι : direction S ι p q = (√(S p.1 q.1 / (2 * M)) : ℝ))
    (hκ : direction S κ p q = (√(S p.1 q.1 / (2 * M)) : ℝ) * Complex.I)
    (h0 : ∀ l, l ≠ ι → l ≠ κ → direction S l p q = 0) :
    QD.Lib.M6Path.input S (noiseCoord g) p q = gaussMatOfNoise (fun a b => √(S a.1 b.1 / M)) g p q := by
  have e1 : noiseCoord g ι = (g (p, q) + g (q, p)) / √2 := by
    simp [noiseCoord, hPι, hpq, dirSign, hιm]
  have e2 : noiseCoord g κ = (g (p, q) - g (q, p)) / √2 := by
    simp [noiseCoord, hPκ, hpq, dirSign, hκm, sub_eq_add_neg]
  rw [input_pair S _ ι κ hne _ hι hκ h0, e1, e2, sqrt_half]
  exact gauss_entry _ _ _

lemma input_noise_site (S : Matrix Λ Λ ℝ) (g : (Λ × Fin M) × (Λ × Fin M) → ℝ) (x : Λ) {a b : Fin M} (hab : a < b) :
    QD.Lib.M6Path.input S (noiseCoord g) (x, a) (x, b) =
      gaussMatOfNoise (fun p q => √(S p.1 q.1 / M)) g (x, a) (x, b) := by
  set P : SiteOffIndex Λ M := ⟨(x, a, b), hab⟩ with hP
  have hne : ((x, a) : Λ × Fin M) ≠ (x, b) := fun h => hab.ne (congrArg Prod.snd h)
  have h2 : ¬ (((x, a) : Λ × Fin M) = (x, b) ∧ ((x, b) : Λ × Fin M) = (x, a)) := fun h => hne h.1
  refine input_noise_pair S g hne (.inr (.inl (P, false))) (.inr (.inl (P, true))) (by simp) rfl rfl rfl rfl
    ?_ ?_ ?_
  · simp only [direction, hermPair, hP, and_self, ite_true, ite_eq_right h2, add_zero, Bool.false_eq_true,
      ite_false, mul_one]
  · simp only [direction, hermPair, hP, and_self, ite_true, ite_eq_right h2, add_zero]
  · rintro (q | ⟨⟨⟨y, c, d⟩, hcd⟩, s⟩ | ⟨β, c, c', s⟩) h3 h4
    · have : ¬ (((x, a) : Λ × Fin M) = q ∧ ((x, b) : Λ × Fin M) = q) := fun h => hne (h.1.trans h.2.symm)
      simp only [direction, ite_eq_right this]
    · have k1 : ¬ (((x, a) : Λ × Fin M) = (y, c) ∧ ((x, b) : Λ × Fin M) = (y, d)) := by
        intro h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h.1
        obtain ⟨-, rfl⟩ := Prod.mk.inj h.2
        cases s
        · exact h3 rfl
        · exact h4 rfl
      have k2 : ¬ (((x, a) : Λ × Fin M) = (y, d) ∧ ((x, b) : Λ × Fin M) = (y, c)) := by
        intro h
        obtain ⟨-, rfl⟩ := Prod.mk.inj h.1
        obtain ⟨-, rfl⟩ := Prod.mk.inj h.2
        exact absurd (hab.trans hcd) (lt_irrefl _)
      simp only [direction, hermPair, ite_eq_right k1, ite_eq_right k2, add_zero]
    · have k1 : ¬ (((x, a) : Λ × Fin M) = (β.1.1, c) ∧ ((x, b) : Λ × Fin M) = (β.upper, c')) := fun h =>
        (adj_upper β).ne ((Prod.mk.inj h.1).1.symm.trans (Prod.mk.inj h.2).1)
      have k2 : ¬ (((x, a) : Λ × Fin M) = (β.upper, c') ∧ ((x, b) : Λ × Fin M) = (β.1.1, c)) := fun h =>
        (adj_upper β).ne ((Prod.mk.inj h.2).1.symm.trans (Prod.mk.inj h.1).1)
      simp only [direction, hermPair, ite_eq_right k1, ite_eq_right k2, add_zero]

lemma input_noise_bond (S : Matrix Λ Λ ℝ) (g : (Λ × Fin M) × (Λ × Fin M) → ℝ) (β : BondIndex Λ) (a a' : Fin M) :
    QD.Lib.M6Path.input S (noiseCoord g) (β.1.1, a) (β.upper, a') =
      gaussMatOfNoise (fun p q => √(S p.1 q.1 / M)) g (β.1.1, a) (β.upper, a') := by
  have hne : ((β.1.1, a) : Λ × Fin M) ≠ (β.upper, a') := fun h => (adj_upper β).ne (congrArg Prod.fst h)
  have h2 : ¬ (((β.1.1, a) : Λ × Fin M) = (β.upper, a') ∧ ((β.upper, a') : Λ × Fin M) = (β.1.1, a)) :=
    fun h => hne h.1
  refine input_noise_pair S g hne (.inr (.inr (β, a, a', false))) (.inr (.inr (β, a, a', true))) (by simp)
    rfl rfl rfl rfl ?_ ?_ ?_
  · simp only [direction, hermPair, and_self, ite_true, ite_eq_right h2, add_zero, Bool.false_eq_true,
      ite_false, mul_one]
  · simp only [direction, hermPair, and_self, ite_true, ite_eq_right h2, add_zero]
  · rintro (q | ⟨⟨⟨y, c, d⟩, hcd⟩, s⟩ | ⟨β', c, c', s⟩) h3 h4
    · have : ¬ (((β.1.1, a) : Λ × Fin M) = q ∧ ((β.upper, a') : Λ × Fin M) = q) := fun h =>
        hne (h.1.trans h.2.symm)
      simp only [direction, ite_eq_right this]
    · have k1 : ¬ (((β.1.1, a) : Λ × Fin M) = (y, c) ∧ ((β.upper, a') : Λ × Fin M) = (y, d)) := fun h =>
        (adj_upper β).ne ((Prod.mk.inj h.1).1.trans (Prod.mk.inj h.2).1.symm)
      have k2 : ¬ (((β.1.1, a) : Λ × Fin M) = (y, d) ∧ ((β.upper, a') : Λ × Fin M) = (y, c)) := fun h =>
        (adj_upper β).ne ((Prod.mk.inj h.1).1.trans (Prod.mk.inj h.2).1.symm)
      simp only [direction, hermPair, ite_eq_right k1, ite_eq_right k2, add_zero]
    · have k1 : ¬ (((β.1.1, a) : Λ × Fin M) = (β'.1.1, c) ∧ ((β.upper, a') : Λ × Fin M) = (β'.upper, c')) := by
        intro h
        obtain ⟨e1, rfl⟩ := Prod.mk.inj h.1
        obtain ⟨e2, rfl⟩ := Prod.mk.inj h.2
        obtain rfl := bond_eq_of β β' e1 e2
        cases s
        · exact h3 rfl
        · exact h4 rfl
      have k2 : ¬ (((β.1.1, a) : Λ × Fin M) = (β'.upper, c') ∧ ((β.upper, a') : Λ × Fin M) = (β'.1.1, c)) :=
        fun h => bond_not_reverse β β' (Prod.mk.inj h.1).1 (Prod.mk.inj h.2).1
      simp only [direction, hermPair, ite_eq_right k1, ite_eq_right k2, add_zero]

/-- The input of the coefficients of `g` is the Gaussian matrix of `g` with the variances `S_{xy}/M`. -/
lemma input_noiseCoord (S : Matrix Λ Λ ℝ) (hsymm : ∀ x y, S x y = S y x)
    (hfar : ∀ x y, x ≠ y → ¬ (nnGraph Λ).Adj x y → S x y = 0) (g : (Λ × Fin M) × (Λ × Fin M) → ℝ) :
    QD.Lib.M6Path.input S (noiseCoord g) = gaussMatOfNoise (fun p q => √(S p.1 q.1 / M)) g := by
  set G := gaussMatOfNoise (fun p q : Λ × Fin M => √(S p.1 q.1 / M)) g with hG
  have hGh : G.IsHermitian := by
    refine Matrix.IsHermitian.ext fun p q => ?_
    simp only [hG, gaussMatOfNoise, hsymm q.1 p.1, star_mul', Complex.star_def, map_add, map_mul, Complex.conj_ofReal,
      Complex.conj_I]
    push_cast
    ring
  have hIh : (QD.Lib.M6Path.input S (noiseCoord g)).IsHermitian := QD.Lib.M6Path.isHermitian_input S _
  have hflip : ∀ p q : Λ × Fin M, QD.Lib.M6Path.input S (noiseCoord g) p q = G p q →
      QD.Lib.M6Path.input S (noiseCoord g) q p = G q p := by
    intro p q h
    rw [← hIh.apply q p, ← hGh.apply q p, h]
  ext p q
  by_cases hpq : p = q
  · subst hpq
    rw [input_diag]
    have : noiseCoord g (.inl p) = g (p, p) := by simp [noiseCoord, dirPair]
    rw [this]
    simp only [hG, gaussMatOfNoise, sub_self, Complex.ofReal_zero, mul_zero, add_zero]
    push_cast
    ring
  by_cases hx : p.1 = q.1
  · obtain ⟨x, a⟩ := p
    obtain ⟨y, b⟩ := q
    obtain rfl : x = y := hx
    have hab : a ≠ b := fun h => hpq (by rw [h])
    rcases lt_or_gt_of_ne hab with h | h
    · exact input_noise_site S g x h
    · exact hflip _ _ (input_noise_site S g x h)
  by_cases hadj : (nnGraph Λ).Adj p.1 q.1
  · obtain ⟨x, a⟩ := p
    obtain ⟨y, b⟩ := q
    change (nnGraph Λ).Adj x y at hadj
    have hbond : ∀ x y : Λ, IsNNBond x.1 y.1 → (∃ β : BondIndex Λ, β.1.1 = x ∧ β.upper = y) ∨
        ∃ β : BondIndex Λ, β.1.1 = y ∧ β.upper = x := by
      intro x y h
      have hsum : ∑ i, (x.1 i - y.1 i).natAbs = 1 := h
      obtain ⟨i, hi, h0⟩ : ∃ i, (x.1 i - y.1 i).natAbs = 1 ∧ ∀ j, j ≠ i → x.1 j = y.1 j := by
        rw [Fin.sum_univ_three] at hsum
        have hcase : ((x.1 0 - y.1 0).natAbs = 1 ∧ x.1 1 = y.1 1 ∧ x.1 2 = y.1 2) ∨
            ((x.1 1 - y.1 1).natAbs = 1 ∧ x.1 0 = y.1 0 ∧ x.1 2 = y.1 2) ∨
            ((x.1 2 - y.1 2).natAbs = 1 ∧ x.1 0 = y.1 0 ∧ x.1 1 = y.1 1) := by omega
        rcases hcase with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · exact ⟨0, h1, fun j hj => by fin_cases j <;> first | exact absurd rfl hj | assumption⟩
        · exact ⟨1, h1, fun j hj => by fin_cases j <;> first | exact absurd rfl hj | assumption⟩
        · exact ⟨2, h1, fun j hj => by fin_cases j <;> first | exact absurd rfl hj | assumption⟩
      have hstep : ∀ u w : Λ, w.1 i = u.1 i + 1 → (∀ j, j ≠ i → u.1 j = w.1 j) → w.1 = u.1 + coordVec i := by
        intro u w h1 h2
        funext j
        by_cases hj : j = i
        · subst hj
          simp [coordVec, h1]
        · simp [coordVec, hj, h2 j hj]
      rcases Int.natAbs_eq_iff.1 hi with h1 | h1
      · have e := hstep y x (by omega) fun j hj => (h0 j hj).symm
        exact Or.inr ⟨⟨(y, i), e ▸ x.2⟩, rfl, Subtype.ext e.symm⟩
      · have e := hstep x y (by omega) h0
        exact Or.inl ⟨⟨(x, i), e ▸ y.2⟩, rfl, Subtype.ext e.symm⟩
    have hnn : IsNNBond x.1 y.1 := by
      rw [nnGraph, SimpleGraph.fromRel_adj] at hadj
      rcases hadj.2 with h | h
      · exact h
      · unfold IsNNBond at h ⊢
        rw [← h]
        exact Finset.sum_congr rfl fun i _ => by omega
    rcases hbond x y hnn with ⟨β, rfl, rfl⟩ | ⟨β, rfl, rfl⟩
    · exact input_noise_bond S g β a b
    · exact hflip _ _ (input_noise_bond S g β b a)
  · have hS : S p.1 q.1 = 0 := hfar _ _ hx hadj
    have hG0 : G p q = 0 := by simp [hG, gaussMatOfNoise, hS]
    rw [hG0, QD.Lib.M6Path.input, Matrix.sum_apply]
    refine Finset.sum_eq_zero fun ι _ => ?_
    rw [Matrix.smul_apply]
    suffices h : direction S ι p q = 0 by rw [h, smul_zero]
    rcases ι with r | ⟨⟨⟨x, a, b⟩, hab⟩, s⟩ | ⟨β, a, a', s⟩
    · have : ¬ (p = r ∧ q = r) := fun h => hpq (h.1.trans h.2.symm)
      simp only [direction, ite_eq_right this]
    · have k1 : ¬ (p = (x, a) ∧ q = (x, b)) := fun h => hx (by rw [h.1, h.2])
      have k2 : ¬ (p = (x, b) ∧ q = (x, a)) := fun h => hx (by rw [h.1, h.2])
      simp only [direction, hermPair, ite_eq_right k1, ite_eq_right k2, add_zero]
    · have hβ := adj_upper β
      have k1 : ¬ (p = (β.1.1, a) ∧ q = (β.upper, a')) := fun h => hadj (by rw [h.1, h.2]; exact hβ)
      have k2 : ¬ (p = (β.upper, a') ∧ q = (β.1.1, a)) := fun h => hadj (by rw [h.1, h.2]; exact hβ.symm)
      simp only [direction, hermPair, ite_eq_right k1, ite_eq_right k2, add_zero]

/-- The law of the input of independent standard Gaussians is the Gaussian matrix law with the variances `S_{xy}/M`. -/
lemma map_input (S : Matrix Λ Λ ℝ) (hsymm : ∀ x y, S x y = S y x)
    (hfar : ∀ x y, x ≠ y → ¬ (nnGraph Λ).Adj x y → S x y = 0) :
    (QD.Lib.CoordLaw.coordLaw Λ M 1).map (QD.Lib.M6Path.input S) =
      gaussMatLaw (fun p q : Λ × Fin M => √(S p.1 q.1 / M)) := by
  have hc : QD.Lib.CoordLaw.coordLaw Λ M 1 = stdGaussianVec (CubeDirection Λ M) := rfl
  have hm : Measurable fun (g : (Λ × Fin M) × (Λ × Fin M) → ℝ) (ι : CubeDirection Λ M) => noiseCoord g ι := by
    refine Measurable.of_eval fun ι => ?_
    unfold noiseCoord
    split_ifs <;> fun_prop
  rw [hc, ← map_noiseCoord, Measure.map_map (QD.Lib.M6Path.continuous_input S).measurable hm, gaussMatLaw]
  exact congrArg (fun f => Measure.map f (Measure.pi fun _ => gaussianReal 0 1))
    (funext fun g => input_noiseCoord S hsymm hfar g)

/-- Scaling the walk by `s` scales each direction by `√s`. -/
lemma direction_smul (S : Matrix Λ Λ ℝ) {s : ℝ} (hs : 0 ≤ s) (ι : CubeDirection Λ M) :
    direction (s • S) ι = ((√s : ℝ) : ℂ) • direction S ι := by
  have h1 : ∀ a d : ℝ, √(s * a / d) = √s * √(a / d) := fun a d => by
    rw [mul_div_assoc, Real.sqrt_mul hs]
  have h2 : ∀ (p q : Λ × Fin M) (c w : ℂ), hermPair p q (((√s : ℝ) : ℂ) * c * w) =
      ((√s : ℝ) : ℂ) • hermPair p q (c * w) := fun p q c w => by
    ext r t
    simp only [hermPair, Matrix.smul_apply, smul_eq_mul, mul_assoc, map_mul, Complex.conj_ofReal, mul_add, mul_ite,
      mul_zero]
  rcases ι with ⟨x, a⟩ | ⟨p, im⟩ | ⟨β, a, a', im⟩
  · ext r t
    rw [Matrix.smul_apply]
    change (if r = (x, a) ∧ t = (x, a) then ((√(s * S x x / M) : ℝ) : ℂ) else 0) =
      ((√s : ℝ) : ℂ) * if r = (x, a) ∧ t = (x, a) then ((√(S x x / M) : ℝ) : ℂ) else 0
    split_ifs
    · rw [h1, Complex.ofReal_mul]
    · rw [mul_zero]
  · simp only [direction, Matrix.smul_apply, smul_eq_mul, h1, Complex.ofReal_mul, h2]
  · simp only [direction, Matrix.smul_apply, smul_eq_mul, h1, Complex.ofReal_mul, h2]

/-- The law of the input at time `s`: the Gaussian matrix with the variances `s S_{xy}/M`. -/
lemma map_hermitianBM {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W) (S : Matrix Λ Λ ℝ)
    (hsymm : ∀ x y, S x y = S y x) (hfar : ∀ x y, x ≠ y → ¬ (nnGraph Λ).Adj x y → S x y = 0) (s : ℝ≥0) :
    Measurable (fun ω => hermitianBM S W s ω) ∧
      P.map (fun ω => hermitianBM S W s ω) = gaussMatLaw (fun p q : Λ × Fin M => √((s : ℝ) * S p.1 q.1 / M)) := by
  obtain ⟨hm, hmap⟩ := QD.Lib.CoordLaw.map_coords (Λ := Λ) hW s
  have hin : Measurable fun v : CubeDirection Λ M → ℝ => QD.Lib.M6Path.input S v :=
    (QD.Lib.M6Path.continuous_input S).measurable
  have he : (fun ω => hermitianBM S W s ω) =
      (fun v => QD.Lib.M6Path.input S v) ∘ fun ω (ι : CubeDirection Λ M) => W ι.toLattice s ω := rfl
  refine ⟨he ▸ hin.comp hm, ?_⟩
  have hsc : QD.Lib.CoordLaw.coordLaw Λ M s =
      (QD.Lib.CoordLaw.coordLaw Λ M 1).map (fun g ι => √(s : ℝ) * g ι) := by
    have h1 : (gaussianReal 0 1).map (fun x : ℝ => √(s : ℝ) * x) = gaussianReal 0 s := by
      rw [gaussianReal_map_const_mul, mul_zero, mul_one]
      congr 1
      exact NNReal.eq (Real.sq_sqrt s.2)
    unfold QD.Lib.CoordLaw.coordLaw
    rw [Measure.pi_map_pi fun _ => (measurable_const_mul (√(s : ℝ))).aemeasurable]
    exact congrArg Measure.pi (funext fun _ => h1.symm)
  have hsm : Measurable fun (g : CubeDirection Λ M → ℝ) ι => √(s : ℝ) * g ι :=
    Measurable.of_eval fun ι => (measurable_pi_apply ι).const_mul _
  have hcomp : ((fun v => QD.Lib.M6Path.input S v) ∘ fun (g : CubeDirection Λ M → ℝ) ι => √(s : ℝ) * g ι) =
      QD.Lib.M6Path.input ((s : ℝ) • S) := by
    funext g
    change QD.Lib.M6Path.input S (fun ι => √(s : ℝ) * g ι) = QD.Lib.M6Path.input ((s : ℝ) • S) g
    unfold QD.Lib.M6Path.input
    refine Finset.sum_congr rfl fun ι _ => ?_
    change ((√(s : ℝ) * g ι : ℝ) : ℂ) • direction S ι = (g ι : ℂ) • direction ((s : ℝ) • S) ι
    rw [Complex.ofReal_mul, mul_comm, mul_smul]
    exact (congrArg ((g ι : ℂ) • ·) (direction_smul S s.2 ι)).symm
  rw [he, ← Measure.map_map hin hm, hmap, hsc, Measure.map_map hin hsm, hcomp]
  exact map_input ((s : ℝ) • S) (fun x y => congrArg ((s : ℝ) * ·) (hsymm x y))
    (fun x y hxy h => by rw [Matrix.smul_apply, hfar x y hxy h, smul_zero])

/-- The walk matrix vanishes away from the diagonal and the nearest-neighbour graph. -/
lemma walk_far (c : Cond) (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {x y : Λ} (hxy : x ≠ y)
    (h : ¬ (nnGraph Λ).Adj x y) : walkMatrix c Λ x y = 0 := by
  by_contra h0
  refine h ?_
  have hb : ∀ p : Λ × Λ, p ∈ QD.Lib.Smooth.bonds Λ → IsNNBond p.1.1 p.2.1 := by
    intro p hp
    obtain ⟨i, hi⟩ := QD.Lib.Smooth.mem_bonds.1 hp
    have : ∀ j, (p.1.1 j - p.2.1 j).natAbs = if j = i then 1 else 0 := fun j => by
      simp only [hi, coordVec, Pi.add_apply, Pi.single_apply]
      split_ifs <;> omega
    simp only [IsNNBond, this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [nnGraph, SimpleGraph.fromRel_adj]
  refine ⟨hxy, ?_⟩
  rcases (QD.Lib.Smooth.isWalk_walkMatrix c hc hdeg).near x y hxy h0 with h1 | h1
  · exact Or.inl (hb _ h1)
  · exact Or.inr (hb _ h1)

/-- The walk matrix is at least `c_*` on the edges of the nearest-neighbour graph. -/
lemma le_walk_of_adj {cstar : ℝ} (hcs : 0 ≤ cstar) (c : Cond) (hc : ∀ x j, cstar ≤ c x j)
    (hdeg : ∀ x, c.degree x ≤ 1 / 2) {x y : Λ} (h : (nnGraph Λ).Adj x y) : cstar ≤ walkMatrix c Λ x y := by
  have hnn : IsNNBond x.1 y.1 := by
    rw [nnGraph, SimpleGraph.fromRel_adj] at h
    rcases h.2 with h | h
    · exact h
    · unfold IsNNBond at h ⊢
      rw [← h]
      exact Finset.sum_congr rfl fun i _ => by omega
  have hsum : ∑ i, (x.1 i - y.1 i).natAbs = 1 := hnn
  obtain ⟨i, hi, h0⟩ : ∃ i, (x.1 i - y.1 i).natAbs = 1 ∧ ∀ j, j ≠ i → x.1 j = y.1 j := by
    obtain ⟨i, hi⟩ : ∃ i, (x.1 i - y.1 i).natAbs ≠ 0 := by
      by_contra hcon
      push Not at hcon
      rw [Finset.sum_eq_zero fun i _ => hcon i] at hsum
      exact zero_ne_one hsum
    have hsplit := Finset.add_sum_erase Finset.univ (fun i => (x.1 i - y.1 i).natAbs) (Finset.mem_univ i)
    refine ⟨i, by omega, fun j hj => ?_⟩
    have hj' := Finset.single_le_sum (f := fun i => (x.1 i - y.1 i).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)
    omega
  have hcase : y.1 = x.1 + coordVec i ∨ x.1 = y.1 + coordVec i := by
    rcases Int.natAbs_eq_iff.1 hi with h1 | h1
    · refine Or.inr (funext fun j => ?_)
      by_cases hj : j = i
      · subst hj
        simp only [coordVec, Pi.add_apply, Pi.single_eq_same]
        omega
      · simp [coordVec, hj, h0 j hj]
    · refine Or.inl (funext fun j => ?_)
      by_cases hj : j = i
      · subst hj
        simp only [coordVec, Pi.add_apply, Pi.single_eq_same]
        omega
      · simp [coordVec, hj, h0 j hj]
  rcases hcase with h1 | h1
  · exact (QD.Lib.Smooth.walkMatrix_bond (p := (x, y)) hcs hc hdeg (QD.Lib.Smooth.mem_bonds.2 ⟨i, h1⟩)).1
  · rw [QD.Lib.Walk.walkMatrix_symm x y]
    exact (QD.Lib.Smooth.walkMatrix_bond (p := (y, x)) hcs hc hdeg (QD.Lib.Smooth.mem_bonds.2 ⟨i, h1⟩)).1

/-- The law of `H^Λ_s`, `θ ≤ s ≤ 1`, is a block Gaussian law of §9 on the nearest-neighbour graph of `Λ`, with the
constants `θ c_*` and `1`. -/
lemma isBlockGaussianLaw_time {cstar θ s : ℝ} (hcs : 0 ≤ cstar) (hcs' : cstar ≤ 1 / 2) (hθ : 0 ≤ θ) (hθs : θ ≤ s)
    (hs1 : s ≤ 1) (c : Cond) (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) :
    M5.IsBlockGaussianLaw (nnGraph Λ) (θ * cstar) 1 M
      (gaussMatLaw fun p q : Λ × Fin M => √(s * walkMatrix c Λ p.1 q.1 / M)) := by
  have hc0 : ∀ x j, 0 ≤ c x j := fun x j => hcs.trans (hc x j)
  have hs0 : 0 ≤ s := hθ.trans hθs
  have hone : ∀ x y : Λ, s * walkMatrix c Λ x y ≤ 1 := fun x y => by
    refine (mul_le_of_le_one_left (QD.Lib.Walk.walkMatrix_nonneg hc0 hdeg x y) hs1).trans ?_
    rw [← QD.Lib.Walk.walkMatrix_row_sum (cf := c) x]
    exact Finset.single_le_sum (fun z _ => QD.Lib.Walk.walkMatrix_nonneg hc0 hdeg x z) (Finset.mem_univ y)
  refine ⟨fun x y => s * walkMatrix c Λ x y / M, fun x y => congrArg (fun t => s * t / (M : ℝ)) (QD.Lib.Walk.walkMatrix_symm x y),
    fun x => ⟨?_, ?_⟩, fun x y h => ⟨?_, ?_⟩, fun x y hxy h => ?_, rfl⟩
  · refine div_le_div_of_nonneg_right (mul_le_mul hθs ?_ hcs hs0) (Nat.cast_nonneg M)
    exact hcs'.trans (QD.Lib.Walk.half_le_walkMatrix_diag hc0 hdeg x)
  · exact div_le_div_of_nonneg_right (hone x x) (Nat.cast_nonneg M)
  · exact div_le_div_of_nonneg_right (mul_le_mul hθs (le_walk_of_adj hcs c hc hdeg h) hcs hs0) (Nat.cast_nonneg M)
  · exact div_le_div_of_nonneg_right (hone x y) (Nat.cast_nonneg M)
  · change s * walkMatrix c Λ x y / (M : ℝ) = 0
    rw [walk_far c hc0 hdeg hxy h, mul_zero, zero_div]

end QD.Lib.CubeLaw
