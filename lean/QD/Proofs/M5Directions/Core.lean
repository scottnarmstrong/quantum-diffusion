module

public import QD.Proofs.M5Directions.Test
public import QD.Proofs.M5Directions.Col
public import QD.Lib.GaussMatrix

/-!
# The probabilistic part of a one- or two-direction test

proof of Proposition 9.2. Condition on all the noise except that of one exposed column `𝒲°_{·c}`. The remaining
matrix fixes `𝒴°`, the count (9.30) and the other column. On the count, (9.29) for the projection of the transformed
column orthogonally to the other one gives the bound `(e ε² / ((q - 1) σ²))^{q-1}`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexOrder InnerProductSpace

namespace QD.M5Directions

open QD.Lib.SchurComplement QD.Lib.ImaginaryTools QD.Lib.GaussMatrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The decoupled matrix does not see the noise of a column exposed at a coordinate of `𝓘`. -/
lemma decouple_joinNoise (sd : ι → ι → ℝ) (I : Finset ι) {c : ι} (hc : c ∈ I)
    (f f' : {k // colPair (Iᶜ) {c} k} → ℝ) (y : {k // ¬ colPair (Iᶜ) {c} k} → ℝ) :
    decouple (gaussMatOfNoise sd (joinNoise _ f y)) I = decouple (gaussMatOfNoise sd (joinNoise _ f' y)) I := by
  ext a b
  simp only [decouple_apply]
  split_ifs with hab
  · rfl
  push Not at hab
  have h1 : ¬ colPair (Iᶜ) {c} (a, b) := by
    rintro (⟨-, hb⟩ | ⟨ha, -⟩)
    · exact hab.2 (by simp only [Finset.mem_singleton] at hb; exact hb ▸ hc)
    · exact hab.1 (by simp only [Finset.mem_singleton] at ha; exact ha ▸ hc)
  have h2 : ¬ colPair (Iᶜ) {c} (b, a) := by
    rintro (⟨-, hb⟩ | ⟨ha, -⟩)
    · exact hab.1 (by simp only [Finset.mem_singleton] at hb; exact hb ▸ hc)
    · exact hab.2 (by simp only [Finset.mem_singleton] at ha; exact ha ▸ hc)
  simp only [gaussMatOfNoise, joinNoise_apply, h1, h2, ↓reduceDIte]

/-- The exposed column is the linear image `colLin` of the noise. -/
lemma expCol_eq_colLin (sd : ι → ι → ℝ) (I : Finset ι) (c : ι) (g : ι × ι → ℝ) :
    expCol (gaussMatOfNoise sd g) I c = colLin sd (Iᶜ) {c} (Pi.single c 1) g := by
  funext a
  simp only [expCol, colLin, LinearMap.coe_mk, AddHom.coe_mk, Finset.mem_compl, Finset.sum_singleton,
    Pi.single_eq_same, mul_one]
  split_ifs <;> rfl

/-- `(K / (d σ²))^d ≤ (K / (m σ²))^m` for `m ≤ d` when the base at `m` is at most one. -/
lemma pow_div_le_pow_div {K σs : ℝ} (hK : 0 ≤ K) (hσ : 0 < σs) {m d : ℕ} (hm : 1 ≤ m) (hmd : m ≤ d)
    (hKm : K ≤ m * σs) : (K / (d * σs)) ^ d ≤ (K / (m * σs)) ^ m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (hm.trans hmd)
  have h1 : K / (d * σs) ≤ K / (m * σs) :=
    div_le_div_of_nonneg_left hK (by positivity) (by gcongr)
  have h2 : K / (m * σs) ≤ 1 := (div_le_one (by positivity)).2 hKm
  calc (K / (d * σs)) ^ d ≤ (K / (m * σs)) ^ d := by gcongr
    _ ≤ (K / (m * σs)) ^ m := pow_le_pow_of_le_one (by positivity) h2 hmd

omit [DecidableEq ι] in
lemma measurable_distSq {X : Type*} [MeasurableSpace X] {y w : X → ι → ℂ} (hy : Measurable y) (hw : Measurable w) :
    Measurable fun x => distSq (y x) (w x) := by
  have hn : Continuous fun u : ι → ℂ => nsq u := by
    unfold nsq; fun_prop
  have hd : Continuous fun p : (ι → ℂ) × (ι → ℂ) => ‖star p.2 ⬝ᵥ p.1‖ ^ 2 := by
    unfold dotProduct; fun_prop
  exact (hn.measurable.comp hy).sub ((hd.measurable.comp (hy.prodMk hw)).div (hn.measurable.comp hw))

lemma measurable_decoupled_resolvent (sd : ι → ι → ℝ) (I : Finset ι) (z : ℂ) :
    Measurable fun g : ι × ι → ℝ => matResolvent (decouple (gaussMatOfNoise sd g) I) z := by
  have : Measurable fun g => decouple (gaussMatOfNoise sd g) I - z • (1 : Matrix ι ι ℂ) := by
    simp_rw [decouple_gaussMatOfNoise]
    exact ((continuous_gauss _).sub continuous_const).measurable
  exact QD.Lib.ItoTools.measurable_matinv this

lemma measurable_expCol (sd : ι → ι → ℝ) (I : Finset ι) (c : ι) :
    Measurable fun g : ι × ι → ℝ => expCol (gaussMatOfNoise sd g) I c := by
  simp_rw [expCol_eq_colLin]
  exact (LinearMap.continuous_of_finiteDimensional _).measurable

omit [Fintype ι] [DecidableEq ι] in
/-- An entry of the matrix reads only the noise of its two ordered pairs. -/
lemma gaussMatOfNoise_joinNoise_apply {p : ι × ι → Prop} [DecidablePred p] (sd : ι → ι → ℝ) (f f' : {k // p k} → ℝ)
    (y : {k // ¬ p k} → ℝ) {a b : ι} (h1 : ¬ p (a, b)) (h2 : ¬ p (b, a)) :
    gaussMatOfNoise sd (joinNoise p f y) a b = gaussMatOfNoise sd (joinNoise p f' y) a b := by
  simp only [gaussMatOfNoise, joinNoise_apply, h1, h2, ↓reduceDIte]

/-- proof of Proposition 9.2 for one exposed column `c ∈ 𝓘`: on the count `λ_q((Im 𝒴°)_{𝓐𝓐}) ≥ t`, with
variances `≥ s` from `𝓐` to `c`, the transformed column `𝒴° 𝒲°_{·c}` is within `ε` of a vector `v` determined by the other
noise with probability at most `(e ε² / ((q - 1) s t / Im z))^{q-1}`. -/
theorem column_test (hB : QD.M5BallClaim.Stmt) (sd : ι → ι → ℝ) (hsd : ∀ a b, sd a b = sd b a) {z : ℂ}
    (hz : 0 < z.im) (I : Finset ι) {c : ι} (hc : c ∈ I) (A : Finset ι) (hA : ∀ a ∈ A, a ∉ I) {s t : ℝ} (hs : 0 < s)
    (hsA : ∀ a ∈ A, s ≤ sd a c ^ 2) (ht : 0 < t) {q : ℕ} (hq : 2 ≤ q) {ε : ℝ} (hε : 0 < ε)
    (hsmall : Real.exp 1 * ε ^ 2 ≤ ((q - 1 : ℕ) : ℝ) * (s * t / z.im))
    (v : (ι × ι → ℝ) → ι → ℂ) (hv : Measurable v)
    (hvj : ∀ f f' y, v (joinNoise (colPair (Iᶜ) {c}) f y) = v (joinNoise (colPair (Iᶜ) {c}) f' y)) :
    noiseLaw (ι × ι) {g | q ≤ eigCountAtLeast (compress (matImPart
          (matResolvent (decouple (gaussMatOfNoise sd g) I) z)) A) t ∧
        distSq (matResolvent (decouple (gaussMatOfNoise sd g) I) z *ᵥ expCol (gaussMatOfNoise sd g) I c) (v g) <
          ε ^ 2} ≤
      ENNReal.ofReal ((Real.exp 1 * ε ^ 2 / (((q - 1 : ℕ) : ℝ) * (s * t / z.im))) ^ (q - 1)) := by
  classical
  set p := colPair (Iᶜ) {c} with hp
  set Gf : (ι × ι → ℝ) → Matrix ι ι ℂ := fun g => matResolvent (decouple (gaussMatOfNoise sd g) I) z with hGf
  have hHerm : ∀ g, (decouple (gaussMatOfNoise sd g) I).IsHermitian := fun g =>
    isHermitian_decouple (gauss_isHermitian hsd g) I
  -- measurability of the event
  have hGm : Measurable Gf := measurable_decoupled_resolvent sd I z
  have hCm : Measurable fun g => compress (matImPart (Gf g)) A := by
    have hcont : Continuous fun Y : Matrix ι ι ℂ => compress (matImPart Y) A := by
      unfold compress rectBlock matImPart
      fun_prop
    exact hcont.measurable.comp hGm
  have hNm := measurable_eigCountAtLeast hCm (fun g => (isHermitian_matImPart _).submatrix _) t
  have hWm : Measurable fun g => expCol (gaussMatOfNoise sd g) I c := measurable_expCol sd I c
  have hXm : Measurable fun g => Gf g *ᵥ expCol (gaussMatOfNoise sd g) I c :=
    (Continuous.matrix_mulVec continuous_fst continuous_snd).measurable.comp (hGm.prodMk hWm)
  have hS : MeasurableSet {g | q ≤ eigCountAtLeast (compress (matImPart (Gf g)) A) t ∧
      distSq (Gf g *ᵥ expCol (gaussMatOfNoise sd g) I c) (v g) < ε ^ 2} :=
    (measurableSet_le measurable_const hNm).inter (measurableSet_lt (measurable_distSq hXm hv) measurable_const)
  refine noise_le_of_sections p hS fun y => ?_
  -- the sections
  set G₀ := Gf (joinNoise p 0 y) with hG₀
  have hG : ∀ f, Gf (joinNoise p f y) = G₀ := fun f => by
    simp only [hGf, hG₀]
    rw [decouple_joinNoise sd I hc f 0 y]
  set v₀ := v (joinNoise p 0 y) with hv₀def
  have hv₀ : ∀ f, v (joinNoise p f y) = v₀ := fun f => hvj f 0 y
  by_cases hcount : q ≤ eigCountAtLeast (compress (matImPart G₀) A) t
  swap
  · have : {f | joinNoise p f y ∈ {g | q ≤ eigCountAtLeast (compress (matImPart (Gf g)) A) t ∧
        distSq (Gf g *ᵥ expCol (gaussMatOfNoise sd g) I c) (v g) < ε ^ 2}} = ∅ := by
      ext f
      simp only [Set.mem_ofPred_eq, hG f, Set.mem_empty_iff_false, iff_false, not_and]
      exact fun h => absurd h hcount
    rw [this, measure_empty]
    exact bot_le
  have hIm : matImPart G₀ = (z.im : ℂ) • (G₀ᴴ * G₀) := (matImPart_resolvent (hHerm _) hz).1
  obtain ⟨d, hqd, b, hb, hbv, hform⟩ := exists_orth_frame hz hIm ht hcount v₀
  set B : Matrix ι (Fin d) ℂ := Matrix.of fun a j => WithLp.ofLp (b j) a with hB'
  set T : Matrix (Fin d) ι ℂ := Bᴴ * G₀ with hT
  have hd1 : 1 ≤ Fintype.card (Fin d) := by rw [Fintype.card_fin]; omega
  set σ := √(s * t / z.im) with hσdef
  have hσs : σ ^ 2 = s * t / z.im := Real.sq_sqrt (by positivity)
  have hσ : 0 < σ := Real.sqrt_pos.2 (by positivity)
  have hRB : Disjoint (Iᶜ) ({c} : Finset ι) := by
    rw [Finset.disjoint_singleton_right, Finset.mem_compl, not_not]; exact hc
  have hBx : ∀ x : Fin d → ℂ, B *ᵥ x = WithLp.ofLp (∑ j, x j • b j) := fun x => by
    funext a
    simp only [hB', Matrix.mulVec, dotProduct, Matrix.of_apply, WithLp.ofLp_sum, WithLp.ofLp_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hcov : ∀ x : Fin d → ℂ, σ ^ 2 * ∑ i, ‖x i‖ ^ 2 ≤
      ∑ a ∈ Iᶜ, (∑ b ∈ ({c} : Finset ι), sd a b ^ 2 * ‖(Pi.single c 1 : ι → ℂ) b‖ ^ 2) * ‖(Tᴴ *ᵥ x) a‖ ^ 2 := by
    intro x
    simp only [Finset.sum_singleton, Pi.single_eq_same, norm_one, one_pow, mul_one]
    rw [hT, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, ← Matrix.mulVec_mulVec, hBx]
    have hAI : A ⊆ Iᶜ := fun a ha => Finset.mem_compl.2 (hA a ha)
    calc σ ^ 2 * ∑ i, ‖x i‖ ^ 2 = s * (t / z.im * ∑ i, ‖x i‖ ^ 2) := by rw [hσs]; ring
      _ ≤ s * ∑ a ∈ A, ‖(G₀ᴴ *ᵥ WithLp.ofLp (∑ j, x j • b j)) a‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (hform x) hs.le
      _ = ∑ a ∈ A, s * ‖(G₀ᴴ *ᵥ WithLp.ofLp (∑ j, x j • b j)) a‖ ^ 2 := Finset.mul_sum _ _ _
      _ ≤ ∑ a ∈ A, sd a c ^ 2 * ‖(G₀ᴴ *ᵥ WithLp.ofLp (∑ j, x j • b j)) a‖ ^ 2 :=
          Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_right (hsA a ha) (sq_nonneg _)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hAI fun a _ _ => by positivity
  have key := col_ball_le hB sd hRB (Pi.single c 1) T hσ hε hd1 hcov y
  have hsub : {f | joinNoise p f y ∈ {g | q ≤ eigCountAtLeast (compress (matImPart (Gf g)) A) t ∧
        distSq (Gf g *ᵥ expCol (gaussMatOfNoise sd g) I c) (v g) < ε ^ 2}} ⊆
      {f | ∑ i, ‖(T *ᵥ colLin sd (Iᶜ) {c} (Pi.single c 1) (joinNoise (colPair (Iᶜ) {c}) f y)) i‖ ^ 2 ≤ ε ^ 2} := by
    intro f hf
    simp only [Set.mem_ofPred_eq, hG f, hv₀ f] at hf ⊢
    have h := sum_inner_sq_le_distSq hb hbv (G₀ *ᵥ expCol (gaussMatOfNoise sd (joinNoise p f y)) I c)
    rw [expCol_eq_colLin] at h hf
    refine le_trans (le_of_eq ?_) (h.trans hf.2.le)
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hT, ← Matrix.mulVec_mulVec, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  refine (measure_mono hsub).trans (key.trans (ENNReal.ofReal_le_ofReal ?_))
  rw [Fintype.card_fin, hσs]
  have hq1 : 1 ≤ q - 1 := by omega
  exact pow_div_le_pow_div (by positivity) (by positivity) hq1 (by omega) hsmall

/-- proof of Proposition 9.2: a one- or two-direction test. For tested coordinates `c₁, c₂` (equal for a diagonal
test), with counts on sets `𝓐₁, 𝓐₂` off `{c₁, c₂}` for the decoupled resolvent, `|𝒴_{c₁c₂}| > T` has probability at most twice
`(e / ((q - 1) s t T))^{q-1}`; the factor two allows either column. -/
theorem pair_test (hB : QD.M5BallClaim.Stmt) (sd : ι → ι → ℝ) (hsd : ∀ a b, sd a b = sd b a) {z : ℂ}
    (hz : 0 < z.im) (c₁ c₂ : ι) (A₁ A₂ : Finset ι) (hA₁ : ∀ a ∈ A₁, a ∉ ({c₁, c₂} : Finset ι))
    (hA₂ : ∀ a ∈ A₂, a ∉ ({c₁, c₂} : Finset ι)) {s t : ℝ} (hs : 0 < s) (hsA₁ : ∀ a ∈ A₁, s ≤ sd a c₁ ^ 2)
    (hsA₂ : ∀ a ∈ A₂, s ≤ sd a c₂ ^ 2) (ht : 0 < t) {q : ℕ} (hq : 2 ≤ q) {T : ℝ} (hT : 0 < T)
    (hsmall : Real.exp 1 ≤ ((q - 1 : ℕ) : ℝ) * (s * t * T)) :
    noiseLaw (ι × ι) {g |
        q ≤ eigCountAtLeast (compress (matImPart (matResolvent (decouple (gaussMatOfNoise sd g) {c₁, c₂}) z)) A₁) t ∧
        q ≤ eigCountAtLeast (compress (matImPart (matResolvent (decouple (gaussMatOfNoise sd g) {c₁, c₂}) z)) A₂) t ∧
        T < ‖matResolvent (gaussMatOfNoise sd g) z c₁ c₂‖} ≤
      2 * ENNReal.ofReal ((Real.exp 1 / (((q - 1 : ℕ) : ℝ) * (s * t * T))) ^ (q - 1)) := by
  classical
  set I : Finset ι := {c₁, c₂} with hI
  set ε := √(1 / (z.im * T)) with hεdef
  have hzT : 0 < z.im * T := mul_pos hz hT
  have hε2 : ε ^ 2 = 1 / (z.im * T) := Real.sq_sqrt (by positivity)
  have hε : 0 < ε := Real.sqrt_pos.2 (by positivity)
  have hbase : Real.exp 1 * ε ^ 2 / (((q - 1 : ℕ) : ℝ) * (s * t / z.im)) =
      Real.exp 1 / (((q - 1 : ℕ) : ℝ) * (s * t * T)) := by
    rw [hε2]
    field_simp
  have hsmall' : Real.exp 1 * ε ^ 2 ≤ ((q - 1 : ℕ) : ℝ) * (s * t / z.im) := by
    rw [hε2, mul_one_div, div_le_iff₀ hzT]
    calc Real.exp 1 ≤ ((q - 1 : ℕ) : ℝ) * (s * t * T) := hsmall
      _ = _ := by field_simp
  set Gf : (ι × ι → ℝ) → Matrix ι ι ℂ := fun g => matResolvent (decouple (gaussMatOfNoise sd g) I) z with hGf
  set v : ι → (ι × ι → ℝ) → ι → ℂ := fun c g =>
    if c₁ = c₂ then 0 else Gf g *ᵥ expCol (gaussMatOfNoise sd g) I c with hv
  have hvm : ∀ c, Measurable (v c) := fun c => by
    by_cases h : c₁ = c₂
    · simp only [hv, h, ↓reduceIte]; exact measurable_const
    · simp only [hv, h, ↓reduceIte]
      exact (Continuous.matrix_mulVec continuous_fst continuous_snd).measurable.comp
        ((measurable_decoupled_resolvent sd I z).prodMk (measurable_expCol sd I c))
  have hvj : ∀ {c c' : ι}, c ∈ I → c' ∈ I → c ≠ c' → ∀ f f' y,
      v c' (joinNoise (colPair (Iᶜ) {c}) f y) = v c' (joinNoise (colPair (Iᶜ) {c}) f' y) := by
    intro c c' hc hc' hcc' f f' y
    by_cases h : c₁ = c₂
    · simp only [hv, h, ↓reduceIte]
    simp only [hv, h, ↓reduceIte, hGf]
    rw [decouple_joinNoise sd I hc f f' y]
    congr 1
    funext a
    simp only [expCol]
    split_ifs with ha
    · rfl
    refine gaussMatOfNoise_joinNoise_apply sd f f' y ?_ ?_
    · rintro (⟨-, hb⟩ | ⟨ha', -⟩)
      · exact hcc' (Finset.mem_singleton.1 hb).symm
      · exact ha (by rw [show a = c from Finset.mem_singleton.1 ha']; exact hc)
    · rintro (⟨hb, -⟩ | ⟨hb, -⟩)
      · exact (Finset.mem_compl.1 hb) hc'
      · exact hcc' (Finset.mem_singleton.1 hb).symm
  have hc₁ : c₁ ∈ I := by simp [hI]
  have hc₂ : c₂ ∈ I := by simp [hI]
  -- the two column tests
  have h₁ : ∀ {c c' : ι} {A : Finset ι}, c ∈ I → c' ∈ I → (∀ a ∈ A, a ∉ I) → (∀ a ∈ A, s ≤ sd a c ^ 2) →
      (c₁ ≠ c₂ → c ≠ c') →
      noiseLaw (ι × ι) {g | q ≤ eigCountAtLeast (compress (matImPart (Gf g)) A) t ∧
        distSq (Gf g *ᵥ expCol (gaussMatOfNoise sd g) I c) (v c' g) < ε ^ 2} ≤
      ENNReal.ofReal ((Real.exp 1 / (((q - 1 : ℕ) : ℝ) * (s * t * T))) ^ (q - 1)) := by
    intro c c' A hc hc' hA hsA hne
    rw [← hbase]
    refine column_test hB sd hsd hz I hc A hA hs hsA ht hq hε hsmall' (v c') (hvm c') fun f f' y => ?_
    by_cases h : c₁ = c₂
    · simp only [hv, h, ↓reduceIte]
    · exact hvj hc hc' (hne h) f f' y
  set E₁ : Set (ι × ι → ℝ) := {g | q ≤ eigCountAtLeast (compress (matImPart (Gf g)) A₁) t ∧
      distSq (Gf g *ᵥ expCol (gaussMatOfNoise sd g) I c₁) (v c₂ g) < ε ^ 2} with hE₁
  set E₂ : Set (ι × ι → ℝ) := {g | q ≤ eigCountAtLeast (compress (matImPart (Gf g)) A₂) t ∧
      distSq (Gf g *ᵥ expCol (gaussMatOfNoise sd g) I c₂) (v c₁ g) < ε ^ 2} with hE₂
  have hsub : {g | q ≤ eigCountAtLeast (compress (matImPart (Gf g)) A₁) t ∧
      q ≤ eigCountAtLeast (compress (matImPart (Gf g)) A₂) t ∧
      T < ‖matResolvent (gaussMatOfNoise sd g) z c₁ c₂‖} ⊆ E₁ ∪ E₂ := by
    rintro g ⟨hq₁, hq₂, hY⟩
    have hdet := test_det (gauss_isHermitian hsd g) hz hT hY
    rw [← hε2] at hdet
    rcases hdet with h | h
    · exact Or.inl ⟨hq₁, h⟩
    · exact Or.inr ⟨hq₂, h⟩
  calc _ ≤ noiseLaw (ι × ι) (E₁ ∪ E₂) := measure_mono hsub
    _ ≤ noiseLaw (ι × ι) E₁ + noiseLaw (ι × ι) E₂ := measure_union_le _ _
    _ ≤ _ := by
      rw [two_mul]
      exact add_le_add (h₁ hc₁ hc₂ hA₁ hsA₁ id) (h₁ hc₂ hc₁ hA₂ hsA₂ fun h => Ne.symm h)

end QD.M5Directions
