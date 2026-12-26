module

public import QD.Lib.DiagonalBound
public import QD.Lib.CubeLaw
public import QD.Lib.MomentKernel
public import QD.Lib.PersistShared
public import QD.Statements.M5.M5Directions

/-!
# Library: the diagonal argument at a prescribed time ((10.3), proof of Lemma 10.11)

`diagonal_event`: at a time `s ∈ [1/2, 1)`, outside an event of probability at most `n³ e^{-M}`, every solution `g` of the
shifted equation for `H^Λ_s` with the path estimates
* `|g_x - msc| ≤ ε`, `‖G_{xx}‖ ≤ K` (from (10.2), with `ε, Kε ≤ ε₀`),
* `X⁺_{xy} ≤ C₂ (1 + |x - y|_∞)⁻¹` (from (10.4), since `f_h ≤ (1 + |x - y|_∞)⁻¹`)
satisfies `c₁ ⪯ Im G_{xx} ⪯ C₁` and `‖G_{xx}‖ ≤ C₁` at every site. The constants `c₁, C₁, ε₀` and the side `l` of the local
cubes depend only on `I = [a, b']`, `c_*` and `C₂` (not on the order, the power `b`, `M` or `n`), as states.

Proof: the deterministic count (`QD.Lib.DiagonalBound.eigDesc_of_bounds`) gives the event `𝓔_{Λ'}(b₀)` of (9.4) for
`G⁰ = (H - z⁰)⁻¹` on a cube `Λ'` of side `l` about each site; (9.5) of Proposition 9.2, for the law of `H^Λ_s`
(`QD.Lib.CubeLaw`), bounds `‖G⁰_{xx}‖` and `‖((Im G⁰)_{xx})⁻¹‖` by `e^{500β}` outside probability `e^{CMl³ - Mβ/8} ≤ e^{-M}`
per site; `QD.Lib.DiagonalBound.diag_of_bounds` concludes. "Since the path estimates imply the count, the joint probability bound
applies without conditioning the Gaussian law on those estimates."
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexOrder NNReal ENNReal

namespace QD.Lib.DiagonalEvent

open QD.Lib.DiagonalBound QD.Lib.DiagonalCount

universe u

/-- The semicircle value has imaginary part at least `κ = √((4 - A²)/64)` on `|E| ≤ A < 2`, `0 ≤ η ≤ 1`. -/
lemma kappa_le_im {A E η : ℝ} (hE : |E| ≤ A) (hA : A < 2) (hη : 0 ≤ η) (hη1 : η ≤ 1) :
    √((4 - A ^ 2) / 64) ≤ (QD.Lib.Moment.mval E η).im ∧ ‖QD.Lib.Moment.mval E η‖ ≤ 1 := by
  obtain ⟨-, hpos, hn, -, hsq⟩ := QD.Lib.Moment.mval_facts hE hA hη hη1
  refine ⟨?_, hn⟩
  rw [← Real.sqrt_sq hpos.le]
  exact Real.sqrt_le_sqrt hsq

/-- **The diagonal argument at a prescribed time** ((10.3) and `‖G_{xx}‖ ≤ C`, proof of Lemma 10.11). -/
theorem diagonal_event (h5 : QD.M5Directions.Stmt) {a b' cstar C₂ : ℝ} (ha : -2 < a) (hab : a ≤ b') (hb : b' < 2)
    (hcs : 0 < cstar) (hcs' : cstar ≤ 1 / 12) (hC₂ : 0 ≤ C₂) :
    ∃ c₁ C₁ ε₀ : ℝ, 0 < c₁ ∧ 0 < C₁ ∧ 0 < ε₀ ∧ ∃ l M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ n : ℕ, l ≤ n →
    ∀ Λ : Finset (Fin 3 → ℤ), IsCubeOfSide Λ n → ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ E : ℝ, a ≤ E → E ≤ b' → ∀ η : ℝ, 0 ≤ η → η ≤ 1 → ∀ s : ℝ≥0, 1 / 2 ≤ (s : ℝ) → (s : ℝ) < 1 →
    ∀ ε K : ℝ, 0 ≤ ε → ε ≤ ε₀ → K * ε ≤ ε₀ →
    ∀ (Ω : Type u) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
      let S := walkMatrix c Λ
      let G : Ω → (Λ → ℂ) → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ω g =>
        shiftedResolvent (hermitianBM S W s ω) S s ⟨E, η⟩ g
      P {ω | ∃ g : Λ → ℂ, SolvesShifted (hermitianBM S W s ω) S s ⟨E, η⟩ g ∧
          (∀ x, ‖g x - QD.Lib.Moment.mval E η‖ ≤ ε) ∧ (∀ x, matOpNorm (block (G ω g) x x) ≤ K) ∧
          (∀ x y, (twoRes (G ω g) (G ω g)ᴴ x y).re ≤ C₂ * (1 + (supDist x.1 y.1 : ℝ))⁻¹) ∧
          ¬ ∀ x, (matImPart (block (G ω g) x x) - ((c₁ : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosSemidef ∧
            (((C₁ : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) - matImPart (block (G ω g) x x)).PosSemidef ∧
            matOpNorm (block (G ω g) x x) ≤ C₁} ≤
        ENNReal.ofReal ((n : ℝ) ^ 3 * Real.exp (-(M : ℝ))) := by
  set A := max |a| |b'| with hAdef
  have hA : A < 2 := max_lt (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ⟨by linarith, by linarith⟩)
  set κ := √((4 - A ^ 2) / 64) with hκdef
  have hκ : 0 < κ := Real.sqrt_pos.2 (by nlinarith [abs_nonneg a, le_max_left |a| |b'|])
  obtain ⟨C₅, hC₅, M₅, h5'⟩ := h5 (1 / 2 * cstar) 1 4 (by positivity) (by linarith)
  set R : ℕ := ⌈6912 * C₂ / κ ^ 2⌉₊ with hRdef
  set L' : ℕ := ⌈6912 * C₂ / κ ^ 2⌉₊ + 5 with hL'
  set l : ℕ := (2 * R + 1) * L' with hldef
  have hκ2 : 0 < κ ^ 2 := by positivity
  have hceil := Nat.le_ceil (6912 * C₂ / κ ^ 2)
  have hR : 6912 * C₂ ≤ ((R : ℝ) + 1) * κ ^ 2 := by
    have : 6912 * C₂ / κ ^ 2 ≤ R + 1 := by rw [hRdef]; linarith
    rwa [div_le_iff₀ hκ2] at this
  have hl5 : 5 ≤ l := by
    have h1 : 1 ≤ 2 * R + 1 := by omega
    have h2 : 5 ≤ L' := by omega
    calc 5 ≤ L' := h2
      _ = 1 * L' := (one_mul _).symm
      _ ≤ (2 * R + 1) * L' := Nat.mul_le_mul_right _ h1
  have hlN : 6912 * C₂ * (2 * (R : ℝ) + 1) ^ 3 ≤ ((l ^ 3 : ℕ) : ℝ) * κ ^ 2 := by
    have hL1 : (6912 * C₂ / κ ^ 2) ≤ (L' : ℝ) := by
      rw [hL']
      push_cast
      linarith
    have hL'1 : (1 : ℝ) ≤ L' := by rw [hL']; push_cast; linarith [Nat.cast_nonneg (α := ℝ) R]
    have hL3 : (L' : ℝ) ≤ (L' : ℝ) ^ 3 := by
      nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hL'1) (by linarith : (0 : ℝ) ≤ L'))
        (by linarith : (0 : ℝ) ≤ L' + 1)]
    have hC : 6912 * C₂ ≤ (L' : ℝ) ^ 3 * κ ^ 2 := by
      rw [div_le_iff₀ hκ2] at hL1
      nlinarith
    rw [hldef]
    push_cast
    have h0 : (0 : ℝ) ≤ (2 * R + 1) ^ 3 := by positivity
    nlinarith
  set b₀ : ℝ := max 1 (-Real.log (κ / 8)) with hb₀
  set β : ℝ := max b₀ (8 * (C₅ * (l : ℝ) ^ 3 + 1)) with hβ
  have hb₀β : b₀ ≤ β := le_max_left _ _
  have hexpb : Real.exp (-b₀) ≤ κ / 8 := by
    have : -b₀ ≤ Real.log (κ / 8) := by
      have := le_max_right 1 (-Real.log (κ / 8))
      linarith
    calc Real.exp (-b₀) ≤ Real.exp (Real.log (κ / 8)) := Real.exp_le_exp.2 this
      _ = κ / 8 := Real.exp_log (by positivity)
  set B : ℝ := Real.exp (500 * β) with hBdef
  have hB : 0 < B := Real.exp_pos _
  refine ⟨(3 * B)⁻¹, B + 1, κ / 4, by positivity, by positivity, by positivity, l, max M₅ 1, ?_⟩
  intro M hM n hn Λ hΛ c hc hdeg E hE1 hE2 η hη0 hη1 s hs1 hs2 ε K hε0 hε hKε Ω mΩ P ℱ W hW S G
  have hM5 : M₅ ≤ M := (le_max_left _ _).trans hM
  have hM1 : 1 ≤ M := (le_max_right _ _).trans hM
  obtain ⟨o, rfl⟩ := hΛ
  have hc0 : ∀ x j, 0 ≤ c x j := fun x j => hcs.le.trans (hc x j)
  have hS0 : ∀ x y, 0 ≤ S x y := QD.Lib.Walk.walkMatrix_nonneg hc0 hdeg
  have hS1 : ∀ x, ∑ y, S x y = 1 := QD.Lib.Walk.walkMatrix_row_sum
  obtain ⟨hHm, hmap⟩ := QD.Lib.CubeLaw.map_hermitianBM hW S (QD.Lib.Walk.walkMatrix_symm)
    (fun x y => QD.Lib.CubeLaw.walk_far c hc0 hdeg) s
  have hlaw : M5.IsBlockGaussianLaw (nnGraph (cube o n)) (1 / 2 * cstar) 1 M
      (P.map fun ω => hermitianBM S W s ω) := by
    rw [hmap]
    exact QD.Lib.CubeLaw.isBlockGaussianLaw_time hcs.le (by linarith) (by norm_num) hs1 hs2.le c hc hdeg
  -- the semicircle value and the scalar parameter `z⁰ = z + τ m`
  set m := QD.Lib.Moment.mval E η with hmdef
  have hEA : |E| ≤ A := abs_le.2 ⟨by linarith [neg_abs_le a, le_max_left |a| |b'|],
    by linarith [le_abs_self b', le_max_right |a| |b'|]⟩
  obtain ⟨hκm, hm1⟩ := kappa_le_im hEA hA hη0 hη1
  set z : ℂ := ⟨E, η⟩ with hz
  set z₀ : ℂ := z + ((1 - (s : ℝ) : ℝ) : ℂ) * m with hz₀
  have hτ0 : 0 < 1 - (s : ℝ) := by linarith
  have hz₀im : 0 < z₀.im := by
    rw [hz₀, Complex.add_im, Complex.im_ofReal_mul]
    have : 0 < m.im := lt_of_lt_of_le hκ hκm
    simp only [hz]
    positivity
  have hz₀n : ‖z₀‖ ≤ 4 := by
    have h1 : ‖z‖ ≤ 3 := by
      refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
      simp only [hz, abs_of_nonneg hη0]
      linarith [hEA]
    have h2 : ‖((1 - (s : ℝ) : ℝ) : ℂ) * m‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ0.le]
      nlinarith [norm_nonneg m]
    exact (norm_add_le _ _).trans (by linarith)
  have hM5' := h5' M hM5 n (cube o n) ⟨o, rfl⟩ _ hlaw z₀ hz₀im hz₀n b₀ β (le_max_left _ _) hb₀β
  -- the local cubes
  have hloc : ∀ x : cube o n, ∃ a' : Fin 3 → ℤ, M5.IsLocalRegion (cube o n) x.1 (cube a' l) :=
    fun x => isLocalRegion_cube hl5 hn x.2
  choose ax hax using hloc
  set bad : cube o n → Set (Matrix (cube o n × Fin M) (cube o n × Fin M) ℂ) := fun x =>
    {H' | M5.HasCount ((cube (ax x) l).subtype (· ∈ cube o n)) b₀ (matResolvent H' z₀) ∧
      Real.exp (500 * β) < max (matOpNorm (block (matResolvent H' z₀) x x))
        (matOpNorm (block (matImPart (matResolvent H' z₀)) x x)⁻¹)} with hbad
  have hcardl : ∀ x, ((cube (ax x) l).card : ℝ) = (l : ℝ) ^ 3 := fun x => by
    rw [QD.Lib.PersistShared.card_cube ⟨ax x, rfl⟩]
    push_cast
    rfl
  have hPbad : ∀ x, P ((fun ω => hermitianBM S W s ω) ⁻¹' bad x) ≤ ENNReal.ofReal (Real.exp (-(M : ℝ))) := by
    intro x
    refine (Measure.le_map_apply hHm.aemeasurable (bad x)).trans ((hM5'.1 x _ (hax x)).2.trans ?_)
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    rw [hcardl x]
    have h8 : 8 * (C₅ * (l : ℝ) ^ 3 + 1) ≤ β := le_max_right _ _
    have hMr : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    nlinarith
  -- the inclusion
  have hsub : {ω | ∃ g : cube o n → ℂ, SolvesShifted (hermitianBM S W s ω) S s ⟨E, η⟩ g ∧
          (∀ x, ‖g x - QD.Lib.Moment.mval E η‖ ≤ ε) ∧ (∀ x, matOpNorm (block (G ω g) x x) ≤ K) ∧
          (∀ x y, (twoRes (G ω g) (G ω g)ᴴ x y).re ≤ C₂ * (1 + (supDist x.1 y.1 : ℝ))⁻¹) ∧
          ¬ ∀ x, (matImPart (block (G ω g) x x) - (((3 * B)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosSemidef ∧
            (((B + 1 : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) - matImPart (block (G ω g) x x)).PosSemidef ∧
            matOpNorm (block (G ω g) x x) ≤ B + 1} ⊆ ⋃ x, (fun ω => hermitianBM S W s ω) ⁻¹' bad x := by
    rintro ω ⟨g, hg, hgm, hK, hX, hnot⟩
    push Not at hnot
    obtain ⟨x, hx⟩ := hnot
    have hH : (hermitianBM S W s ω).IsHermitian := QD.Lib.M6Path.isHermitian_input S _
    refine Set.mem_iUnion.2 ⟨x, ?_, ?_⟩
    · unfold M5.HasCount
      refine hexpb.trans ?_
      have hsubΛ : cube (ax x) l ⊆ cube o n := (hax x).2.1
      have hne : (cube (ax x) l).Nonempty := by
        rw [← Finset.card_pos, QD.Lib.PersistShared.card_cube ⟨ax x, rfl⟩]
        positivity
      exact eigDesc_of_bounds hH hS0 hS1 hs2 (z := z) hη0 hκ hκm hε0 (by linarith) hC₂ hM1 hg hgm hX hsubΛ hne
        hR (by rw [QD.Lib.PersistShared.card_cube ⟨ax x, rfl⟩]; exact hlN)
    · by_contra hle
      rw [not_lt, max_le_iff] at hle
      obtain ⟨h1, h2, h3⟩ := diag_of_bounds hH hS0 hS1 hs2 (z := z) hη0 hκ hκm hε0 (by linarith) (by linarith)
        hB hgm x (hK x) hle.1 hle.2
      by_cases hA1 : (matImPart (block (G ω g) x x) - (((3 * B)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosSemidef
      · by_cases hA2 : (((B + 1 : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) - matImPart (block (G ω g) x x)).PosSemidef
        · exact absurd h3 (not_le.2 (hx hA1 hA2))
        · exact hA2 h2
      · exact hA1 h1
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le P _).trans ?_)
  refine (Finset.sum_le_sum fun x _ => hPbad x).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Fintype.card_coe, QD.Lib.PersistShared.card_cube ⟨o, rfl⟩]
  push_cast
  rfl

end QD.Lib.DiagonalEvent
