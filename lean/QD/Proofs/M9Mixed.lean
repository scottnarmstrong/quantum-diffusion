module

public import QD.Proofs.M9Mixed.Crude
public import QD.Proofs.M9Mixed.DispNear
public import QD.Proofs.M9Mixed.Large
public import QD.Proofs.M9Mixed.WalkDist
public import QD.Statements.M7.Paramchange
public import QD.Statements.M9.M9Change
public import QD.Statements.M9.M9Mixed
public import QD.Statements.M9.M9Realrelative
public import QD.Lib.CubeBox
public import QD.Lib.InputchangeShared
public import QD.Lib.SolvesConj
public import QD.Lib.WardData

/-!
# Lemma 14.23 (the estimates of (G5) on the event). Helpers: `Symbol` and `Distance` (the comparison of `𝒞` with `Φ^Δ` in the
form
`Φ_a`), `WalkDist` (Lemma 5.11, the cell root mean squares and Lemma 5.17), `Near` (the semicircle values, the walk
kernels and the same-sign error), `Disp` and `DispNear` (the displacement errors at the parameters of `Z`), `Crude` (crude
bounds and excesses), `Large` (the largeness of `J` and `M`).

The inputs Lemma 14.19, Lemma 14.22 and Proposition 12.1 are not used: (3.2) and the comparisons (12.1)
are hypotheses of the statement, and the displacement errors at the parameters of `Z` follow from those comparisons, the block
tails and a finite geometric expansion of the two walk kernels.
-/

public section

open Filter
open scoped Matrix ENNReal ComplexConjugate Matrix.Norms.L2Operator

namespace QD.M9Mixed

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The Ward pair of the data at `(z₁, \bar z₂)`, from the two upper solutions. -/
lemma ward_near {H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H'.IsHermitian) {S : Matrix Λ Λ ℝ} {s : ℝ} {z₁ z₂ : ℂ}
    {g₁ g₂ : Λ → ℂ} (h₁ : SolvesShifted H' S s z₁ g₁) (h₂ : SolvesShifted H' S s z₂ g₂) :
    WardPair S (1 - s) (specGap z₁ (conj z₂)) (traceGap g₁ (fun x => conj (g₂ x)))
      (twoRes (shiftedResolvent H' S s z₁ g₁) (shiftedResolvent H' S s z₂ g₂)ᴴ) := by
  have hres := QD.Lib.InputchangeShared.res_conjTranspose hH S s z₂ g₂
  have h₂' : SolvesShifted H' S s (conj z₂) (fun x => conj (g₂ x)) := by
    refine ⟨?_, fun x => ?_⟩
    · rw [← QD.Lib.SolvesConj.shiftedArg_conjTranspose S s H' hH z₂ g₂]
      exact h₂.1.star
    · change conj (g₂ x) = _
      rw [← hres, h₂.2 x]
      simp only [siteTrace, Matrix.conjTranspose_apply, map_mul, map_sum, map_inv₀, map_natCast, Complex.star_def]
  rw [hres]
  exact (QD.Lib.WardData.data_pair h₁ h₂').1

/-- A box with sides at least `J` has sides at least `ℓ_J`. -/
lemma sides_ellOf {J : ℝ} (hJ : 1 ≤ J) {Q : Finset (Fin 3 → ℤ)} (h : IsBoxWithSidesAtLeast J Q) :
    IsBoxWithSidesAtLeast (ellOf J : ℝ) Q := by
  obtain ⟨lo, hi, hle, hQ, hs⟩ := h
  refine ⟨lo, hi, hle, hQ, fun i => ?_⟩
  have h0 : (0 : ℤ) ≤ boxSide lo hi i := by
    have h' : (0 : ℝ) ≤ (boxSide lo hi i : ℝ) := (zero_le_one.trans hJ).trans (hs i)
    exact_mod_cast h'
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le h0
  have h1 : ellOf J ≤ k := by
    refine Nat.ceil_le.2 ?_
    have h2 : J ^ Numbers.cellExp ≤ J := by
      refine (Real.rpow_le_rpow_of_exponent_le hJ ?_).trans (Real.rpow_one J).le
      rw [Numbers.cellExp]
      norm_num
    have h3 := hs i
    rw [hk, Int.cast_natCast] at h3
    exact h2.trans h3
  rw [hk, Int.cast_natCast]
  exact_mod_cast h1

/-- The parameter facts used by the proof. -/
lemma params_facts {p : M9.Params} (hp : p.Admissible) (hqS : ∃ k : ℕ, p.qStar = k) :
    2 ≤ p.B ∧ 0 < p.ν₀ ∧ p.ν₀ ≤ 1 ∧ p.γ₁ ≤ p.ν₀ / 4 ∧ 0 ≤ p.γ₄ ∧ p.γ₄ ≤ 1 / 1000 ∧ 0 < p.γ₃ ∧ 0 < p.q₀ ∧
      p.q₀ ≤ p.qMid := by
  obtain ⟨a1, a2, -, a4, a5, -, -, -, a9, -, a11, a12, a13, a14, a15⟩ := hp
  obtain ⟨k, hk⟩ := hqS
  have hmax : 0 ≤ max p.qStar p.m := le_max_of_le_left (hk ▸ Nat.cast_nonneg k)
  have hq : 0 < p.q₀ := by
    refine lt_of_le_of_lt ?_ a5
    exact mul_nonneg (by positivity) (by linarith)
  have hB : 2 ≤ p.B := by
    have h : 1000 * p.b₃ < p.B := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt a13
    have h4 : (2 : ℝ) ≤ 1000 * p.b₃ := by
      have : (1 : ℝ) ≤ 26000 * 10 ^ 16 := by norm_num
      linarith
    exact h4.trans h.le
  have hν1 : p.ν₀ ≤ 1 := a2.trans (by norm_num)
  have h6 : (10 : ℝ) ^ (-6 : ℤ) ≤ 1 / 4 := by norm_num
  have hγ1 : p.γ₁ ≤ p.ν₀ / 4 := by
    exact (a11.le.trans (mul_le_mul_of_nonneg_right h6 a1.le)).trans (le_of_eq (by ring))
  have hγ4 : p.γ₄ ≤ 1 / 1000 := by
    refine (a15.le.trans (min_le_right _ _)).trans ?_
    norm_num
  have hγ3 : 0 < p.γ₃ := by
    have e : p.γ₃ = (1 / 10) * min p.γ₂ (min (1 / (10 * p.B)) 0.1) := rfl
    rw [e]
    have hB0 : 0 < p.B := by linarith
    exact mul_pos (by norm_num) (lt_min a12 (lt_min (by positivity) (by norm_num)))
  exact ⟨hB, a1, hν1, hγ1, a14.le, hγ4, hγ3, hq, by linarith⟩

/-- The three norms of (12.1) are nonnegative. -/
lemma norms_nonneg [Nonempty Λ] (Y : Matrix Λ Λ ℂ) : 0 ≤ normInfInf Y ∧ 0 ≤ normOneOne Y ∧ 0 ≤ matOpNorm Y := by
  obtain ⟨x⟩ := ‹Nonempty Λ›
  refine ⟨?_, ?_, ?_⟩
  · exact (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans
      (Finset.le_sup' (fun i => ∑ j, ‖Y i j‖) (Finset.mem_univ x))
  · exact (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans
      (Finset.le_sup' (fun j => ∑ i, ‖Y i j‖) (Finset.mem_univ x))
  · rw [QD.Lib.BranchRegularity.matOpNorm_eq_norm]
    exact norm_nonneg _

/-- The bound `J^{-10}` terms of the two walk kernels are at most `J^{-1}`. -/
lemma kernel_powers {J Eb : ℝ} (hJ : 1 ≤ J) (hEb0 : 0 ≤ Eb) (hEb2 : Eb < 2) (hJs : 16 / ((4 - Eb ^ 2) * cv Eb ^ 3) ≤ J) :
    tauOf J * J ^ (-5 : ℝ) ≤ J⁻¹ ∧ 8 / (4 - Eb ^ 2) * (2 * (J ^ (-10 : ℝ) / cv Eb) / cv Eb ^ 2) ≤ J⁻¹ := by
  have hJ0 : 0 < J := by linarith
  have hcv := cv_pos hEb0 hEb2
  have hpow : ∀ t : ℝ, 1 ≤ t → J ^ (-t) ≤ J⁻¹ := fun t ht => by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hJ (neg_le_neg ht)
  constructor
  · rw [tauOf, ← Real.rpow_add hJ0, show (-2 : ℝ) + -5 = -7 by norm_num]
    exact hpow 7 (by norm_num)
  · have h4 : 0 < 4 - Eb ^ 2 := by nlinarith
    have e : 8 / (4 - Eb ^ 2) * (2 * (J ^ (-10 : ℝ) / cv Eb) / cv Eb ^ 2) =
        16 / ((4 - Eb ^ 2) * cv Eb ^ 3) * J ^ (-10 : ℝ) := by
      field_simp
      ring
    rw [e]
    refine (mul_le_mul_of_nonneg_right hJs (Real.rpow_nonneg hJ0.le _)).trans ?_
    have e2 : J * J ^ (-10 : ℝ) = J ^ (-9 : ℝ) := by
      conv_lhs => arg 1; rw [← Real.rpow_one J]
      rw [← Real.rpow_add hJ0]
      norm_num
    rw [e2]
    exact hpow 9 (by norm_num)

/-- **The same-sign error on the event.** -/
lemma sameSign_event [Nonempty Λ] {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    {J Eb E η CG m4 : ℝ} (hJ : 1000 ≤ J) (hEb0 : 0 ≤ Eb) (hEb2 : Eb < 2) (hE : |E| ≤ Eb)
    (hJs : 16 / ((4 - Eb ^ 2) * cv Eb ^ 3) ≤ J) (hm4 : J⁻¹ ≤ m4) (hCG : 6 ≤ CG) (hη : η ≤ J ^ (-10 : ℝ))
    {z₁ z₂ : ℂ} (i₁ : z₁.im = η) (i₂ : z₂.im = η) (b₁ : |z₁.re| ≤ Eb) (b₂ : |z₂.re| ≤ Eb) (p₁ : 0 < z₁.im)
    (p₂ : 0 < z₂.im) (r₁ : |z₁.re - E| ≤ J ^ (-10 : ℝ)) (r₂ : |z₂.re - E| ≤ J ^ (-10 : ℝ))
    {X Xp : Matrix Λ Λ ℂ}
    (hX : matOpNorm (X - Xp) + normInfInf (X - Xp) + normOneOne (X - Xp) ≤ J ^ (-5 : ℝ))
    (hXp : J ^ (-2 : ℝ) * matOpNorm (Xp - walkKernel (walkMatrix c Λ) (timeOf J) (mscBoundary E) (mscBoundary E)) ≤
      m4) :
    sameSignError (tauOf J) z₁.im X (walkKernel (walkMatrix c Λ) (timeOf J) (scStieltjes z₁) (scStieltjes z₂)) ≤
      CG * m4 := by
  have hJ0 : 0 < J := by linarith
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  have h10 : J ^ (-10 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num)
  have hηj : η ≤ J ^ (-2 : ℝ) := hη.trans (Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num))
  have q₁ : z₁.im ≤ 1 := i₁ ▸ hη.trans h10
  have q₂ : z₂.im ≤ 1 := i₂ ▸ hη.trans h10
  have n₁ := msc_near hEb2 hE b₁ p₁ q₁
  have n₂ := msc_near hEb2 hE b₂ p₂ q₂
  have k₁ := msc_near_le hEb0 hEb2 hE b₁ p₁ q₁ r₁ (i₁ ▸ hη)
  have k₂ := msc_near_le hEb0 hEb2 hE b₂ p₂ q₂ r₂ (i₂ ▸ hη)
  have hmE : ‖mscBoundary E‖ = 1 :=
    QD.Lib.BranchRegularity.norm_mscBoundary (QD.Lib.RealFactors.msc_im_lower hE hEb2).2.2
  have hτ : 0 < tauOf J := Real.rpow_pos_of_pos hJ0 _
  have hst : 1 - timeOf J = tauOf J := sub_sub_cancel _ _
  have hτ1 : tauOf J ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num)
  have e1 : timeOf J = 1 - tauOf J := rfl
  have hs0 : 0 ≤ timeOf J := by linarith
  have hs1 : timeOf J < 1 := by linarith
  have hXn : matOpNorm (X - Xp) ≤ J ^ (-5 : ℝ) := by
    refine le_trans ?_ hX
    rw [add_assoc]
    exact le_add_of_nonneg_right (add_nonneg (norms_nonneg _).1 (norms_nonneg _).2.1)
  have h := sameSign_near (c := c) hc hdeg (η := z₁.im) (m₄ := m4) hEb0 hEb2 hE hs0 hs1 p₁.le
    (by rw [hst, i₁]; exact hηj) n₁.2.2.1 n₂.2.2.1 n₁.1 n₂.1 hmE k₁ k₂ hXn (by rw [hst]; exact hXp)
  rw [hst] at h
  refine h.trans ?_
  obtain ⟨t1, t2⟩ := kernel_powers hJ1 hEb0 hEb2 hJs
  have hm0 : 0 ≤ m4 := (inv_nonneg.2 hJ0.le).trans hm4
  have := mul_le_mul_of_nonneg_right hCG hm0
  linarith

/-- **The displacement errors on the event.** -/
lemma disp_event [Nonempty Λ] (hM : 1 ≤ M) {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    {J Eb E η γ b N Cev ε : ℝ} {n : ℕ} (hJ : 1000 ≤ J) (hEb0 : 0 ≤ Eb) (hEb2 : Eb < 2) (hE : |E| ≤ Eb)
    (hJc : 4 / cv Eb ^ 3 ≤ J) (hCJ : |Cev| ≤ J) (hγ : γ ≤ 1 / 1000) (hcube : IsCubeOfSide Λ n)
    (hn : J ^ (90 : ℝ) ≤ n) (hnb : (n : ℝ) ≤ J ^ b) (hexp : J ^ (203 * b + 5) * Real.exp (-J) ≤ 1 / 2) (hN : 500 ≤ N)
    (hη0 : 0 < η) (hη : η ≤ J ^ (-10 : ℝ)) (hε : ε ≤ 1 / 20) {z : ℂ} (i₁ : z.im = η) (b₁ : |z.re| ≤ Eb)
    (r₁ : |z.re - E| ≤ J ^ (-10 : ℝ)) {G G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (i : Fin 3)
    (hdisp : displacementError (tauOf J) 0 i (twoRes G Gᴴ)
      (walkKernel (walkMatrix c Λ) (timeOf J) (mscBoundary E) (conj (mscBoundary E))) ≤ ε)
    (hX : matOpNorm (((tauOf J : ℝ) : ℂ) • twoRes G Gᴴ) ≤ Cev)
    (hpair : matOpNorm (twoRes G' G'ᴴ - twoRes G Gᴴ) + normInfInf (twoRes G' G'ᴴ - twoRes G Gᴴ) +
      normOneOne (twoRes G' G'ᴴ - twoRes G Gᴴ) ≤ J ^ (-5 : ℝ))
    (ht : BlockTailsAtMost (J ^ (1 + γ / 4)) ((n : ℝ) ^ (-N)) G)
    (ht' : BlockTailsAtMost (J ^ (1 + γ / 4)) ((n : ℝ) ^ (-N)) G') :
    displacementError (tauOf J) z.im i (twoRes G' G'ᴴ)
      (walkKernel (walkMatrix c Λ) (timeOf J) (scStieltjes z) (scStieltjes (conj z))) ≤ Numbers.displacementBound := by
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  have h10 : J ^ (-10 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num)
  have p₁ : 0 < z.im := i₁ ▸ hη0
  have q₁ : z.im ≤ 1 := i₁ ▸ hη.trans h10
  have n₁ := msc_near hEb2 hE b₁ p₁ q₁
  have k₁ := msc_near_le hEb0 hEb2 hE b₁ p₁ q₁ r₁ (i₁ ▸ hη)
  have hmE : ‖mscBoundary E‖ = 1 :=
    QD.Lib.BranchRegularity.norm_mscBoundary (QD.Lib.RealFactors.msc_im_lower hE hEb2).2.2
  have hXi : normInfInf (twoRes G' G'ᴴ - twoRes G Gᴴ) ≤ J ^ (-5 : ℝ) := by
    refine le_trans ?_ hpair
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (norms_nonneg _).2.2) (norms_nonneg _).2.1
  have hXo : normOneOne (twoRes G' G'ᴴ - twoRes G Gᴴ) ≤ J ^ (-5 : ℝ) := by
    refine le_trans ?_ hpair
    exact le_add_of_nonneg_left (add_nonneg (norms_nonneg _).2.2 (norms_nonneg _).1)
  have h := disp_near (c := c) hM hc hdeg hJ (cv_pos hEb0 hEb2) hJc hγ hcube hn hnb hexp hN p₁.le (i₁ ▸ hη)
    hmE n₁.2.2.1 n₁.1 k₁ i (hdisp.trans hε) (hX.trans ((le_abs_self _).trans hCJ)) hXi hXo ht ht'
  have hsc : scStieltjes (conj z) = conj (scStieltjes z) := QD.Lib.Semicircle.scStieltjes_conj z
  rw [hsc, Numbers.displacementBound]
  exact h

/-- **Lemma 14.23**. -/
theorem proof : QD.M1Exit.Stmt → QD.M1Variational.Stmt → QD.M9Change.Stmt → QD.M9Realrelative.Stmt →
    QD.Paramchange.Stmt → QD.M9Mixed.Stmt := by
  intro h1 h2 _ _ _ a b ha hab hb cstar hcs hcs'
  set A := max |a| |b| with hAdef
  have hA0 : 0 ≤ A := (abs_nonneg a).trans (le_max_left _ _)
  have hA2 : A < 2 := by
    refine max_lt (abs_lt.2 ⟨ha, by linarith⟩) (abs_lt.2 ⟨by linarith, hb⟩)
  have hAx : ∀ x ∈ Set.Icc a b, |x| ≤ A := fun x hx => by
    refine abs_le.2 ⟨?_, ?_⟩
    · have := neg_abs_le a
      have := le_max_left |a| |b|
      linarith [hx.1]
    · have := le_abs_self b
      have := le_max_right |a| |b|
      linarith [hx.2]
  set Eb : ℝ := (14 + A) / 8 with hEb
  have hEb0 : 0 ≤ Eb := by linarith
  have hEb2 : Eb < 2 := by linarith
  have hcv := cv_pos hEb0 hEb2
  refine ⟨1, 0, fun Cpr Cbulk hCpr hCbulk => ⟨1, 1, one_pos, one_pos, fun _ _ _ => 0, fun _ => 0, fun _ => 0, ?_⟩⟩
  intro p hp hqS _ _ _ _ _ Cemp _ _ _ _
  obtain ⟨hB, hν0, hν1, hγ1, hγ40, hγ4, hγ3, hq0, hqq⟩ := params_facts hp hqS
  have hCpr0 : 0 < Cpr := one_pos.trans_le hCpr
  refine ⟨500, fun N hN Cev C₁ => ?_⟩
  obtain ⟨K, ρ₀, J₁, hK, hρ₀, hJ₁, hwalk⟩ := walk_near h1 h2 hcs hcs' hEb0 hEb2 C₁
  refine ⟨max (max C₁ K) 10, 1 / 20, by norm_num, fun ε _ hε20 CG hCG Ca Ce => ?_⟩
  have hCG1 : C₁ ≤ CG := ((le_max_left _ _).trans (le_max_left _ _)).trans hCG
  have hCGK : K ≤ CG := ((le_max_right _ _).trans (le_max_left _ _)).trans hCG
  have hCG10 : 10 ≤ CG := (le_max_right _ _).trans hCG
  set κs : ℝ := 16 / ((4 - Eb ^ 2) * cv Eb ^ 3) with hκs
  set Kbig : ℝ := max (max J₁ (4 / cv Eb ^ 3)) (max (16 * Cbulk / (2 - A)) (max (8 / (2 - A)) κs)) with hKbig
  obtain ⟨J₂, hJ₂⟩ := eventually_atTop.1 (eventually_length Kbig p.ν₀ Cev (p.B ^ 3) hν0)
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 (eventually_M (B := p.B) (γ₃ := p.γ₃) hB hγ3 Ca Ce Cev J₂ hρ₀)
  refine ⟨M₀, fun M hM c hc hdeg j Λ _ n E 𝒢 Z hdatum => ?_⟩
  intro S J Jm s τ 𝒬 aj ej H' g gZ hH _ hpos hclauses hgZ hextra hcent hrel
  obtain ⟨hM1, hx0, hρ, hxinv, herr, hbA⟩ := hM₀ M hM
  set x0 := Real.exp ((M : ℝ) ^ Numbers.lengthExp) with hx0def
  set ρ := (M : ℝ) ^ (-(0.41 : ℝ)) with hρdef
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hJx : x0 ≤ J := QD.Lib.BulkInterval.lengthJ_zero_le (by linarith) j
  obtain ⟨cK, c1000, cν, cCν, cC, cexp⟩ := hJ₂ J (hx0.trans hJx)
  obtain ⟨xK, x1000, -⟩ := hJ₂ x0 hx0
  have hJ0 : 0 < J := by linarith
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  have hJJ₁ : J₁ ≤ J := ((le_max_left _ _).trans (le_max_left _ _)).trans cK
  have hJcv : 4 / cv Eb ^ 3 ≤ J := ((le_max_right _ _).trans (le_max_left _ _)).trans cK
  have hJA : 8 / (2 - A) ≤ J := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans cK
  have hJs : 16 / ((4 - Eb ^ 2) * cv Eb ^ 3) ≤ J :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans cK
  have hJm43 : J⁻¹ ≤ (M : ℝ) ^ (-(0.43 : ℝ)) := (inv_anti₀ (Real.exp_pos _) hJx).trans hxinv
  have hJρ : J⁻¹ ≤ ρ := hJm43.trans (Real.rpow_le_rpow_of_exponent_le hMR (by norm_num))
  have hρ0 : 0 ≤ ρ := (inv_nonneg.2 hJ0.le).trans hJρ
  have hpow : ∀ t : ℝ, 1 ≤ t → J ^ (-t) ≤ J⁻¹ := fun t ht => by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hJ1 (neg_le_neg ht)
  -- the datum
  change IsDatum p.B J (intervalJ (Set.Icc a b) M p.B Cbulk j) Λ n E 𝒢 Z at hdatum
  obtain ⟨hcube, hnlo, hnhi, hEI, hgrid, -, η, hηlo, hηhi, hZ⟩ := hdatum
  rw [Numbers.minSideExp] at hnlo
  rw [Numbers.paramExp] at hηhi hZ
  have haj : aj ≤ ρ := hbA j
  clear_value J aj ej Jm
  have hn1r : (1 : ℝ) ≤ n := (Real.one_le_rpow hJ1 (by norm_num : (0 : ℝ) ≤ 90)).trans hnlo
  have hn1 : 1 ≤ n := by exact_mod_cast hn1r
  have hη0 : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith) _) hηlo
  have hbox : IsBox Λ := QD.Lib.CubeBox.isBox_of_isCubeOfSide hcube hn1
  -- the bulk
  have h2A : 0 < 2 - A := by linarith
  have hE' : |E| ≤ (10 + 3 * A) / 8 := by
    have hx00 : 0 < x0 := Real.exp_pos _
    have hx1 : (1 : ℝ) ≤ x0 := by linarith
    have e2 : x0 ^ (-2 : ℝ) ≤ x0⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    have i1 : x0⁻¹ ≤ 1 / 2 := by
      rw [one_div]
      exact inv_anti₀ two_pos (by linarith)
    have hx16 : 16 * Cbulk / (2 - A) ≤ x0 :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans xK
    have i2 : Cbulk * (2 * x0⁻¹) ≤ (2 - A) / 8 := by
      rw [div_le_iff₀ h2A] at hx16
      rw [← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ hx00]
      linarith
    have hbe := QD.Lib.BulkInterval.bulkEnlargement_le (M := M) (B := p.B) hB hCbulk j (e2.trans i1)
    have h := QD.Lib.BulkInterval.abs_le_of_mem_intervalJ hab hAx hEI
    have h3 : Cbulk * (2 * x0 ^ (-2 : ℝ)) ≤ Cbulk * (2 * x0⁻¹) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e2 zero_le_two) hCbulk
    rw [← hx0def] at hbe
    linarith
  have hE : |E| ≤ Eb := by linarith
  have hJ10 : J ^ (-10 : ℝ) ≤ (2 - A) / 8 := by
    refine (hpow 10 (by norm_num)).trans ?_
    refine (inv_anti₀ (div_pos (by norm_num) h2A) hJA).trans_eq ?_
    rw [inv_div]
  have hE2 : E ^ 2 ≤ 4 := (QD.Lib.RealFactors.msc_im_lower hE hEb2).2.2
  have hmE : ‖mscBoundary E‖ = 1 := QD.Lib.BranchRegularity.norm_mscBoundary hE2
  -- the parameters of `Z`
  have hZf : ∀ z ∈ Z, z.im = η ∧ |z.re - E| ≤ J ^ (-10 : ℝ) ∧ |z.re| ≤ Eb ∧ 0 < z.im ∧ z.im ≤ 1 := by
    intro z hz
    obtain ⟨i1, i2⟩ := hZ z hz
    have i3 : |z.re| ≤ Eb := by
      have h := abs_add_le (z.re - E) E
      rw [sub_add_cancel] at h
      linarith
    exact ⟨i1, i2, i3, i1 ▸ hη0,
      i1 ▸ hηhi.trans (Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num))⟩
  -- the event
  have hreal : M9RealClauses S p Cpr Cemp J n E 𝒢 aj Cev ε N H' g := by
    split_ifs at hclauses
    · exact hclauses.1
    · exact hclauses.1
  obtain ⟨hG1, hG2, -, -, htail, hdisp⟩ := hreal
  obtain ⟨hcrude, hsame, -⟩ := hG1
  unfold M9ExtraClauses at hextra
  obtain ⟨-, -, -, hfac, -, hz, hpair, -⟩ := hextra
  have hg : ∀ x, g x = siteTrace (shiftedResolvent H' S s (E : ℂ) g) x := hpos.2.1.2
  have hcrudez : ∀ z ∈ Z, CrudeBoundsCore Cpr p.q₀ J (J ^ (3 * p.ν₀ / 4)) H' (shiftedResolvent H' S s z (gZ z)) :=
    fun z hzZ => by
      obtain ⟨-, hd5, hmid, -, -⟩ := hz z hzZ
      exact crude_near hCpr0 hq0 hqq (by linarith) hν0 hν1 cν hγ1 cCν hcrude hd5 hmid
  have hgz : ∀ z ∈ Z, ∀ x, ‖gZ z x - g x‖ ≤ J ^ (-7 : ℝ) := by
    intro z hzZ x
    obtain ⟨h7, -⟩ := hz z hzZ
    refine le_trans ?_ h7
    refine le_add_of_le_of_nonneg (le_ciSup (f := fun x => ‖gZ z x - g x‖) (Set.finite_range _).bddAbove x) ?_
    exact Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => by
      rw [QD.Lib.BranchRegularity.matOpNorm_eq_norm]
      exact norm_nonneg _
  have hst : 1 - s = tauOf J := sub_sub_cancel _ _
  have hτ : 0 < tauOf J := Real.rpow_pos_of_pos hJ0 _
  have hs0 : 0 ≤ s := by
    have h : tauOf J ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num)
    linarith
  have hs1 : s < 1 := by linarith
  have hc0 : ∀ x j, 0 ≤ c x j := fun x j => hcs.le.trans (hc x j)
  refine ⟨hcrudez, ?_, ?_, ?_, ?_⟩
  · -- the excesses
    intro z hzZ Q hQ hside
    obtain ⟨-, hd5, -⟩ := hz z hzZ
    have hsol := (hgZ z hzZ).2.1
    refine excess_near (a := aj) hM1 (by linarith) hν1 hg hcrude.2.1 hsol.2 (hcrudez z hzZ).2.1 hd5 (hgz z hzZ)
      (hG2 Q hQ (sides_ellOf hJ1 hside)).2 ?_
    rw [Numbers.formBoundExp, ← hρdef]
    have h4 := (hpow 4 (by norm_num)).trans hJρ
    have := mul_le_mul_of_nonneg_right (show 2 ≤ CG by linarith) hρ0
    linarith
  · -- the distance from the walk and the same-sign error
    intro z₁ hz₁ z₂ hz₂
    obtain ⟨i₁, r₁, b₁, p₁, q₁⟩ := hZf z₁ hz₁
    obtain ⟨i₂, r₂, b₂, p₂, q₂⟩ := hZf z₂ hz₂
    have S₁ := (hgZ z₁ hz₁).2.1
    have S₂ := (hgZ z₂ hz₂).2.1
    constructor
    · have hward := ward_near hH S₁ S₂
      rw [hst] at hward
      have h := hwalk Λ hbox c hc hdeg 𝒢 J ρ hJJ₁ hJρ hρ hgrid E aj (errorBoundE M p.B Ce p.γ₃ j) η hE haj (herr j)
        hη0 hηhi g (fun Q hQ hs => (hG2 Q hQ hs).1) z₁ z₂ i₁ i₂ b₁ b₂ r₁ r₂ (gZ z₁) (gZ z₂) (hgz z₁ hz₁)
        (hgz z₂ hz₂) _ _ hward (hcent z₁ hz₁ z₂ hz₂).1 hrel (hcent z₁ hz₁ z₂ hz₂).2
      refine h.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [Numbers.formBoundExp, ← hρdef]
      exact mul_le_mul_of_nonneg_right hCGK hρ0
    · have hXp := hsame
      rw [Numbers.sameSignExp] at hXp ⊢
      exact sameSign_event (c := c) hc0 hdeg c1000 hEb0 hEb2 hE hJs hJm43 (by linarith) hηhi i₁ i₂ b₁ b₂ p₁ p₂ r₁ r₂
        (hpair z₁ hz₁ z₂ hz₂).1 hXp
  · -- the displacement errors
    intro z hzZ i
    obtain ⟨i₁, r₁, b₁, p₁, q₁⟩ := hZf z hzZ
    obtain ⟨-, -, -, htz, -⟩ := hz z hzZ
    exact disp_event (c := c) hM1 hc0 hdeg c1000 hEb0 hEb2 hE hJcv cC hγ4 hcube hnlo hnhi cexp hN hη0 hηhi hε20 i₁ b₁ r₁
      i (hdisp i) hfac.1.2.1 (hpair z hzZ z hzZ).2 htail htz
  · -- (G6)
    intro z₁ hz₁ z₂ hz₂
    obtain ⟨hu, hr⟩ := hcent z₁ hz₁ z₂ hz₂
    exact ⟨hu, hr.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hCG1 (Real.rpow_nonneg hJ0.le _)))⟩

end QD.M9Mixed
