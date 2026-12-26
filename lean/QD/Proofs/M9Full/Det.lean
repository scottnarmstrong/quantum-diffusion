module

public import QD.Lib.M9FullCore.FullPkg
public import QD.Statements.M9.M9Full
public import QD.Statements.M9.M9Removal
public import QD.Proofs.M9Full.Step
public import QD.Proofs.M9Full.Z0
public import QD.Proofs.M9Full.NumM
public import QD.Proofs.M9Full.NumN
public import QD.Lib.M9FullCore.SubEv
public import QD.Lib.M9FullCore.FullEv
public import QD.Lib.M9FullCore.Prob
public import QD.Proofs.M9Full.Glue
public import QD.Proofs.M9Full.RealG
public import QD.Proofs.M9Full.AtE
public import QD.Proofs.M9Full.SuppAt
public import QD.Proofs.M9Full.G1
public import QD.Proofs.M9Full.G2
public import QD.Proofs.M9Full.Forms
public import QD.Proofs.M9Full.Supp
public import QD.Proofs.M9Full.AgrSite
public import QD.Lib.M9FullCore.Floor
public import QD.Lib.M9FullCore.SuppFull
public import QD.Lib.RegularG2Mono
public import QD.Lib.RealFactors

/-!
# Lemma 14.20: the full cube on the good event

§14.15, on the good event of `QD.Lib.M9FullCore.GoodEv`.
-/

@[expose] public section

open Filter
open scoped Matrix ComplexConjugate ComplexOrder NNReal Matrix.Norms.L2Operator

namespace QD.M9Full

open QD.Lib.M9FullCore

/-- Dropping the middle term of a sum of norms. -/
lemma drop_mid {ι : Type*} [Fintype ι] [DecidableEq ι] {a c η : ℝ} (X : Matrix ι ι ℂ) (h : a + matOpNorm X + c ≤ η) :
    a + c ≤ η := by
  have h0 : 0 ≤ matOpNorm X := by rw [QD.Lib.Moment.matOpNorm_eq_norm]; exact norm_nonneg _
  linarith

lemma g2_num {eA X Ctl Cf Y t : ℝ} (hX : t ≤ X) (hX0 : 0 ≤ X) (hC : |Ctl| + 1 ≤ Cf) (hY : Y ≤ t) :
    eA + Ctl * X + Y ≤ eA + Cf * X := by
  have h1 : Ctl * X ≤ |Ctl| * X := mul_le_mul_of_nonneg_right (le_abs_self _) hX0
  have h2 : (|Ctl| + 1) * X ≤ Cf * X := mul_le_mul_of_nonneg_right hC hX0
  linarith

/-- The standing facts on the parameters and the bulk after the prefix. -/
lemma params_of {a b cstar Cpr Cbulk : ℝ} {p : M9.Params} {Cemp : ℝ}
    (hf : QD.Lib.M9FullCore.PrefixFacts a b cstar Cpr Cbulk p Cemp) :
    0 < cstar ∧ cstar ≤ 1 / 12 ∧ 1 ≤ Cpr ∧ 1 ≤ Cbulk ∧ 2 ≤ p.B ∧ 1 ≤ p.B ∧ 0 < p.ν₀ ∧ p.ν₀ ≤ 10 ^ (-16 : ℤ) ∧
      0 < p.γ₁ ∧ 2 * p.γ₁ < 0.0005 ∧ p.γ₁ < p.ν₀ / 2 ∧ 0 < p.q₀ ∧ p.q₀ ≤ p.qMid ∧ 1 ≤ p.qMid ∧ 0 < p.γ₄ ∧
      p.γ₄ ≤ 1 ∧ p.γ₄ < 10 ^ (-6 : ℤ) / 201 ∧
      (0 < p.γ₃ ∧ 10 * p.γ₃ ≤ p.γ₂ ∧ 10 * p.γ₃ ≤ 1 / (10 * p.B) ∧ 10 * p.γ₃ ≤ 0.1) ∧
      ∃ A₀ A : ℝ, 0 ≤ A₀ ∧ A₀ < 2 ∧ (∀ x ∈ Set.Icc a b, |x| ≤ A₀) ∧ A = 3 / 2 + A₀ / 4 ∧ 0 ≤ A ∧ A < 2 ∧
        0 < 4 - A ^ 2 := by
  obtain ⟨ha, hab, hb, hc0, hc1, hCpr, hCbulk, hp, hqs, -, -, hqMid, -, -⟩ := hf
  obtain ⟨-, -, -, hB2, -⟩ := QD.Lib.M9CellsShared.parameter_bounds hp hqs
  have hB1 : 1 ≤ p.B := by linarith
  obtain ⟨hν0, hν1, -, -, hq₀big, -, -, -, hq₀Mid, hγ0, hγν, hγ₂0, -, hγ40, hγ4lt⟩ := hp
  have hγ4' : p.γ₄ < 10 ^ (-6 : ℤ) / 201 := hγ4lt.trans_le (min_le_right _ _)
  have hγ41 : p.γ₄ ≤ 1 := by
    have h6 := hγ4'
    rw [show (10 : ℝ) ^ (-6 : ℤ) / 201 = 1 / 201000000 by norm_num] at h6
    linarith
  have hγsmall : 2 * p.γ₁ < 0.0005 := by
    have : (10 : ℝ) ^ (-6 : ℤ) * p.ν₀ ≤ 10 ^ (-6 : ℤ) * 10 ^ (-16 : ℤ) := by gcongr
    norm_num at this hγν ⊢; linarith
  have hγν2 : p.γ₁ < p.ν₀ / 2 := by
    have h6 := hγν
    rw [show (10 : ℝ) ^ (-6 : ℤ) = 1 / 1000000 by norm_num] at h6
    linarith
  have hq0pos : 0 < p.q₀ := by
    have : 0 ≤ max p.qStar p.m := by
      obtain ⟨k, hk⟩ := hqs; exact (le_max_left _ _).trans' (by rw [hk]; exact Nat.cast_nonneg k)
    linarith
  have hq₀q : p.q₀ ≤ p.qMid := by linarith
  have hqM1 : 1 ≤ p.qMid := by
    have : (1 : ℝ) ≤ p.q₀ := by
      have : 0 ≤ max p.qStar p.m := by
        obtain ⟨k, hk⟩ := hqs; exact (le_max_left _ _).trans' (by rw [hk]; exact Nat.cast_nonneg k)
      linarith
    linarith
  -- `γ₃`
  have hγ3 : 0 < p.γ₃ ∧ 10 * p.γ₃ ≤ p.γ₂ ∧ 10 * p.γ₃ ≤ 1 / (10 * p.B) ∧ 10 * p.γ₃ ≤ 0.1 := by
    have hB0 : 0 < 1 / (10 * p.B) := by positivity
    unfold M9.Params.γ₃
    refine ⟨by positivity, ?_, ?_, ?_⟩
    · linarith [min_le_left p.γ₂ (min (1 / (10 * p.B)) 0.1)]
    · linarith [min_le_right p.γ₂ (min (1 / (10 * p.B)) 0.1), min_le_left (1 / (10 * p.B)) (0.1 : ℝ)]
    · linarith [min_le_right p.γ₂ (min (1 / (10 * p.B)) 0.1), min_le_right (1 / (10 * p.B)) (0.1 : ℝ)]
  -- the bulk
  obtain ⟨A₀, hA₀0, hA₀2, hA₀x⟩ : ∃ A₀ : ℝ, 0 ≤ A₀ ∧ A₀ < 2 ∧ ∀ x ∈ Set.Icc a b, |x| ≤ A₀ :=
    ⟨max |a| |b|, (abs_nonneg a).trans (le_max_left _ _),
      max_lt (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ⟨by linarith, by linarith⟩), fun x hx =>
      abs_le.2 ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hx.1],
        by linarith [le_abs_self b, le_max_right |a| |b|, hx.2]⟩⟩
  obtain ⟨A, hA, hA0, hA2⟩ : ∃ A : ℝ, A = 3 / 2 + A₀ / 4 ∧ 0 ≤ A ∧ A < 2 := ⟨_, rfl, by linarith, by linarith⟩
  have h4A : 0 < 4 - A ^ 2 := by nlinarith
  exact ⟨hc0, hc1, hCpr, hCbulk, hB2, hB1, hν0, hν1, hγ0, hγsmall, hγν2, hq0pos, hq₀q, hqM1, hγ40, hγ41, hγ4', hγ3,
    A₀, A, hA₀0, hA₀2, hA₀x, hA, hA0, hA2, h4A⟩

/-- **The full cube on the good event.** -/
theorem det (hEnd : QD.Endnorm.Stmt) (hVar : QD.M1Variational.Stmt) (hAgr : QD.M2Agreement.Stmt)
    (hBoxes : QD.M2Boxes.Stmt) (hChg : QD.M9Change.Stmt) (hRem : QD.M9Removal.Stmt) (hTails : QD.M9Tails.Stmt)
    (hPar : QD.Paramchange.Stmt) (hCF : QD.M9ChangeformsClaim.Stmt) (hWalk : QD.M9WalkClaim.Stmt)
    (hPoly : QD.PolyinverseClaim.Stmt) :
    M9Prefix fun a b cstar Cpr Cbulk p Cemp =>
  ∀ Ccor N : ℝ, ∃ Cfull q₁₀ : ℝ, ∀ ε : ℝ, 0 < ε → ∃ εc₀ : ℝ, 0 < εc₀ ∧ ∀ εc : ℝ, 0 < εc → εc ≤ εc₀ →
  ∀ q₁ : ℝ, q₁₀ ≤ q₁ → ∀ Ca Ce : ℝ, 0 ≤ Ce → ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ j : ℕ, 1 ≤ j →
  ∀ (a₀ : Fin 3 → ℤ) (n : ℕ), lengthJ M p.B j ^ (90 : ℝ) ≤ n → (n : ℝ) ≤ lengthJ M p.B j ^ (p.B ^ 3) →
  ∀ E : ℝ, E ∈ intervalJ (Set.Icc a b) M p.B Cbulk j →
  ∀ 𝒢 : Finpartition (cube a₀ n), IsGridOfLevel (ellOf (lengthJ M p.B j)) (cube a₀ n) 𝒢 →
  ∀ 𝒢s : ∀ x : Fin 3 → ℤ, Finpartition (inwardSubcube a₀ n x ⌈lengthJ M p.B j ^ (80 : ℝ)⌉₊),
    (∀ x ∈ cube a₀ n, IsGridOfLevel (ellOf (lengthJ M p.B j)) _ (𝒢s x)) →
    (∀ x ∈ cube a₀ n, ∀ y ∈ cube a₀ n, (supDist y x : ℝ) + 6 * ellOf (lengthJ M p.B j) + 1 ≤
      (((⌈lengthJ M p.B j ^ (80 : ℝ)⌉₊ + 1) / 2 : ℕ) : ℝ) → (𝒢s x).part y = 𝒢.part y) →
  ∀ (Ω : Type) (W : LatticeDirection M → ℝ≥0 → Ω → ℝ) (ω : Ω),
    GoodEv p Cpr Cemp Ca Ce Ccor εc q₁ c j a₀ n E 𝒢s W ω →
    let S := walkMatrix c (cube a₀ n)
    let J := lengthJ M p.B j
    let Jm := lengthJ M p.B (j - 1)
    let H := hermitianBM S W (timeOf J).toNNReal ω
    ∃ g : cube a₀ n → ℂ, IsPositiveBranch H S (timeOf J) E g ∧
      M9FullClauses S p Cpr Cemp J n E 𝒢 (errorBoundA M p.B Ca (j - 1) + Cfull * (Jm ^ (-0.1 : ℝ) + J ^ (-0.0001 : ℝ)))
        (errorBoundE M p.B Ce p.γ₃ (j - 1) + Cfull * (Jm ^ (-0.1 : ℝ) + J ^ (-0.2 : ℝ))) Cfull ε N H g := by
  have hS : M9Prefix _ := sub_pkg hEnd hRem hTails hChg hPar
  have hC : M9Prefix _ := hChg
  have hR : M9Prefix _ := hRem
  refine ((hS.and hC).and hR).mono fun a b cstar Cpr Cbulk p Cemp hf h => ?_
  obtain ⟨⟨hS, hC⟩, hR⟩ := h
  obtain ⟨hc0, hc1, hCpr, hCbulk, hB2, hB1, hν0, hν1, hγ0, hγsmall, hγν2, hq0pos, hq₀q, hqM1, hγ40, hγ41, hγ4', hγ3,
    A₀, A, hA₀0, hA₀2, hA₀x, hA, hA0, hA2, h4A⟩ := params_of hf
  have hab : a ≤ b := hf.2.1
  -- the constants that do not depend on `Ccor`
  obtain ⟨Ck, c', hCk, hcw, hwk⟩ := walk_at hWalk hc0 hc1 hA0 hA2
  obtain ⟨cA, J₀A, hcA, hJ₀A, hAg⟩ := agreement_inward hAgr hB1
  obtain ⟨c₀f, Cf, J₀f, hc₀f, hFC⟩ := forms_change hCF hc0 hc1 hA0 hA2
  obtain ⟨β₁, c₁', Cb, εb, hβ₁, hc₁', hCb, hεb, hBand⟩ := band_consts hPoly
  obtain ⟨β₂, c₂', Cu, εu, hβ₂, hc₂', hCu, hεu, hAgU⟩ := agrU_consts hPoly
  obtain ⟨Kf, hKf, hFloor⟩ := sum_sq_le_formU hBoxes hVar hc0 hc1
  obtain ⟨h₀, hps⟩ := parStep_of hPar
  intro Ccor N
  obtain ⟨Cz, hCz, Ctl, hS⟩ := hS Ccor
  obtain ⟨N₀f, C₂, hC₂, hCf⟩ := hC (2 * Cz) 2 N (by positivity)
  obtain ⟨ε₀r, q₁₀r, hε₀r, hR⟩ := hR Ccor
  -- the tail precisions
  obtain ⟨N₀, hN₀, hN₀f⟩ : ∃ N₀ : ℝ, N₀ = max N₀f 1 ∧ N₀f ≤ N₀ := ⟨_, rfl, le_max_left _ _⟩
  have hN₀1 : 1 ≤ N₀ := hN₀ ▸ le_max_right _ _
  obtain ⟨aq, haq⟩ : ∃ aq : ℝ, aq = (p.qMid + 1) / 2 := ⟨_, rfl⟩
  have haq0 : 0 ≤ aq := by rw [haq]; positivity
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : ℝ, v₀ = √(4 - A ^ 2) / 4 := ⟨_, rfl⟩
  have hv₀0 : 0 < v₀ := by rw [hv₀]; positivity
  obtain ⟨Kd, hKd⟩ : ∃ Kd : ℝ, Kd = 2 / c₁' + 2 / c₂' := ⟨_, rfl⟩
  have hKd0 : 0 ≤ Kd := by rw [hKd]; positivity
  have hKd₁ : 2 ≤ Kd * c₁' := by
    rw [hKd, add_mul, div_mul_cancel₀ _ hc₁'.ne']
    linarith only [mul_nonneg (div_nonneg zero_le_two hc₂'.le) hc₁'.le]
  have hKd₂ : 2 ≤ Kd * c₂' := by
    rw [hKd, add_mul, div_mul_cancel₀ _ hc₂'.ne']
    linarith only [mul_nonneg (div_nonneg zero_le_two hc₁'.le) hc₂'.le]
  obtain ⟨N₁, hN₁e⟩ : ∃ N₁ : ℝ, N₁ = (Kd * Real.log (1 + ‖(β₁ : ℂ)‖ * 7 ^ 2) + Kd * Real.log (1 + β₂ * 3 ^ 2) + 49) / 90 + 10 :=
    ⟨_, rfl⟩
  have hNQ : 0 ≤ (Kd * Real.log (1 + ‖(β₁ : ℂ)‖ * 7 ^ 2) + Kd * Real.log (1 + β₂ * 3 ^ 2) + 49) / 90 := by
    have h1 : 0 ≤ Kd * Real.log (1 + ‖(β₁ : ℂ)‖ * 7 ^ 2) :=
      mul_nonneg hKd0 (Real.log_nonneg (by have := norm_nonneg (β₁ : ℂ); linarith only [this]))
    have h2 : 0 ≤ Kd * Real.log (1 + β₂ * 3 ^ 2) := mul_nonneg hKd0 (Real.log_nonneg (by linarith only [hβ₂]))
    positivity
  have hN₁ : 10 ≤ N₁ := by rw [hN₁e]; linarith only [hNQ]
  obtain ⟨Nb, hNb⟩ : ∃ Nb : ℝ, Nb = N₀ + 300 := ⟨_, rfl⟩
  obtain ⟨N', hN'⟩ : ∃ N' : ℝ, N' = N₀ + aq + 300 + N₁ := ⟨_, rfl⟩
  obtain ⟨CN, hCN, hAg⟩ := hAg N' (by rw [hN']; linarith only [hN₀1, haq0, hN₁])
  obtain ⟨q₁₀s, hS⟩ := hS Nb
  -- the constant of the lemma
  obtain ⟨Cfull, hCfull⟩ : ∃ Cfull : ℝ, Cfull = max (|Ctl| + 1) (max (48 * (|Ccor| + |Ctl|) + 30)
      (|Ccor| + 2 * Kf * (|Ctl| + 2 * |Cf| + 2) + 1)) := ⟨_, rfl⟩
  have hCf1 : |Ctl| + 1 ≤ Cfull := hCfull ▸ le_max_left _ _
  have hCf2 : 48 * (|Ccor| + |Ctl|) + 30 ≤ Cfull := hCfull ▸ (le_max_left _ _).trans (le_max_right _ _)
  have hCf3 : |Ccor| + 2 * Kf * (|Ctl| + 2 * |Cf| + 2) + 1 ≤ Cfull :=
    hCfull ▸ (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨Cfull, max q₁₀s q₁₀r, fun ε hε => ?_⟩
  -- the precisions
  obtain ⟨ε', hε'⟩ : ∃ ε' : ℝ, ε' = min ε (1 / 5) := ⟨_, rfl⟩
  have hε'0 : 0 < ε' := by rw [hε']; exact lt_min hε (by norm_num)
  have hε'ε : ε' ≤ ε := hε' ▸ min_le_left _ _
  have hε'5 : ε' ≤ 1 / 5 := hε' ▸ min_le_right _ _
  obtain ⟨εch, hεch, M₀ch, hCf⟩ := hCf (ε' / 2) (by positivity)
  obtain ⟨δs, hδs⟩ : ∃ δs : ℝ, δs = min (min 1 (Cz / 12)) (ε' / 48) := ⟨_, rfl⟩
  have hδs0 : 0 < δs := by rw [hδs]; exact lt_min (lt_min one_pos (by positivity)) (by positivity)
  have hδsz : δs ≤ Cz / 12 := hδs ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hδsε : δs ≤ ε' / 48 := hδs ▸ min_le_right _ _
  obtain ⟨εs₀, hεs₀, hS⟩ := hS δs hδs0
  obtain ⟨εa, hεa⟩ : ∃ εa : ℝ, εa = min (min (min εch (1 / 96)) (min (v₀ / 16) (c₀f / 2))) ((4 - A ^ 2) / 64) :=
    ⟨_, rfl⟩
  have hεa0 : 0 < εa := by
    rw [hεa]; exact lt_min (lt_min (lt_min hεch (by norm_num)) (lt_min (by positivity) (by positivity))) (by positivity)
  have hεach : εa ≤ εch := hεa ▸ (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεa96 : εa ≤ 1 / 96 := hεa ▸ (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεav : εa ≤ v₀ / 16 := hεa ▸ (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεac : εa ≤ c₀f / 2 := hεa ▸ (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hεaA : εa ≤ (4 - A ^ 2) / 64 := hεa ▸ min_le_right _ _
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = min (min (εa / 12) (Cz / 6)) (ε' / 24) := ⟨_, rfl⟩
  have he0 : 0 < e := by rw [he]; exact lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hea : e ≤ εa / 12 := he ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hez : e ≤ Cz / 6 := he ▸ (min_le_left _ _).trans (min_le_right _ _)
  have heε : e ≤ ε' / 24 := he ▸ min_le_right _ _
  refine ⟨min εs₀ (min (εa / 40) ε₀r), lt_min hεs₀ (lt_min (by positivity) hε₀r),
    fun εc hεc hεcle q₁ hq₁ Ca Ce hCe => ?_⟩
  have hεcs : εc ≤ εs₀ := hεcle.trans (min_le_left _ _)
  have hεc40 : εc ≤ εa / 40 := hεcle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεcr : εc ≤ ε₀r := hεcle.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨Ms, hS⟩ := hS εc hεc hεcs q₁ ((le_max_left _ _).trans hq₁) Ca Ce
  obtain ⟨Mr, hR⟩ := hR εc hεc hεcr q₁ ((le_max_right _ _).trans hq₁) Ca Ce
  obtain ⟨C0, hC0⟩ : ∃ C0 : ℝ, C0 = max (2 * Cz) (max (CN + 2) (2 ^ aq / Cz + 6)) := ⟨_, rfl⟩
  have evSub := sub_eventually (B := p.B) (γ₁ := 2 * p.γ₁) (Ccor := Ccor) (Ctl := Ctl) (Ca := Ca)
    (h₀ := max h₀ (max J₀A J₀f)) hB2 (by positivity) hγsmall (show 0 < εa / 4 by positivity) hA2 hA0
    (show (0 : ℝ) ≤ Cbulk by linarith only [hCbulk]) (show (0 : ℝ) < 1 / 2 - A₀ / 4 by linarith only [hA₀2])
  have evJ := QD.Lib.LengthLarge.eventually_forall_lengthJ hB1
    (full_ev_J (C₀ := C0) (show 0 < εa / 4 by positivity) one_pos hγ0)
  have evSmall := QD.Lib.LengthLarge.eventually_forall_lengthJ hB1 (full_small (B' := p.B ^ 3) (γ := p.γ₄ / 5)
    (Ck := Ck) (c' := c') (CN := CN) (Nb := Nb) (N' := N') (by positivity) hCk hcw hCN.le (by rw [hNb]; linarith only [hN₀1])
    (by rw [hN']; linarith only [hN₀1, haq0, hN₁]) he0)
  have evTwo := QD.Lib.LengthLarge.eventually_forall_lengthJ hB1 (eventually_ge_atTop (2 : ℝ))
  have evN := QD.Lib.LengthLarge.eventually_forall_lengthJ hB1 (lenN_ev Kd Cb Cu v₀ β₂ CN C₂ εb (β₁ : ℂ) hεb)
  have evJ2 := QD.Lib.LengthLarge.eventually_forall_lengthJ hB1 (numJ (C₂ := C₂) hKd0 hγν2 hεu)
  have evM := numM (Ccor := Ccor) (Ce := Ce) (Ca := Ca) hB2 (show -1 / 2 + p.γ₁ ≤ -0.1 by linarith only [hγsmall, hγ0])
    hγ3.1 he0.le hv₀0 (show 0 < 2 * √((4 - A ^ 2) / 64) by positivity)
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.1 (evSub.and (evJ.and (evSmall.and (evTwo.and (evN.and (evJ2.and
    (evM.and (eventually_ge_atTop 1))))))))
  refine ⟨max (max M₀ch Ms) (max Mr M₁), fun M hM c hc hdeg j hj a₀ n hn1 hn2 E hE 𝒢 h𝒢 𝒢s h𝒢s hpart Ω W ω hgood => ?_⟩
  intro S J Jm H
  have hMch : M₀ch ≤ M := (le_max_left _ _).trans ((le_max_left _ _).trans hM)
  have hMs : Ms ≤ M := (le_max_right _ _).trans ((le_max_left _ _).trans hM)
  have hMr : Mr ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans hM)
  obtain ⟨evSub, evJ, evSmall, evTwo, evN, evJ2, evM, hM1⟩ := hM₁ M ((le_max_right _ _).trans ((le_max_right _ _).trans hM))
  obtain ⟨⟨a1, a2, -, a4, a5, a6, a7, a8, a9, a10⟩, a11, a12, a13⟩ := evSub j hj
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := evJ j
  have hM0 : 0 < M := hM1
  -- the level
  have hJ2 : 2 ≤ J := a1
  have hJ0 : 0 < J := by linarith only [hJ2]
  have hJm2 : 2 ≤ Jm := evTwo (j - 1)
  have hJm0 : 0 < Jm := by linarith only [hJm2]
  have hJ1 : 1 ≤ J := by linarith only [hJ2]
  have hC0a : CN + 2 ≤ C0 := hC0 ▸ (le_max_left _ _).trans (le_max_right _ _)
  have hC0b : 2 ^ aq / Cz + 6 ≤ C0 := hC0 ▸ (le_max_right _ _).trans (le_max_right _ _)
  have hC0c : 2 * Cz ≤ C0 := hC0 ▸ le_max_left _ _
  have haqC : 0 ≤ 2 ^ aq / Cz := by positivity
  have hJ6 : 6 ≤ J := by linarith only [b2, hC0b, haqC]
  have hτ0 : 0 < tauOf J := Real.rpow_pos_of_pos hJ0 _
  have hτ1 : tauOf J ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num)
  have hτs : 1 - timeOf J = tauOf J := one_sub_timeOf J
  have hs0 : 0 ≤ timeOf J := by linarith only [hτs, hτ1]
  have hs1 : timeOf J < 1 := by linarith only [hτs, hτ0]
  have hη0 : 0 < J ^ (-10 : ℝ) := Real.rpow_pos_of_pos hJ0 _
  have hη1 : J ^ (-10 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num)
  have hc' : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  have hEA : |E| ≤ A := by
    have := QD.Lib.BulkInterval.abs_le_of_mem_intervalJ hab hA₀x hE
    rw [hA]; linarith only [this, a13]
  have hE2 : |E| ≤ 2 := by linarith only [hEA, hA2]
  have hEsq : E ^ 2 ≤ 4 := (QD.Lib.RealFactors.msc_im_lower hEA hA2).2.2
  have hJ90 : (1 : ℝ) ≤ J ^ (90 : ℝ) := Real.one_le_rpow hJ1 (by norm_num)
  have hn1' : (1 : ℝ) ≤ n := hJ90.trans hn1
  have hn1N : 1 ≤ n := by exact_mod_cast hn1'
  have hk : ⌈J ^ (80 : ℝ)⌉₊ ≤ n := by
    rw [Nat.ceil_le]; exact (Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)).trans hn1
  have hJk : J ≤ (⌈J ^ (80 : ℝ)⌉₊ : ℝ) := by
    calc J = J ^ (1 : ℝ) := (Real.rpow_one J).symm
      _ ≤ J ^ (80 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
      _ ≤ ⌈J ^ (80 : ℝ)⌉₊ := Nat.le_ceil _
  have hJn : J ≤ (n : ℝ) := hJk.trans (Nat.cast_le.2 hk)
  have : Nonempty (cube a₀ n) := QD.Lib.FContinuationShared.nonempty_of_cube ⟨a₀, rfl⟩ hn1N
  have hνJ : J ^ (p.ν₀ / 2) ≤ J := by
    calc J ^ (p.ν₀ / 2) ≤ J ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by
          have : p.ν₀ ≤ 1 := hν1.trans (by norm_num)
          linarith only [this])
      _ = J := Real.rpow_one J
  have hHerm : ∀ (Λ : Finset (Fin 3 → ℤ)) (c' : Cond),
      (hermitianBM (walkMatrix c' Λ) W (timeOf J).toNNReal ω : Matrix (Λ × Fin M) (Λ × Fin M) ℂ).IsHermitian ∧
        IsRangeOne (hermitianBM (walkMatrix c' Λ) W (timeOf J).toNNReal ω : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :=
    fun Λ c' => ⟨QD.Lib.M6Path.isHermitian_input _ _, QD.Lib.RangeOne.isRangeOne_sum_direction _ _⟩
  -- the subcubes: `sub_pkg`, Lemma 14.17
  obtain ⟨hHn, hsite⟩ := hgood
  choose hHx hDir V gt hCor using fun x : cube a₀ n => hsite x.1 x.2
  have hsub := fun x : cube a₀ n =>
    hS M hMs c hc hdeg j hj n hk hn2 _ (isCubeOfSide_inwardSubcube a₀ n x.1 _) E hE (𝒢s x.1) (h𝒢s x.1 x.2)
      (subInput p c j a₀ n x.1 W ω) (V x) (gt x) (hHerm _ c).1 (hHerm _ c).2 (hDir x) (hCor x)
  choose gE hgE using hsub
  choose g' hg' using fun x => (hgE x).2.2.2.2.2.2.2.2.2
  have hrem := fun x : cube a₀ n =>
    (hR M hMr c hc hdeg j hj _ (isCubeOfSide_inwardSubcube a₀ n x.1 _) E hE (𝒢s x.1) (h𝒢s x.1 x.2)
      (subInput p c j a₀ n x.1 W ω) (V x) (gt x) (hHerm _ c).1 (hHerm _ c).2 (hDir x) (hCor x)).2 (gE x) (hgE x).1
  -- the full cube at `z₀`
  obtain ⟨g₁, hg₁s, hg₁im⟩ := QD.Lib.UpperExists.upper_exists hM0 (hHerm (cube a₀ n) c).1
    (QD.Lib.Walk.walkMatrix_nonneg hc' hdeg) (QD.Lib.UpperUniqueHermitian.wardFacts_of_hermitian hM0
      (hHerm (cube a₀ n) c).1 _) hs0 hs1.le (⟨E, J ^ (-10 : ℝ)⟩ : ℂ) hη0
  have hup : IsUpperSolution H S (timeOf J) ⟨E, J ^ (-10 : ℝ)⟩ g₁ := ⟨hη0, hg₁s, hg₁im⟩
  have hup' : IsUpperSolution H S (1 - J ^ (-2 : ℝ)) ((E : ℂ) + ((J ^ (-10 : ℝ) : ℝ) : ℂ) * Complex.I) g₁ := by
    rw [upper_eq]; exact hup
  have hagree := fun x : cube a₀ n => hAg J n (le_of_max_le_left (le_of_max_le_right a2)) hn1N hn2 a₀ x.1 _ hk
    cstar hc0 hc1 c hc hdeg M hM1 W (timeOf J).toNNReal ω (hHn.trans hνJ) ((hHx x).trans hνJ) E g₁ (g' x) hE2 hup'
    (hg' x).1
  -- the hypotheses of `full_asm`
  obtain ⟨L, hL⟩ : ∃ L : ℕ, L = ⌈J ^ 3⌉₊ := ⟨_, rfl⟩
  have hL3 : J ^ 3 ≤ (L : ℝ) := hL ▸ Nat.le_ceil _
  have hC0n : C0 ≤ (n : ℝ) := b2.trans hJn
  obtain ⟨hη1n, hηprof, htl₁⟩ := eta_facts (n := (n : ℝ)) (CN := CN) (N' := N') (Nb := Nb) (N₀ := N₀) (a := aq)
    hCz haq0 (by linarith only [hN₀1]) (by rw [hN']; linarith only [haq0, hN₁]) (by rw [hN']; linarith only [hN₀1, hN₁])
    (by rw [hNb]; linarith only []) (by linarith only [hJ2, hJn]) (by linarith only [hC0a, hC0n]) (by
      have h2 : 2 ^ aq / Cz ≤ (n : ℝ) := by linarith only [hC0b, hC0n]
      rwa [div_le_iff₀ hCz, mul_comm] at h2)
  have hCz89 : 2 * Cz ≤ J ^ (89 : ℝ) := by
    have h1 : C0 ≤ J ^ (89 : ℝ) := by
      have h := b5
      rw [Real.rpow_neg hJ0.le, ← div_eq_mul_inv, div_le_one (by positivity)] at h
      exact h
    linarith only [h1, hC0c]
  have hrL : J ^ (1 + p.γ₄ / 5) ≤ (L : ℝ) := by
    refine le_trans ?_ hL3
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hJ1
      (by push_cast; linarith only [hγ41])
  have hδs2 : δs ≤ 1 := hδs ▸ (min_le_left _ _).trans (min_le_left _ _)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := asm_omega hM1 hk hc' hdeg hJ6 hEA hA2 a4 a6 a12 b4 (by positivity)
    (by linarith only [hγsmall]) hCz hCk hcw hCN hCpr hqM1 hn1 (hL ▸ b6) hL3 hrL hη1n (by rw [← haq]; exact hηprof) htl₁ hCz89 hεc.le hεc40 hδs0.le hδsz
    hea hez (evSmall j (n : ℝ) hn1 hn2 L hL3) h𝒢 hup
    (fun x => subInput p c j a₀ n x.1 W ω) gE g'
    (fun x => (hgE x).2.2.2.1) (fun x => (hg' x).2.1) (fun x => (hg' x).2.2.1) (fun x => (hg' x).2.2.2.1)
    (fun x => (hg' x).2.2.2.2.1) (fun x => (hg' x).2.2.2.2.2.1) (fun x => (hg' x).2.2.2.2.2.2.2.2.2.1)
    (fun x => (hg' x).2.2.2.2.2.2.2.2.2.2.1)
    (fun x σ y w => hwk J E _ _ hJ2 hJk (isCubeOfSide_inwardSubcube a₀ n x.1 _) hEA c hc hdeg σ y w)
    (fun σ y w => hwk J E n (cube a₀ n) hJ2 hJn ⟨a₀, rfl⟩ hEA c hc hdeg σ y w)
    (hagree (Classical.arbitrary _)).1.1 (fun x => (hagree x).1.2.1) (fun x => (hagree x).2 L (by
      have : (0 : ℝ) ≤ J ^ (52 : ℝ) := by positivity
      have : (0 : ℝ) ≤ J := by positivity
      have h6 := hL ▸ b6
      linarith only [h6, this, ‹(0 : ℝ) ≤ J ^ (52 : ℝ)›]))
  -- Lemma 14.19 on the full cube
  have hnear0 : 0 ≤ (⟨E, J ^ (-10 : ℝ)⟩ : ℂ).im ∧ ‖(⟨E, J ^ (-10 : ℝ)⟩ : ℂ) - E‖ ≤ 2 * J ^ (-10 : ℝ) ∧
      ((⟨E, J ^ (-10 : ℝ)⟩ : ℂ).im = 0 → (⟨E, J ^ (-10 : ℝ)⟩ : ℂ) = E) := by
    refine ⟨hη0.le, ?_, fun h => absurd h hη0.ne'⟩
    rw [norm_upper_sub_real hη0.le]; linarith only [hη0]
  have hnN₀ : (n : ℝ) ^ (-N₀) ≤ (n : ℝ) ^ (-N₀f) := Real.rpow_le_rpow_of_exponent_le hn1' (by linarith only [hN₀f])
  obtain ⟨⟨g, hg⟩, hall⟩ := hCf M hMch c hc hdeg j n hn2 (cube a₀ n) n ⟨a₀, rfl⟩ le_rfl 𝒢 h𝒢 E hE H (hHerm _ c).1
    (hHerm _ c).2 _ _ (Or.inr ⟨rfl, rfl⟩) ⟨E, J ^ (-10 : ℝ)⟩ g₁ hnear0 h1 h2 h3 (h4.trans hεach) (h5.trans hεach)
    (fun Q hQ => (h6 Q hQ).trans hεach) h7 (QD.Lib.BlockTails.blockTails_mono h8 le_rfl hnN₀)
  have hnearE : 0 ≤ (E : ℂ).im ∧ ‖(E : ℂ) - E‖ ≤ 2 * J ^ (-10 : ℝ) ∧ ((E : ℂ).im = 0 → (E : ℂ) = E) :=
    ⟨by simp, by rw [sub_self, norm_zero]; positivity, fun _ => rfl⟩
  obtain ⟨hgb, hgi, hgt, hgd⟩ := hall E g hnearE (isStabilityBranch_real hg)
  have hmOf : (fun z : ℂ => if z.im = 0 then mscBoundary z.re else scStieltjes z) ⟨E, J ^ (-10 : ℝ)⟩ =
      scStieltjes ⟨E, J ^ (-10 : ℝ)⟩ := by simp [hJ0.ne']
  rw [hmOf] at h4 h5 h6 h7
  -- back to `E` (`step_back`)
  obtain ⟨hR1, hR2⟩ : 1 ≤ J ^ (2 * p.γ₁) ∧ J ^ (2 * p.γ₁) = J ^ p.γ₁ * J ^ p.γ₁ :=
    ⟨a8, by rw [two_mul, Real.rpow_add hJ0]⟩
  have hγJ : 2 * Cz ≤ J ^ p.γ₁ := hC0c.trans b3
  have hJγ0 : 0 < J ^ p.γ₁ := Real.rpow_pos_of_pos hJ0 _
  have hblk₁ : ∀ x y : cube a₀ n, matOpNorm (block (shiftedResolvent H S (timeOf J) ⟨E, J ^ (-10 : ℝ)⟩ g₁) x y) ≤
      J ^ (2 * p.γ₁) := fun x y => by
    refine (h2 x y).trans ?_
    have hpr := QD.Lib.ProfileBounds.profile_le_one (Cpr := Cpr) (by linarith only [hCpr]) (by linarith only [hqM1])
      hJ0.le x.1 y.1
    have hpr0 : 0 ≤ profile Cpr p.qMid J x.1 y.1 := by unfold profile; positivity
    rw [hR2]
    calc 2 * Cz * J ^ p.γ₁ * profile Cpr p.qMid J x.1 y.1 ≤ 2 * Cz * J ^ p.γ₁ * 1 :=
          mul_le_mul_of_nonneg_left hpr (by positivity)
      _ ≤ J ^ p.γ₁ * J ^ p.γ₁ := by rw [mul_one]; exact mul_le_mul_of_nonneg_right hγJ hJγ0.le
  have hIm₁ : ∀ x : cube a₀ n, (matImPart (block (shiftedResolvent H S (timeOf J) ⟨E, J ^ (-10 : ℝ)⟩ g₁) x x) -
      (((J ^ (2 * p.γ₁))⁻¹ : ℝ) : ℂ) • 1).PosSemidef := fun x => by
    refine QD.Lib.PosSemidefShift.posSemidef_sub_smul_of_le (h3 x) ?_
    rw [hR2, Real.rpow_neg hJ0.le, ← mul_inv]
    exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_right hγJ hJγ0.le)
  obtain ⟨kap, hkap⟩ : ∃ kap : ℝ, kap = J ^ (-10 : ℝ) / (2 * √((4 - A ^ 2) / 64)) := ⟨_, rfl⟩
  have hkap0 : 0 ≤ kap := by rw [hkap]; positivity
  have hτ5 : 0 ≤ tauOf J * J ^ (-5 : ℝ) := by positivity
  have hsmall0 : εa + tauOf J * (2 * (256 / (4 - A ^ 2)) +
      32 * (J ^ (-10 : ℝ) / (2 * √((4 - A ^ 2) / 64))) * (tauOf J)⁻¹ ^ 2) ≤ 1 / 2 := by
    rw [mul_add]
    rw [mul_add] at a5
    linarith only [a5, a7, hτ5, hεa96]
  obtain ⟨st1, st2, st3, st4⟩ := step_back hEnd hc0 hc1 ⟨a₀, rfl⟩ hc hdeg hM1 (hHerm _ c).1 hJ2 hA2 hEA a4
    (fun z z' g' => hps J (le_of_max_le_left a2) cstar hc0 hc1 n (cube a₀ n) ⟨a₀, rfl⟩ c hc hdeg M hM0 H
      (hHerm _ c).1 z z' g') hup hR1 hblk₁ hIm₁ h5 hsmall0 a9 (a10 n hn2) hg
  -- the errors at `E`
  have hJ52 : (0 : ℝ) ≤ J ^ (52 : ℝ) := by positivity
  have hρL : 2 * J ^ (52 : ℝ) + L + 2 ≤ (((⌈J ^ (80 : ℝ)⌉₊ + 1) / 2 : ℕ) : ℝ) := by
    have h6 := hL ▸ b6
    linarith only [h6, hJ52, hJ0]
  have hL0 : 0 < L := by
    have : (0 : ℝ) < L := lt_of_lt_of_le (by positivity) hL3
    exact_mod_cast this
  have nPP : tauOf J * (J ^ (-5 : ℝ) + √27 * ((J ^ (-5 : ℝ) + (J ^ (-1 / 2 + p.γ₁) + Ccor * ((Jm / J) ^ 2 +
      Jm ^ (-0.1 : ℝ))) / tauOf J + 32 * (J ^ (-10 : ℝ) / (2 * √((4 - A ^ 2) / 64))) * (tauOf J)⁻¹ ^ 2) + e) +
      32 * (J ^ (-10 : ℝ) / (2 * √((4 - A ^ 2) / 64))) * (tauOf J)⁻¹ ^ 2) ≤ (M : ℝ) ^ (-Numbers.sameSignExp) := (evM j hj).1
  have hdε : 6 * (2 * δs + e) + ε' / 2 ≤ ε' := by linarith only [hδsε, heε]
  obtain ⟨hppM, hconj, hppμ, hdispE⟩ := errors_at_E hM1 hk hc' hdeg hJ2 hEA hA2 a4 hL0 hrL (by
      have h6 := hL ▸ b6
      linarith only [h6, hJ52, hJ0]) hCk hcw hCN.le hn1 hδs0.le he0.le (evSmall j (n : ℝ) hn1 hn2 L hL3)
    H g g₁ (fun x => subInput p c j a₀ n x.1 W ω) V gE g' gt (hagree (Classical.arbitrary _)).1.1
    (fun x => ⟨(hagree x).1.2.1, (hagree x).2 L hρL⟩) (fun x => (hg' x).2.2.2.1) (fun x => (hg' x).2.2.2.2.1)
    (fun x => (hg' x).2.2.2.2.2.2.2.2.1) (fun x => (hrem x).2.2.2.2.1) (fun x => (hCor x).2.2.2.2.2.2.1)
    (fun x σ y w => hwk J E _ _ hJ2 hJk (isCubeOfSide_inwardSubcube a₀ n x.1 _) hEA c hc hdeg σ y w)
    (fun σ y w => hwk J E n (cube a₀ n) hJ2 hJn ⟨a₀, rfl⟩ hEA c hc hdeg σ y w) st3 st4 h4 h5 a5
    (fun k => by simpa only [Complex.ofReal_im, Complex.ofReal_re, ite_true, hη0.ne', ite_false] using hgd k)
    nPP hdε
  have hagree' := hagree
  simp only [upper_eq] at hagree'
  have hg'' := hg'
  simp only [upper_eq] at hg''
  -- (G1), (G2) and the invertibility
  obtain ⟨nCR, hJεu, hJK⟩ := evJ2 j
  have hℓ : 0 < ellOf J := Nat.ceil_pos.2 (by positivity)
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9⟩ := poly_facts (γ := p.γ₄ / 5) hKd0 (by linarith only [hγ41]) hJK
  have hm2 : 2 * ellOf J + 1 ≤ (⌈J ^ (80 : ℝ)⌉₊ + 1) / 2 := by exact_mod_cast p2
  have hLℓ : 2 * (ellOf J : ℝ) ≤ L := by rw [hL]; exact p1
  have haJ : 0 ≤ errorBoundA M p.B Ca (j - 1) + Ctl * (Jm ^ (-0.1 : ℝ) + J ^ (-0.0001 : ℝ)) := by
    obtain x : cube a₀ n := Classical.arbitrary _
    have hne : (inwardSubcube a₀ n x.1 ⌈J ^ (80 : ℝ)⌉₊).Nonempty := ⟨x.1, mem_inwardSubcube_of_near x.2 (by
      rw [QD.Lib.Walk.supDist_self]; omega)⟩
    obtain ⟨Q, hQ⟩ := (𝒢s x.1).parts_nonempty (Finset.nonempty_iff_ne_empty.1 hne)
    exact (Real.sqrt_nonneg _).trans ((hgE x).2.2.2.1 Q ((𝒢s x.1).le hQ)
      (QD.Lib.GridBoxCells.isBoxWithSidesAtLeast_of_mem_parts hℓ (h𝒢s x.1 x.2) hQ)).1
  obtain ⟨md, hmd⟩ : ∃ md : ℕ, md = degOf Kd J := ⟨_, rfl⟩
  obtain ⟨hmd1, hmdK, hmdc₁, hmdb₁⟩ := hmd ▸ deg_facts (b := ‖(β₁ : ℂ)‖ * 7 ^ 2) hKd0 hKd₁ (by positivity) hJ1
  obtain ⟨-, -, hmdc₂, hmdb₂⟩ := hmd ▸ deg_facts (b := β₂ * 3 ^ 2) hKd0 hKd₂ (by positivity) hJ1
  have hδ2 := delta_le hJ1
  have nδ : tauOf J * ((1 / (1 + tauOf J)) ^ ⌈J ^ 4⌉₊ / tauOf J) ≤ εu ∧
      tauOf J * ((1 / (1 + tauOf J)) ^ ⌈J ^ 4⌉₊ / tauOf J) ≤ 1 :=
    ⟨hδ2.trans hJεu, hδ2.trans (Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num))⟩
  have nTiny := tiny_all (cd := ((cube a₀ n).card : ℝ)) (N' := N') (N₀ := N₀) (β₁ : ℂ) hKd0 hCb.le hCu.le hv₀0 hβ₂.le hc₁'.le hCN.le
    hγsmall (evN j) hn1 (by rw [← hN₁e, hN']; linarith only [hN₀1, haq0]) hN₀1 hmdK hmdc₁ hmdc₂ hmdb₁ hmdb₂ hδ2
    (by rw [QD.Lib.PersistShared.card_cube ⟨a₀, rfl⟩]; push_cast; ring)
  have nG2 := nTiny.2.2.2.2.2
  obtain ⟨hG1, hG2, hunit⟩ := real_g hM1 hk hc' hdeg hCpr hqM1 hq0pos hq₀q hJ2 hγ0.le hC₂ hEsq hHn nCR hℓ hm2 hLℓ
    (η := CN * (n : ℝ) ^ (-N')) (by positivity) haJ
    (g2_num (le_add_of_nonneg_left (Real.rpow_nonneg hJm0.le _))
      (add_nonneg (Real.rpow_nonneg hJm0.le _) (Real.rpow_nonneg hJ0.le _)) hCf1 nG2) g g₁
    (fun x => subInput p c j a₀ n x.1 W ω) gE g' hg hgb hgi
    hconj (show 5 * εa / 4 ≤ 1 / 12 by linarith only [hεa96]) hppM hdispE
    (by rw [Numbers.displacementBound]; exact hε'5) (fun x => (hgE x).2.2.2.1) (fun x => (hgE x).1.2.1)
    (fun x => (hgE x).2.1) (fun x => (hgE x).2.2.1) (fun y => st1 y y y)
    (fun x y hy => drop_mid _ ((hagree' x).2 L hρL y hy)) (fun x y => (hg'' x).2.2.2.2.2.1 y y y)
  -- the band data, (14.38) and (14.37)
  have hJm1 : 1 ≤ Jm := by linarith only [hJm2]
  have hv₀A : v₀ = √(4 - A ^ 2) / 4 := hv₀
  have nKap : J ^ (-7 : ℝ) + kap ≤ min (v₀ / 2) (c₀f / 4) ∧ kap ≤ v₀ ∧ tauOf J * J ^ (-5 : ℝ) ≤ 1 / 24 := by
    have h7 : 0 ≤ J ^ (-7 : ℝ) := Real.rpow_nonneg hJ0.le _
    have hk6 : J ^ (-7 : ℝ) + kap ≤ εa / 4 := by rw [hkap]; exact a6
    have hk5 : 0 ≤ tauOf J * (32 * (J ^ (-10 : ℝ) / (2 * √((4 - A ^ 2) / 64))) * (tauOf J)⁻¹ ^ 2) := by positivity
    have a5' := a5
    rw [mul_add] at a5'
    refine ⟨le_min ?_ ?_, ?_, ?_⟩
    · linarith only [hk6, hεav, hεa0]
    · linarith only [hk6, hεac, hεa0, hc₀f]
    · linarith only [hk6, hεav, hεa0, h7, hv₀0]
    · linarith only [a5', hk5, hεa96]
  have hm₀ : v₀ ≤ (scStieltjes ⟨E, J ^ (-10 : ℝ)⟩).im := by
    have h1 := (QD.Lib.RealFactors.msc_im_lower hEA hA2).2.1
    have h2 := norm_scStieltjes_sub_msc_le hEA hA2 hη0 hη1
    have h3 := Complex.abs_im_le_norm (scStieltjes ⟨E, J ^ (-10 : ℝ)⟩ - mscBoundary E)
    rw [Complex.sub_im] at h3
    rw [← hkap] at h2
    have := (abs_le.1 (h3.trans h2)).1
    linarith only [this, h1, nKap.2.1, hv₀A]
  have hεa0 : 0 ≤ εa := hεa0.le
  obtain ⟨-, hT⟩ := rms_E 𝒢 hs1 hEA hA2 hη0 hη1 (Real.rpow_nonneg hJ0.le _) hεa0 h6
    (fun x => le_of_add_matOpNorm (st1 x x x)) (by
      rw [← hkap, ← hv₀A]
      have := nKap.1.trans (min_le_left _ _)
      linarith only [this, hεav, hεa0, hv₀0])
  have hℓm : (ellOf Jm : ℝ) ≤ ellOf J := by
    have h := Real.rpow_le_rpow hJm0.le (lengthJ_le_succ M hB1 hj) (show (0 : ℝ) ≤ Numbers.cellExp by
      unfold Numbers.cellExp; norm_num)
    exact_mod_cast Nat.ceil_mono h
  have nOrd := ord_rpow hJm1 (lengthJ_pred M p.B hj) hB1 hγ3.1 hγ3.2.1 hγ3.2.2.1 hγ3.2.2.2
  have nM : errorBoundE M p.B Ce p.γ₃ (j - 1) + |Ccor| * (Jm ^ (-0.1 : ℝ) + J ^ (-0.4 : ℝ)) ≤ 1 ∧
      errorBoundA M p.B Ca (j - 1) + Ccor * Jm ^ (-0.1 : ℝ) ≤ v₀ ∧ 0 ≤ errorBoundE M p.B Ce p.γ₃ (j - 1) :=
    ⟨(evM j hj).2.1, (evM j hj).2.2, errorBoundE_nonneg M hB1 hCe _⟩
  obtain ⟨hB₁, hB₂⟩ := band_pair hM1 hc' hdeg hJ2 hEA hA2 hEsq a4 hn1' (by rw [hNb]; linarith only [])
    hεc40 hmd1 hBand nTiny.1 H g₁ (fun x => subInput p c j a₀ n x.1 W ω) g' (hagree (Classical.arbitrary _)).1.1
    (fun x => (hagree x).1.2.1) h8 (fun x => (hg' x).2.2.2.1) h4 (fun x => (hg' x).2.2.2.2.2.2.2.2.2.1) a5 hεa96
  have hAgrF := agr_full hM1 hk hc' hdeg (Ls := ⌈J ^ 6⌉₊) (Lu := ⌈J ^ 4⌉₊) (Rb := J ^ 6) hJ2 hv₀0 hm₀ hεav hεc40 hεc.le
    hmd1 hCb hc₁' hCN.le hn1' nTiny.2.1 𝒢 h𝒢 𝒢s h𝒢s hpart hAgU H g₁ (fun x => subInput p c j a₀ n x.1 W ω) g' hB₁ hB₂
    (fun x => (hagree x).2 _ p6) h6 (fun x => (hg' x).2.2.2.2.2.2.2.2.2.2.2) (p9 md hmdK).2.1
    (p9 md hmdK).2.2 p7 p8 nδ.1 nδ.2 nTiny.2.2.1 nTiny.2.2.2.1
  have hord := ord_full hM1 hk hc' hdeg hJ2 hEA hA2 hEsq a4 p4 (p9 md hmdK).1
    p5 p6 hn1' (by rw [hNb]; linarith only []) hεa96 hεc40 hmd1 hCb hBand nTiny.1 𝒢 H g g₁
    (fun x => subInput p c j a₀ n x.1 W ω) V gE g' gt (hagree (Classical.arbitrary _)).1.1
    (fun x => ⟨(hagree x).1.2.1, (hagree x).2 _ p6⟩) h8 (fun x => (hg' x).2.2.2.1) h4 st3 hconj
    (fun x => (hg' x).2.2.2.2.2.2.2.2.2.1) (fun x => (hgE x).2.2.2.2.2.2.1) (fun x => (hg' x).2.2.2.2.2.2.2.1)
    (fun x => third_of (hgE x).2.2.2.2.2.1) (fun x => (hCor x).2.2.2.2.1) hT a5 nTiny.2.2.2.2.1 hCN.le nOrd.1
    nOrd.2.1 nOrd.2.2.1 nOrd.2.2.2 hJm0.le hCf2
  have hsupp := supp_full hVar hc0 hc1 hKf hFC hFloor hk hn1N (Nat.one_le_iff_ne_zero.2 (by positivity)) hc hdeg
    (le_of_max_le_right (le_of_max_le_right a2)) hJ2 hJm0.le hEA hA2 hv₀A hm₀ hεa96 hεaA hεav hεac hεc40 hεc.le
    (by rw [← hkap]; exact nKap.1) nM.2.1 nM.2.2 nM.1 nKap.2.2 (p3.trans hn1) hℓ hℓm hCf3
    𝒢 𝒢s h𝒢s H (hHerm _ c).1 g g₁ (fun x => subInput p c j a₀ n x.1 W ω) V (fun x => (hHerm _ c).1) gE g' gt hg hup
    (fun x => by rw [norm_sub_rev]; exact le_of_add_matOpNorm (st1 x x x)) h6 st3 hconj hppμ (fun x => (hgE x).1)
    (fun x => (hg' x).1) (fun x y => le_of_add_matOpNorm ((hg' x).2.2.2.2.2.1 y y y))
    (fun x => (hg' x).2.2.2.2.2.2.2.2.2.2.2) (fun x => (hg' x).2.2.2.2.2.2.2.1) (fun x => (hgE x).2.2.2.2.2.2.1)
    (fun x => (hgE x).2.2.2.2.2.2.2.1) (fun x => first_two (hgE x).2.2.2.2.2.1) (fun x => (hCor x).2.2.2.1)
    (fun x Q hQ hb => ((hCor x).2.2.2.2.2.2.2.2.2 Q hQ hb).1) hAgrF
  exact ⟨g, hg, ⟨hG1, hG2, hunit, hord, hgt, fun i => (hdispE i).trans hε'ε⟩, hsupp⟩

end QD.M9Full
