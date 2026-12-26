module

public import QD.Proofs.M9Transport.StepBound
public import QD.Proofs.M9Transport.Levels
public import QD.Proofs.M9Transport.NestedCubes
public import QD.Lib.BulkInterval

/-!
# Lemma 14.8, Step 1: every step of the chain

The chain of `Levels.lean` (`IsChain`, levels `λ_k`) gives the cubes `Λ'_k = nestCube a u n n_obs (side k)` with
`side k = ⌈e^{100 b₅ λ_k}⌉` (`k < K`), `side K = n`, and the imaginary parts `η_k = e^{-2b₅λ_k}` (`k < K`), `η_K = η_*`.
`chain_step`: each step fails with probability at most `e^{-4Θ} + e^{-3Θ}` (`step_bound`), the joint probability `> 1/4` coming
from the induction hypothesis at a level (`hlev`) or from the first step (`hfst`).
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal NNReal

namespace QD.M9Transport

section Chain

variable {m B x : ℝ} {j K : ℕ} {lam : ℕ → ℝ}

lemma IsChain.le_top (h : IsChain m B x j K lam) (hm : 0 ≤ m) (hB : 1 ≤ B) {k : ℕ} (hk : k < K) :
    lam k ≤ m * B ^ (j - 1) := by
  rcases h.2.2.2.2 k hk with ⟨i, hi, hl, -, -⟩ | ⟨rfl, hl, hxm, -, -⟩
  · rw [hl]; exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (by omega)) hm
  · rw [hl]; exact hxm.le.trans (le_mul_of_one_le_right hm (one_le_pow₀ hB))

lemma IsChain.mono_succ (h : IsChain m B x j K lam) (hm : 0 ≤ m) (hB : 1 ≤ B) {k : ℕ} (hk : k + 1 < K) :
    lam k ≤ lam (k + 1) := by
  rcases h.2.2.2.2 k (by omega) with ⟨i, -, hl, hs, -⟩ | ⟨rfl, hl, hxm, -, h1⟩
  · rw [hl, hs hk, pow_succ, ← mul_assoc]
    exact le_mul_of_one_le_right (mul_nonneg hm (pow_nonneg (by linarith) _)) hB
  · rw [hl, h1]; exact hxm.le

end Chain

/-- The side of the `k`-th cube of the chain. -/
noncomputable def chainSide (b₅ : ℝ) (K : ℕ) (lam : ℕ → ℝ) (n k : ℕ) : ℕ :=
  if k < K then ⌈Real.exp (100 * b₅ * lam k)⌉₊ else n

/-- The `k`-th imaginary part of the chain. -/
noncomputable def chainEta (b₅ : ℝ) (K : ℕ) (lam : ℕ → ℝ) (ηs : ℝ) (k : ℕ) : ℝ :=
  if k < K then Real.exp (-2 * b₅ * lam k) else ηs

/-- The joint probability hypothesis of Lemma 14.7 at `(J_-, Λ_b, 𝒢, η₁, η₂)`. -/
def JointQuarter (p : M9.Params) (Cpr Cemp Es : ℝ) (M : ℕ) (c : Cond) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ) (Jm : ℝ) (Λb : Finset (Fin 3 → ℤ)) (𝒢 : Finpartition Λb) (η₁ η₂ : ℝ) : Prop :=
  1 / 4 < P {ω | StrictAt (walkMatrix c Λb) Cpr p.q₀ Cemp p.ν₀ Jm ((M : ℝ) ^ (-0.40 : ℝ)) 𝒢 ⟨Es, η₁⟩
      (hermitianBM (walkMatrix c Λb) W (timeOf Jm).toNNReal ω) ∧
    StrictAt (walkMatrix c Λb) Cpr p.q₀ Cemp p.ν₀ Jm ((M : ℝ) ^ (-0.40 : ℝ)) 𝒢 ⟨Es, η₂⟩
      (hermitianBM (walkMatrix c Λb) W (timeOf Jm).toNNReal ω)}

lemma inv_exp_pow (b t : ℝ) : (Real.exp (-2 * b * t))⁻¹ ^ 50 = Real.exp (100 * b * t) := by
  rw [← Real.exp_neg, ← Real.exp_nat_mul]; congr 1; push_cast; ring

lemma inv_exp (b t : ℝ) : (Real.exp (-2 * b * t))⁻¹ = Real.exp (2 * b * t) := by
  rw [← Real.exp_neg]; congr 1; ring

/-- **Each step of the chain** fails with probability at most `e^{-4Θ} + e^{-3Θ}`. -/
theorem chain_step {p : M9.Params} (hsf : SizeFacts p) {t₀ m₀ : ℝ}
    (hlv : ∀ t : ℝ, t₀ ≤ t → ∀ (M : ℕ) (Θ : ℝ) (n' : ℕ), 1 ≤ Θ → Θ ^ p.b₀ ≤ Real.exp t →
      (M : ℝ) ≤ Real.exp (p.ν₀ * t) → Real.exp (80 * p.B * t) ≤ n' → (n' : ℝ) ≤ 3 * Real.exp (100 * p.b₅ * p.B * t) →
      ImagSizes p M Θ (Real.exp t) n' (Real.exp (-2 * p.b₅ * t)) ∧ (n' : ℝ) ≤ Real.exp t ^ (p.B ^ 3))
    (hfs : ∀ m : ℝ, m₀ ≤ m → ∀ x : ℝ, p.b₀ * Real.log m ≤ x → x < m → ∀ (M : ℕ) (Θ : ℝ), 1 ≤ Θ →
      Θ ^ p.b₀ ≤ Real.exp x → (M : ℝ) ≤ Real.exp (p.ν₀ * x) → (M : ℝ) ≤ Real.exp m →
      ImagSizes p M Θ (Real.exp x) ⌈Real.exp (100 * p.b₅ * m)⌉₊ (Real.exp (-2 * p.b₅ * x)))
    {Cpr Cemp Crk Θ Es Ccnt : ℝ} {M : ℕ} {c : Cond} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {W : LatticeDirection M → ℝ≥0 → Ω → ℝ}
    (himag : ImagProp p Cpr Cemp Crk Θ Es M c P W) (hcmp : CmpProp Ccnt Θ M c P W)
    {j : ℕ} (hj : 1 ≤ j) (hCcnt : 0 < Ccnt) (hΘ : Θ = Ccnt * ((M : ℝ) ^ (0.9 : ℝ) * p.B ^ j)) (hΘ1 : 1 ≤ Θ)
    {x : ℝ} {K : ℕ} {lam : ℕ → ℝ} (hch : IsChain ((M : ℝ) ^ (0.9 : ℝ)) p.B x j K lam)
    (hx₀ : t₀ ≤ x) (hxΘ : Θ ^ p.b₀ ≤ Real.exp x) (hx4 : Θ ^ 4 ≤ Real.exp (2 * p.b₅ * x))
    (hxM : (M : ℝ) ≤ Real.exp (p.ν₀ * x)) (hm₀ : m₀ ≤ (M : ℝ) ^ (0.9 : ℝ))
    (hxm : p.b₀ * Real.log ((M : ℝ) ^ (0.9 : ℝ)) ≤ x) (hMm : (M : ℝ) ≤ Real.exp ((M : ℝ) ^ (0.9 : ℝ)))
    (hMb : (M : ℝ) ^ p.b ≤ Real.exp x)
    (hlog95 : Real.log ((⌈Real.exp (100 * p.b₅ * (M : ℝ) ^ (0.9 : ℝ))⌉₊ : ℝ) + 1) ≤ (M : ℝ) ^ (0.95 : ℝ))
    {a u : Fin 3 → ℤ} {n nobs : ℕ} (hn80 : Real.exp (80 * ((M : ℝ) ^ (0.9 : ℝ) * p.B ^ j)) ≤ n)
    (hn100 : (n : ℝ) ≤ 3 * Real.exp (100 * ((M : ℝ) ^ (0.9 : ℝ) * p.B ^ j)))
    (hside : Real.exp (100 * p.b₅ * ((M : ℝ) ^ (0.9 : ℝ) * p.B ^ (j - 1))) + 1 ≤
      Real.exp (80 * ((M : ℝ) ^ (0.9 : ℝ) * p.B ^ j)))
    (hnobs : (nobs : ℝ) + 2 ≤ Real.exp (100 * p.b₅ * x) / 4)
    (hu : ∀ i, a i + 1 ≤ u i ∧ u i + nobs ≤ a i + n + 1) {Q : Finset (Fin 3 → ℤ)} (hQ : IsBox Q)
    (hQu : ∀ y ∈ Q, ∀ i, u i ≤ y i ∧ y i < u i + nobs)
    (hQd : ∀ x ∈ Q, ∀ y ∈ Q, (supDist x y : ℝ) ≤ 2 * Θ ^ (1.05 : ℝ))
    {ηs : ℝ} (hηs : (n : ℝ) ^ (-2 : ℝ) ≤ ηs)
    (hηs' : ηs ≤ Real.exp (-2 * p.b₅ * ((M : ℝ) ^ (0.9 : ℝ) * p.B ^ (j - 1))))
    (hlev : ∀ i < j, ∀ (Λb : Finset (Fin 3 → ℤ)) (nb : ℕ), IsCubeOfSide Λb nb → lengthJ M p.B i ^ (90 : ℝ) ≤ nb →
      (nb : ℝ) ≤ lengthJ M p.B i ^ (p.B ^ 3) → ∀ η₁ η₂ : ℝ, (nb : ℝ) ^ (-2 : ℝ) ≤ η₁ →
      η₁ ≤ lengthJ M p.B i ^ (-10 : ℝ) → (nb : ℝ) ^ (-2 : ℝ) ≤ η₂ → η₂ ≤ lengthJ M p.B i ^ (-10 : ℝ) →
      ∀ 𝒢 : Finpartition Λb, IsGridOfLevel (ellOf (lengthJ M p.B i)) Λb 𝒢 →
        JointQuarter p Cpr Cemp Es M c P W (lengthJ M p.B i) Λb 𝒢 η₁ η₂)
    (hfst : ∀ Jm : ℝ, (M : ℝ) ^ p.b ≤ Jm → ∀ (Λb : Finset (Fin 3 → ℤ)) (nb : ℕ), IsCubeOfSide Λb nb →
      Jm ^ (90 : ℝ) ≤ nb → Real.log ((nb : ℝ) + 1) ≤ (M : ℝ) ^ (0.95 : ℝ) → ∀ η₁ η₂ : ℝ, (nb : ℝ) ^ (-2 : ℝ) ≤ η₁ →
      η₁ ≤ Jm ^ (-10 : ℝ) → (nb : ℝ) ^ (-2 : ℝ) ≤ η₂ → η₂ ≤ Jm ^ (-10 : ℝ) →
      ∀ 𝒢 : Finpartition Λb, IsGridOfLevel (ellOf Jm) Λb 𝒢 → JointQuarter p Cpr Cemp Es M c P W Jm Λb 𝒢 η₁ η₂)
    {k : ℕ} (hk : k < K)
    (h : nestCube a u n nobs (chainSide p.b₅ K lam n k) ⊆ nestCube a u n nobs (chainSide p.b₅ K lam n (k + 1))) :
    P {ω | ¬ StepGood (fun Λ'' => hermitianBM (walkMatrix c Λ'') W 1 ω) Q (nestCube a u n nobs (chainSide p.b₅ K lam n k))
        (nestCube a u n nobs (chainSide p.b₅ K lam n (k + 1))) h ⟨Es, chainEta p.b₅ K lam ηs k⟩
        ⟨Es, chainEta p.b₅ K lam ηs (k + 1)⟩ Θ⁻¹ Θ⁻¹ ⌊max Crk 0 * (Θ + 1)⌋₊} ≤
      ENNReal.ofReal (Real.exp (-4 * Θ) + Real.exp (-3 * Θ)) := by
  set m := (M : ℝ) ^ (0.9 : ℝ) with hm
  have hm0 : 0 ≤ m := by positivity
  have hB1 : 1 ≤ p.B := by linarith [hsf.B_ge]
  have hb5 : 1 ≤ p.b₅ := by linarith [hsf.b₅_ge]
  set top := m * p.B ^ (j - 1) with htop
  have hBtop : p.B * top = m * p.B ^ j := by
    rw [htop, mul_left_comm, ← pow_succ']; congr 2; omega
  have hx0 : 0 ≤ x := by
    by_contra hneg
    have : Real.exp (100 * p.b₅ * x) < 1 := by
      rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by have := mul_pos (by norm_num : (0:ℝ) < 100) (by linarith : (0:ℝ) < p.b₅); nlinarith)
    have : (0 : ℝ) ≤ nobs := Nat.cast_nonneg _
    linarith
  -- sides
  have hX : ∀ t, x ≤ t → (nobs : ℝ) + 2 ≤ Real.exp (100 * p.b₅ * t) / 4 := fun t ht =>
    hnobs.trans (by gcongr)
  have hceil_le : ∀ t, t ≤ top → (⌈Real.exp (100 * p.b₅ * t)⌉₊ : ℝ) ≤ n := fun t ht =>
    ((Nat.ceil_lt_add_one (Real.exp_pos _).le).le.trans (by gcongr)).trans (hside.trans hn80)
  have hsk : ∀ k' < K, chainSide p.b₅ K lam n k' = ⌈Real.exp (100 * p.b₅ * lam k')⌉₊ := fun k' hk' => by
    simp [chainSide, hk']
  have hside_n : ∀ k', (chainSide p.b₅ K lam n k' : ℝ) ≤ n := by
    intro k'
    by_cases hk' : k' < K
    · rw [hsk k' hk']; exact hceil_le _ (hch.le_top hm0 hB1 hk')
    · simp [chainSide, hk']
  have hn3 : (n : ℝ) ≤ 3 * Real.exp (100 * Θ / Ccnt) := by
    rw [hΘ, mul_div_assoc, mul_div_cancel_left₀ _ hCcnt.ne']; exact hn100
  have hside_ge : (chainSide p.b₅ K lam n k : ℝ) ≥ Real.exp (100 * p.b₅ * lam k) := by
    rw [hsk k hk]; exact Nat.le_ceil _
  have hmono : chainSide p.b₅ K lam n k ≤ chainSide p.b₅ K lam n (k + 1) := by
    by_cases hk1 : k + 1 < K
    · rw [hsk k hk, hsk (k + 1) hk1]
      exact Nat.ceil_mono (by gcongr; exact hch.mono_succ hm0 hB1 hk1)
    · have e : chainSide p.b₅ K lam n (k + 1) = n := by simp [chainSide, hk1]
      rw [e]; exact_mod_cast hside_n k
  have hxk : x ≤ lam k := hch.2.2.1 k hk
  have hnobs_le : nobs ≤ chainSide p.b₅ K lam n k := by
    have h1 := hX _ hxk
    have : (nobs : ℝ) ≤ chainSide p.b₅ K lam n k := by
      have : 0 ≤ Real.exp (100 * p.b₅ * lam k) := (Real.exp_pos _).le
      linarith
    exact_mod_cast this
  have hQs : Q ⊆ nestCube a u n nobs (chainSide p.b₅ K lam n k) := fun y hy =>
    mem_nestCube hnobs_le hu (hQu y hy)
  have hface : ∀ v ∈ faceSites (nestCube a u n nobs (chainSide p.b₅ K lam n k))
      (nestCube a u n nobs (chainSide p.b₅ K lam n (k + 1))), ∀ y ∈ Q,
      (chainSide p.b₅ K lam n k : ℝ) / 2 - nobs - 2 ≤ supDist v y := fun v hv y hy =>
    le_supDist_of_mem_faceSites' hmono (by exact_mod_cast hside_n (k + 1)) hu hv (hQu y hy)
  have hηk : chainEta p.b₅ K lam ηs k = Real.exp (-2 * p.b₅ * lam k) := by simp [chainEta, hk]
  have hη₁ : 0 < chainEta p.b₅ K lam ηs k := by rw [hηk]; exact Real.exp_pos _
  have ht : Θ ^ 4 ≤ (chainEta p.b₅ K lam ηs k)⁻¹ := by
    rw [hηk, inv_exp]; exact hx4.trans (by gcongr)
  have hd : (chainEta p.b₅ K lam ηs k)⁻¹ ^ 50 / 4 ≤ (chainSide p.b₅ K lam n k : ℝ) / 2 - nobs - 2 := by
    rw [hηk, inv_exp_pow]; have := hX _ hxk; linarith
  have hcube_s := isCubeOfSide_nestCube a u n nobs (chainSide p.b₅ K lam n k)
  have hcube_b := isCubeOfSide_nestCube a u n nobs (chainSide p.b₅ K lam n (k + 1))
  have hns := (hside_n k).trans hn3
  have hnb := (hside_n (k + 1)).trans hn3
  have hΘb : ∀ t, x ≤ t → Θ ^ p.b₀ ≤ Real.exp t := fun t ht => hxΘ.trans (by gcongr)
  have hMt : ∀ t, x ≤ t → (M : ℝ) ≤ Real.exp (p.ν₀ * t) := fun t ht =>
    hxM.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht hsf.ν₀_pos.le))
  rcases hch.2.2.2.2 k hk with ⟨i, hi, hl, hsucc, hlast⟩ | ⟨rfl, hl, hxm', hK1, h1⟩
  · -- a level step `J_- = J_i`
    have hJi : lengthJ M p.B i = Real.exp (lam k) := by
      have e : Numbers.lengthExp = (0.9 : ℝ) := rfl
      rw [QD.Lib.BulkInterval.lengthJ_eq_exp, hl, e]
    have hlt : lam k ≤ top := hch.le_top hm0 hB1 hk
    have hl0 : 0 ≤ lam k := hx0.trans hxk
    by_cases hk1 : k + 1 < K
    · -- the next cube is a level cube
      have hl1 : lam (k + 1) = p.B * lam k := by rw [hsucc hk1, hl, pow_succ]; ring
      have hPk : 0 ≤ p.b₅ * lam k := mul_nonneg (by linarith) hl0
      have hPB' : 0 ≤ p.b₅ * (p.B * lam k) := mul_nonneg (by linarith) (mul_nonneg (by linarith) hl0)
      have hPB : 0 ≤ (p.b₅ - 1) * (p.B * lam k) := mul_nonneg (by linarith) (mul_nonneg (by linarith) hl0)
      have hPB2 : p.b₅ * lam k ≤ p.b₅ * (p.B * lam k) := mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left hl0 hB1) (by linarith)
      have hηk1 : chainEta p.b₅ K lam ηs (k + 1) = Real.exp (-2 * p.b₅ * (p.B * lam k)) := by
        rw [← hl1]; simp [chainEta, hk1]
      have hsk1 := hsk (k + 1) hk1
      rw [hl1] at hsk1
      have hge : Real.exp (100 * p.b₅ * (p.B * lam k)) ≤ (chainSide p.b₅ K lam n (k + 1) : ℝ) := by
        rw [hsk1]; exact Nat.le_ceil _
      have hle : (chainSide p.b₅ K lam n (k + 1) : ℝ) ≤ 3 * Real.exp (100 * p.b₅ * p.B * lam k) := by
        rw [hsk1]
        refine (Nat.ceil_lt_add_one (Real.exp_pos _).le).le.trans ?_
        have := Real.one_le_exp (show 0 ≤ 100 * p.b₅ * p.B * lam k by positivity)
        rw [show 100 * p.b₅ * (p.B * lam k) = 100 * p.b₅ * p.B * lam k by ring]; linarith
      obtain ⟨hsz, hB3⟩ := hlv (lam k) (hx₀.trans hxk) M Θ _ hΘ1 (hΘb _ hxk) (hMt _ hxk)
        ((Real.exp_le_exp.2 (by linarith [hPB])).trans hge) hle
      have hη₂ : ((chainSide p.b₅ K lam n (k + 1) : ℕ) : ℝ) ^ (-2 : ℝ) ≤ chainEta p.b₅ K lam ηs (k + 1) := by
        rw [hηk1]
        calc ((chainSide p.b₅ K lam n (k + 1) : ℕ) : ℝ) ^ (-2 : ℝ)
            ≤ Real.exp (100 * p.b₅ * (p.B * lam k)) ^ (-2 : ℝ) :=
              Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hge (by norm_num)
          _ ≤ Real.exp (-2 * p.b₅ * (p.B * lam k)) := by
              rw [exp_rpow]; exact Real.exp_le_exp.2 (by linarith [hPB'])
      have hη₂₁ : chainEta p.b₅ K lam ηs (k + 1) ≤ chainEta p.b₅ K lam ηs k := by
        rw [hηk1, hηk]; exact Real.exp_le_exp.2 (by linarith [hPB2])
      rw [← hJi, ← hηk] at hsz
      rw [← hJi] at hB3
      exact step_bound hsf himag hcmp hΘ1 h hcube_s hcube_b hns hnb hQ hQs hQd hface hη₁ ht hd
        hsz hη₂ hη₂₁ (fun 𝒢 h𝒢 => hlev i hi _ _ hcube_b hsz.h90 hB3 _ _ (hη₂.trans hη₂₁) hsz.hη' hη₂
          (hη₂₁.trans hsz.hη') 𝒢 h𝒢)
    · -- the last step, onto `Λ` at `η_*`
      have hkK : k + 1 = K := by omega
      have hij : i + 1 = j := hlast hkK
      have hlt' : lam k = top := by rw [hl, htop]; congr 2; omega
      have hBl : p.B * lam k = m * p.B ^ j := by rw [hlt', hBtop]
      have hK' : ¬ k + 1 < K := by omega
      have hηk1 : chainEta p.b₅ K lam ηs (k + 1) = ηs := by simp [chainEta, hK']
      have hsk1 : chainSide p.b₅ K lam n (k + 1) = n := by simp [chainSide, hK']
      have hge : Real.exp (80 * p.B * lam k) ≤ ((chainSide p.b₅ K lam n (k + 1) : ℕ) : ℝ) := by
        rw [hsk1, mul_assoc, hBl]; exact hn80
      have hle : ((chainSide p.b₅ K lam n (k + 1) : ℕ) : ℝ) ≤ 3 * Real.exp (100 * p.b₅ * p.B * lam k) := by
        rw [hsk1]; refine hn100.trans ?_
        rw [mul_assoc (100 * p.b₅), hBl]
        have : 0 ≤ m * p.B ^ j := by positivity
        gcongr; nlinarith [this]
      obtain ⟨hsz, hB3⟩ := hlv (lam k) (hx₀.trans hxk) M Θ _ hΘ1 (hΘb _ hxk) (hMt _ hxk) hge hle
      have hη₂ : ((chainSide p.b₅ K lam n (k + 1) : ℕ) : ℝ) ^ (-2 : ℝ) ≤ chainEta p.b₅ K lam ηs (k + 1) := by
        rw [hηk1, hsk1]; exact hηs
      have hη₂₁ : chainEta p.b₅ K lam ηs (k + 1) ≤ chainEta p.b₅ K lam ηs k := by
        rw [hηk1, hηk, hlt']; exact hηs'
      rw [← hJi, ← hηk] at hsz
      rw [← hJi] at hB3
      exact step_bound hsf himag hcmp hΘ1 h hcube_s hcube_b hns hnb hQ hQs hQd hface hη₁ ht hd
        hsz hη₂ hη₂₁ (fun 𝒢 h𝒢 => hlev i (by omega) _ _ hcube_b hsz.h90 hB3 _ _ (hη₂.trans hη₂₁) hsz.hη' hη₂
          (hη₂₁.trans hsz.hη') 𝒢 h𝒢)
  · -- the first step `J_- = Θ'^{b₀} < J₀`
    have hηk1 : chainEta p.b₅ K lam ηs 1 = Real.exp (-2 * p.b₅ * m) := by rw [← h1]; simp [chainEta, hK1]
    have hsk1 : chainSide p.b₅ K lam n 1 = ⌈Real.exp (100 * p.b₅ * m)⌉₊ := by rw [← h1]; simp [chainSide, hK1]
    have hsz := hfs m hm₀ x hxm hxm' M Θ hΘ1 hxΘ hxM hMm
    have hPm : 0 ≤ p.b₅ * m := mul_nonneg (by linarith) hm0
    have hPx : p.b₅ * x ≤ p.b₅ * m := mul_le_mul_of_nonneg_left hxm'.le (by linarith)
    rw [← hsk1] at hsz
    have hge : Real.exp (100 * p.b₅ * m) ≤ ((chainSide p.b₅ K lam n 1 : ℕ) : ℝ) := by rw [hsk1]; exact Nat.le_ceil _
    have hη₂ : ((chainSide p.b₅ K lam n 1 : ℕ) : ℝ) ^ (-2 : ℝ) ≤ chainEta p.b₅ K lam ηs 1 := by
      rw [hηk1]
      calc ((chainSide p.b₅ K lam n 1 : ℕ) : ℝ) ^ (-2 : ℝ) ≤ Real.exp (100 * p.b₅ * m) ^ (-2 : ℝ) :=
            Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hge (by norm_num)
        _ ≤ Real.exp (-2 * p.b₅ * m) := by rw [exp_rpow]; exact Real.exp_le_exp.2 (by linarith [hPm])
    have hη₂₁ : chainEta p.b₅ K lam ηs 1 ≤ chainEta p.b₅ K lam ηs 0 := by
      rw [hηk1, hηk, hl]; exact Real.exp_le_exp.2 (by linarith [hPm, hPx])
    rw [hl] at hηk
    rw [← hηk] at hsz
    have hlog' : Real.log (((chainSide p.b₅ K lam n 1 : ℕ) : ℝ) + 1) ≤ (M : ℝ) ^ (0.95 : ℝ) := by
      rw [hsk1]; exact hlog95
    exact step_bound hsf himag hcmp hΘ1 h hcube_s hcube_b hns hnb hQ hQs hQd hface hη₁ ht hd
      hsz hη₂ hη₂₁ (fun 𝒢 h𝒢 => hfst _ hMb _ _ hcube_b hsz.h90 hlog' _ _ (hη₂.trans hη₂₁) hsz.hη' hη₂
        (hη₂₁.trans hsz.hη') 𝒢 h𝒢)

section Sides

variable {m B x b₅ : ℝ} {j K n nobs : ℕ} {lam : ℕ → ℝ}

/-- Every cube of the chain lies in `Λ`. -/
lemma chainSide_le (hch : IsChain m B x j K lam) (hm : 0 ≤ m) (hB : 1 ≤ B) {Y : ℝ}
    (hside : Real.exp (100 * b₅ * (m * B ^ (j - 1))) + 1 ≤ Real.exp (80 * Y)) (hn : Real.exp (80 * Y) ≤ n)
    (hb5 : 0 ≤ b₅) (k : ℕ) : chainSide b₅ K lam n k ≤ n := by
  by_cases hk : k < K
  · have e : chainSide b₅ K lam n k = ⌈Real.exp (100 * b₅ * lam k)⌉₊ := by simp [chainSide, hk]
    rw [e]
    have : (⌈Real.exp (100 * b₅ * lam k)⌉₊ : ℝ) ≤ n :=
      ((Nat.ceil_lt_add_one (Real.exp_pos _).le).le.trans
        (by gcongr; exact hch.le_top hm hB hk)).trans (hside.trans hn)
    exact_mod_cast this
  · simp [chainSide, hk]

/-- The cubes of the chain increase. -/
lemma chainSide_mono (hch : IsChain m B x j K lam) (hm : 0 ≤ m) (hB : 1 ≤ B) {Y : ℝ}
    (hside : Real.exp (100 * b₅ * (m * B ^ (j - 1))) + 1 ≤ Real.exp (80 * Y)) (hn : Real.exp (80 * Y) ≤ n)
    (hb5 : 0 ≤ b₅) {k : ℕ} (hk : k < K) : chainSide b₅ K lam n k ≤ chainSide b₅ K lam n (k + 1) := by
  by_cases hk1 : k + 1 < K
  · have e : ∀ k' < K, chainSide b₅ K lam n k' = ⌈Real.exp (100 * b₅ * lam k')⌉₊ := fun k' hk' => by
      simp [chainSide, hk']
    rw [e k hk, e (k + 1) hk1]
    exact Nat.ceil_mono (by gcongr; exact hch.mono_succ hm hB hk1)
  · have e : chainSide b₅ K lam n (k + 1) = n := by simp [chainSide, hk1]
    rw [e]; exact chainSide_le hch hm hB hside hn hb5 k

/-- The observation cube fits in every cube of the chain. -/
lemma nobs_le_chainSide (hch : IsChain m B x j K lam) (hb5 : 0 ≤ b₅)
    (hnobs : (nobs : ℝ) + 2 ≤ Real.exp (100 * b₅ * x) / 4) {k : ℕ} (hk : k < K) :
    nobs ≤ chainSide b₅ K lam n k := by
  have e : chainSide b₅ K lam n k = ⌈Real.exp (100 * b₅ * lam k)⌉₊ := by simp [chainSide, hk]
  rw [e]
  have h1 : Real.exp (100 * b₅ * x) ≤ Real.exp (100 * b₅ * lam k) := by
    gcongr; exact hch.2.2.1 k hk
  have : (nobs : ℝ) ≤ ⌈Real.exp (100 * b₅ * lam k)⌉₊ := by
    have := Nat.le_ceil (Real.exp (100 * b₅ * lam k))
    have := Real.exp_pos (100 * b₅ * x)
    linarith
  exact_mod_cast this

lemma chainEta_pos {ηs : ℝ} (hηs : 0 < ηs) (k : ℕ) : 0 < chainEta b₅ K lam ηs k := by
  unfold chainEta; split_ifs
  · exact Real.exp_pos _
  · exact hηs

end Sides

end QD.M9Transport
