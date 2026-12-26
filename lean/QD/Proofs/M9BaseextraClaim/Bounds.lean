module

public import QD.Lib.M9BaseCore.Run
public import QD.Lib.ProfileAnti
public import QD.Lib.BranchRegularity.Limit

/-!
# The block bounds and the tails at `J₀` from the events of Lemma 14.21

"The profiles of Proposition 11.6 at the middle and further orders give (14.28)
for the block bounds and the tails at radius `J₀^{1+γ₄/10}`." From `J_- = J₀^{1/B}` to `J₀`, the far blocks of order
`q₁ ≥ q_mid` are at most `J_-^{25} p_{J₀} ≤ J₀^{γ₁} p_{J₀}` (`25 ≤ Bγ₁`, the profile decreases in its order), and the block change
`J_-^{-1/4}` keeps the crude lower bound `Im (G_-)_{xx} ⪰ J_-^{-ν₀}` above `J₀^{-γ₁}/2` (`ν₀ ≤ Bγ₁`). The constant `2` does not
depend on the tail precision `N`.
-/

@[expose] public section

open scoped Matrix ComplexConjugate ENNReal Matrix.Norms.L2Operator ComplexOrder

namespace QD.M9BaseextraClaim

open QD.Lib.M9BaseCore QD.Lib.BranchRegularity

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The parameter facts used here: `25 ≤ Bγ₁`, `ν₀ ≤ Bγ₁`, `8ν₀ ≤ 1`, `1 ≤ B`, `q_mid > 0`, `γ₄ > 0`. -/
lemma params_facts {p : M9.Params} (hp : p.Admissible) (hqS : ∃ k : ℕ, p.qStar = k) :
    25 ≤ p.B * p.γ₁ ∧ p.ν₀ ≤ p.B * p.γ₁ ∧ 8 * p.ν₀ ≤ 1 ∧ 1 ≤ p.B ∧ 0 < p.qMid ∧ 0 < p.γ₄ := by
  obtain ⟨hν0, hν16, -, hb3, hq0, -, -, -, hqMid, hγ1, -, -, hB, hγ4, -⟩ := hp
  obtain ⟨k, hk⟩ := hqS
  have hν : p.ν₀ ≤ 10 ^ (-16 : ℤ) := hν16
  have hνs : p.ν₀ ≤ 1 / 8 := hν.trans (by norm_num)
  have hq00 : 0 < p.q₀ := by
    have h1 : (0 : ℝ) ≤ max p.qStar p.m := (le_max_left _ _).trans' (by rw [hk]; exact Nat.cast_nonneg k)
    have h2 : (0 : ℝ) < 10 ^ 13 * (1 + max p.qStar p.m) := by positivity
    linarith
  have hBs : 1 ≤ p.Bs + 100 := by
    simp only [M9.Params.Bs, M9.Params.B₀]
    nlinarith
  have hqM : 1 ≤ p.qMid + 100 := by linarith
  have hX : 1 ≤ (p.Bs + 100) * (p.qMid + 100) := one_le_mul_of_one_le_of_one_le hBs hqM
  have hγ : 0 < p.γ := div_pos hγ1 (by norm_num)
  have h1 : 100 * (p.Bs + 100) * (p.qMid + 100) / p.γ < p.B :=
    lt_of_le_of_lt ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hB
  rw [div_lt_iff₀ hγ, M9.Params.γ] at h1
  have hb31 : (1 : ℝ) ≤ p.b₃ := le_trans (by norm_num) hb3.le
  have hB1 : 1000 ≤ p.B := by
    have h := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hB
    linarith
  have h25 : 25 ≤ p.B * p.γ₁ := by nlinarith
  exact ⟨h25, by linarith, by linarith, by linarith, by linarith, hγ4⟩

/-- **The block bounds and the tails at `J₀`** from the real events at `J₀` and `J_-` and the event of Proposition 11.6.
-/
lemma bounds_of_events [Nonempty Λ] {S : Matrix Λ Λ ℝ} {Cpr ν₀ Cemp q₀ J Jm μ C E B γ₁ γ₄ qMid B₃ N : ℝ} {n q₁ : ℕ}
    {𝒢 𝒢' : Finpartition Λ} {Disp : ℝ → Prop} {H Hm : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hΛ : Fintype.card Λ = n ^ 3) (hn : 1 ≤ n) (hCpr : 1 ≤ Cpr) (hJ : J = Jm ^ B) (hJm : 1 ≤ Jm) (hB : 1 ≤ B)
    (h2 : 2 ≤ Jm ^ ν₀) (hν8 : 8 * ν₀ ≤ 1) (hB25 : 25 ≤ B * γ₁) (hBν : ν₀ ≤ B * γ₁) (hqMid : 0 < qMid)
    (hq₁ : qMid ≤ q₁) (hq₁1 : 1 ≤ q₁) (hN : 0 ≤ N) (hnJ : (n : ℝ) ≤ J ^ B₃) (hbig : (Cpr * q₁) ^ ((q₁ : ℝ) / 2) ≤ J)
    (hq₁big : 2 * (B₃ * (N + 3) + 26) ≤ γ₄ / 10 * q₁)
    (hG : GoodReal S Cpr ν₀ Cemp q₀ J μ 𝒢 E H) (hGm : GoodReal S Cpr ν₀ (Cemp - 1) q₀ Jm μ 𝒢' E Hm)
    (hMv : Moved S Cpr q₁ ν₀ J Jm C E Disp Hm H) :
    ∃ g : Λ → ℂ, IsPositiveBranch H S (timeOf J) E g ∧
      (∀ x y : Λ, matOpNorm (block (shiftedResolvent H S (timeOf J) (E : ℂ) g) x y) ≤
        2 * J ^ γ₁ * profile Cpr qMid J x.1 y.1) ∧
      (∀ x : Λ, Matrix.PosSemidef (matImPart (block (shiftedResolvent H S (timeOf J) (E : ℂ) g) x x) -
        (((2⁻¹ * J ^ (-γ₁)) : ℝ) : ℂ) • 1)) ∧
      BlockTailsAtMost (J ^ (1 + γ₄ / 10)) ((n : ℝ) ^ (-N)) (shiftedResolvent H S (timeOf J) (E : ℂ) g) := by
  obtain ⟨⟨-, -, g, hbr, -⟩, -⟩ := hG
  obtain ⟨⟨-, -, gm, hbrm, hcrm, -⟩, -⟩ := hGm
  obtain ⟨-, hblk, -, -⟩ := hMv gm g hbrm hbr
  set G := shiftedResolvent H S (timeOf J) (E : ℂ) g with hGdef
  have hJm0 : 0 < Jm := by linarith
  have hJpow : ∀ y : ℝ, J ^ y = Jm ^ (B * y) := fun y => by rw [hJ, ← Real.rpow_mul hJm0.le]
  have hJmJ : Jm ≤ J := by
    rw [hJ]
    have := Real.rpow_le_rpow_of_exponent_le hJm hB
    rwa [Real.rpow_one] at this
  have hJ1 : 1 ≤ J := hJm.trans hJmJ
  have hJ0 : 0 < J := by linarith
  have hJγ : 0 < J ^ γ₁ := Real.rpow_pos_of_pos hJ0 _
  have h25 : Jm ^ (25 : ℝ) ≤ J ^ γ₁ := by
    rw [hJpow]
    exact Real.rpow_le_rpow_of_exponent_le hJm hB25
  have hq0 : (0 : ℝ) < q₁ := by exact_mod_cast hq₁1
  -- the upper bound
  have hup : ∀ x y : Λ, matOpNorm (block G x y) ≤ 2 * J ^ γ₁ * profile Cpr qMid J x.1 y.1 := by
    intro x y
    have hp0 : 0 ≤ profile Cpr q₁ J x.1 y.1 := mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (Real.rpow_nonneg (add_nonneg zero_le_one (div_nonneg (Nat.cast_nonneg _) (by positivity))) _)
    refine (hblk x y).2.trans ((mul_le_mul_of_nonneg_right h25 hp0).trans ?_)
    refine (mul_le_mul_of_nonneg_left (QD.Lib.ProfileAnti.profile_anti (by linarith) hJ0 hqMid hq₁ x.1 y.1)
      hJγ.le).trans ?_
    have hpm : 0 ≤ profile Cpr qMid J x.1 y.1 := mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (Real.rpow_nonneg (add_nonneg zero_le_one (div_nonneg (Nat.cast_nonneg _) (by positivity))) _)
    nlinarith
  -- the lower bound
  set r := Jm ^ ν₀ with hr
  have hr0 : 0 < r := by linarith
  have hrJ : r ≤ J ^ γ₁ := by
    rw [hr, hJpow]
    exact Real.rpow_le_rpow_of_exponent_le hJm hBν
  have hquarter : Jm ^ (-(1 / 4 : ℝ)) ≤ (r ^ 2)⁻¹ := by
    have e : (r ^ 2)⁻¹ = Jm ^ (-(2 * ν₀)) := by
      rw [Real.rpow_neg hJm0.le, hr, ← Real.rpow_natCast, ← Real.rpow_mul hJm0.le, mul_comm]
      norm_num
    rw [e]
    exact Real.rpow_le_rpow_of_exponent_le hJm (by linarith)
  have hgap : (2 * J ^ γ₁)⁻¹ ≤ r⁻¹ - Jm ^ (-(1 / 4 : ℝ)) := by
    have h3 : 2 * (r ^ 2)⁻¹ ≤ r⁻¹ := by
      rw [← div_eq_mul_inv, div_le_iff₀ (pow_pos hr0 2), pow_two, inv_mul_cancel_left₀ hr0.ne']
      exact h2
    have h4 : (2 * J ^ γ₁)⁻¹ ≤ (2 * r)⁻¹ := inv_anti₀ (by positivity) (by linarith)
    have h5 : (2 * r)⁻¹ = r⁻¹ / 2 := by rw [mul_inv, mul_comm, div_eq_mul_inv]
    linarith
  have hlow : ∀ x : Λ, Matrix.PosSemidef (matImPart (block G x x) - (((2⁻¹ * J ^ (-γ₁)) : ℝ) : ℂ) • 1) := by
    intro x
    have hGx : ‖block G x x‖ ≤ 2 * J ^ γ₁ := by
      rw [← matOpNorm_eq_norm]
      exact (hup x x).trans (mul_le_of_le_one_right (by positivity)
        (QD.Lib.ProfileBounds.profile_le_one (by linarith) hqMid.le hJ0.le _ _))
    have h := (imPart_bounds x hGx ((hcrm.2.1 x).1) (by rw [← matOpNorm_eq_norm]; exact (hblk x x).1) hgap).1
    have e : (2 * J ^ γ₁)⁻¹ = 2⁻¹ * J ^ (-γ₁) := by rw [mul_inv, Real.rpow_neg hJ0.le]
    rwa [e] at h
  exact ⟨g, hbr, hup, hlow, tails_of_far hΛ hn hCpr hq₁1 hJ1 hJm0.le hJmJ hN hnJ hbig hq₁big fun y z => (hblk y z).2⟩

end QD.M9BaseextraClaim
