module

public import QD.Lib.M9CellsShared
public import QD.Lib.LengthLarge
public import QD.Lib.ErrorBoundSmall

/-!
# Lemma 14.18: the parameters and the bulk (§14.2, §3.1)

The consequences of (14.3) used in the proof: `B ≥ 2`, `B³ ≥ 81`, `B_s ≥ 0`, `(3B_s + 100)/B ≤ 10⁻³`,
`0 < γ₁ ≤ 10⁻⁴`, `0 < γ₄ ≤ 10⁻³`, `q_mid ≥ 40`. The energies of `I_j` lie in a fixed `[-β, β] ⊂ (-2, 2)` for large `M`.
-/

@[expose] public section

open Filter Topology

namespace QD.M9Tails

/-- The parameter facts. -/
lemma params_facts {p : M9.Params} (hp : p.Admissible) (hq : ∃ k : ℕ, p.qStar = k) :
    2 ≤ p.B ∧ 81 ≤ p.B ^ 3 ∧ 0 ≤ p.Bs ∧ (3 * p.Bs + 100) / p.B ≤ 1 / 1000 ∧ 0 < p.γ₁ ∧ p.γ₁ ≤ 1 / 10000 ∧
      0 < p.γ₄ ∧ p.γ₄ ≤ 1 / 1000 ∧ 40 ≤ p.qMid := by
  obtain ⟨hb1, -, hb3, hB2, hB⟩ := QD.Lib.M9CellsShared.parameter_bounds hp hq
  obtain ⟨hν0, hν16, -, -, hq13, -, -, -, hqm, hγ1, hγ1', -, hBmax, hγ4, hγ4'⟩ := hp
  have hq0 : 0 ≤ p.q₀ := by
    obtain ⟨k, hk⟩ := hq
    have : 0 ≤ max p.qStar p.m := le_trans (hk ▸ Nat.cast_nonneg k) (le_max_left _ _)
    have h1 : (0 : ℝ) ≤ 10 ^ 13 * (1 + max p.qStar p.m) := by positivity
    linarith only [h1, hq13]
  have hBs : 0 ≤ p.Bs := by
    unfold M9.Params.Bs M9.Params.B₀
    linarith only [hq0]
  have hqm40 : 40 ≤ p.qMid := by linarith only [hqm, hq0]
  have hγ1s : p.γ₁ ≤ 1 / 10000 := by
    have h1 : (10 : ℝ) ^ (-6 : ℤ) * p.ν₀ ≤ 10 ^ (-6 : ℤ) * 10 ^ (-16 : ℤ) :=
      mul_le_mul_of_nonneg_left hν16 (by positivity)
    have h2 : (10 : ℝ) ^ (-6 : ℤ) * 10 ^ (-16 : ℤ) ≤ 1 / 10000 := by norm_num
    exact (hγ1'.le.trans h1).trans h2
  have hγ4s : p.γ₄ ≤ 1 / 1000 := by
    have h1 := hγ4'.trans_le (min_le_right _ _)
    have h2 : (10 : ℝ) ^ (-6 : ℤ) / 201 ≤ 1 / 1000 := by norm_num
    linarith only [h1, h2]
  have hB81 : 81 ≤ p.B ^ 3 := by
    have h1 : (5 : ℝ) ≤ p.B := by
      have h2 : (90 : ℝ) ≤ 300 * 10 ^ 9 * p.b₁ * p.b₃ := by
        have := mul_le_mul hb1 hb3 (by norm_num) (by linarith only [hb1])
        nlinarith only [this]
      linarith only [h2, hB]
    have h2 := pow_le_pow_left₀ (by norm_num) h1 3
    norm_num at h2
    linarith only [h2]
  refine ⟨hB2, hB81, hBs, ?_, hγ1, hγ1s, hγ4, hγ4s, hqm40⟩
  have hγ : 0 < p.γ := by unfold M9.Params.γ; positivity
  have hγle : p.γ ≤ 1 := by unfold M9.Params.γ; linarith only [hγ1s]
  have h1 : 100 * (p.Bs + 100) * (p.qMid + 100) ≤ 100 * (p.Bs + 100) * (p.qMid + 100) / p.γ := by
    rw [le_div_iff₀ hγ]
    have : 0 ≤ 100 * (p.Bs + 100) * (p.qMid + 100) := by
      have := hqm40
      positivity
    nlinarith only [this, hγle]
  have h2 := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)) |>.trans_lt hBmax
  have h3 : 1000 * (3 * p.Bs + 100) ≤ 100 * (p.Bs + 100) * (p.qMid + 100) := by nlinarith only [hBs, hqm40]
  rw [div_le_iff₀ (by linarith only [hB2])]
  linarith only [h1, h2, h3]

/-- The energies of `I_j` lie in a fixed `[-β, β] ⊂ (-2, 2)` once `M` is large, at every level. -/
lemma bulk_abs_le {a b : ℝ} (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) :
    ∃ β : ℝ, 0 ≤ β ∧ β < 2 ∧ ∀ Cbulk : ℝ, 0 ≤ Cbulk → ∀ᶠ M : ℕ in atTop, ∀ B : ℝ, 2 ≤ B → ∀ (j : ℕ) (E : ℝ),
      E ∈ intervalJ (Set.Icc a b) M B Cbulk j → |E| ≤ β := by
  set A : ℝ := max |a| |b| with hA
  have hA2 : A < 2 := max_lt (abs_lt.2 ⟨ha, hab.trans_lt hb⟩) (abs_lt.2 ⟨ha.trans_le hab, hb⟩)
  have hA0 : 0 ≤ A := (abs_nonneg a).trans (le_max_left _ _)
  have hIcc : ∀ x ∈ Set.Icc a b, |x| ≤ A := fun x hx =>
    abs_le.2 ⟨le_trans (neg_le.1 ((neg_le_abs a).trans (le_max_left _ _))) hx.1,
      hx.2.trans ((le_abs_self b).trans (le_max_right _ _))⟩
  refine ⟨1 + A / 2 + (1 - A / 2) / 2, by linarith only [hA0, hA2], by linarith only [hA2], fun Cbulk hC => ?_⟩
  set r : ℕ → ℝ := fun M => Real.exp ((M : ℝ) ^ Numbers.lengthExp) ^ (-2 : ℝ) with hr
  have hlim : Tendsto r atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop two_pos).comp (Real.tendsto_exp_atTop.comp
      ((tendsto_rpow_atTop (by unfold Numbers.lengthExp; norm_num)).comp tendsto_natCast_atTop_atTop))
  have hμ : 0 < (1 - A / 2) / (4 * (Cbulk + 1)) := div_pos (by linarith only [hA2]) (by positivity)
  filter_upwards [hlim.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    hlim.eventually (eventually_le_nhds hμ)] with M h1 h2 B hB j E hE
  have h3 := QD.Lib.BulkInterval.abs_le_of_mem_intervalJ hab hIcc hE
  have h4 := QD.Lib.BulkInterval.bulkEnlargement_le (M := M) hB hC j h1
  have hr0 : 0 ≤ r M := Real.rpow_nonneg (Real.exp_pos _).le _
  have h5 : Cbulk * (2 * r M) ≤ (1 - A / 2) / 2 := by
    have h6 : (Cbulk + 1) * r M ≤ (Cbulk + 1) * ((1 - A / 2) / (4 * (Cbulk + 1))) :=
      mul_le_mul_of_nonneg_left h2 (by linarith only [hC])
    have e : (Cbulk + 1) * ((1 - A / 2) / (4 * (Cbulk + 1))) = (1 - A / 2) / 4 := by
      field_simp
    nlinarith only [h6, e, hr0, hC]
  linarith only [h3, h4, h5]

end QD.M9Tails
