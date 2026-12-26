module

public import QD.Defs.M8.Count
public import QD.Defs.M9.Parameters
public import QD.Lib.BulkInterval
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Library: shared helpers of Lemma 14.4, Lemma 13.13 and Lemma 14.5

Moved unchanged:
* `parameter_bounds` from `QD.Proofs.M9Start` (the bounds on the parameters (14.3));
* `exists_bulk` from `QD.Proofs.M9Start.Level` (a bulk interval containing the enlargements `I_0`);
* `eventually_mul_rpow_le` from `QD.Proofs.M9Start.Scales` (`C M^{-p} ≤ μ` for large `M`);
* `isGoodPair_congr` from `QD.Proofs.M8Transport.Indep` ((13.6) reads only the entries with both ends in `Ω⁺`,
  proof of Lemma 13.13, Lemma 14.5).
-/

@[expose] public section

open Filter
open scoped Matrix Topology

namespace QD.Lib.M9CellsShared

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The bounds on the parameters (14.3) used here. -/
lemma parameter_bounds {p : M9.Params} (hp : p.Admissible) (hq : ∃ k : ℕ, p.qStar = k) :
    1 ≤ p.b₁ ∧ 1 ≤ p.b ∧ 90 ≤ p.b₃ ∧ 2 ≤ p.B ∧ 300 * 10 ^ 9 * p.b₁ * p.b₃ < p.B := by
  obtain ⟨hν0, hν16, hb, hb3, hq13, hb0, hb4, hb5, -, -, -, -, hB, -, -⟩ := hp
  have hν1 : p.ν₀ ≤ 1 := hν16.trans (by norm_num)
  have hb1 : 1 ≤ p.b := by
    refine le_trans ?_ hb.le
    rw [one_le_div hν0]
    exact hν1.trans (by norm_num)
  have hb30 : 90 ≤ p.b₃ := le_trans (by norm_num) hb3.le
  have hq0 : 0 ≤ p.q₀ := by
    obtain ⟨k, hk⟩ := hq
    have : 0 ≤ max p.qStar p.m := le_trans (hk ▸ Nat.cast_nonneg k) (le_max_left _ _)
    have h1 : (0 : ℝ) ≤ 10 ^ 13 * (1 + max p.qStar p.m) := by positivity
    linarith
  have hBs : 1 ≤ p.Bs := by
    unfold M9.Params.Bs M9.Params.B₀
    linarith
  have h4 : 1 ≤ p.b₄ := by linarith
  have h5 : 1 ≤ p.b₅ := by linarith
  have h0 : 1 ≤ p.b₀ := by linarith
  have h1 : 1 ≤ p.b₁ := by
    unfold M9.Params.b₁
    exact one_le_mul_of_one_le_of_one_le h0 h5
  have hB' := (le_max_left _ _).trans_lt hB
  refine ⟨h1, hb1, hb30, ?_, hB'⟩
  have h2 : 90 ≤ p.b₁ * p.b₃ := by
    have := mul_le_mul h1 hb30 (by norm_num) (by linarith)
    linarith
  nlinarith only [h2, hB']

/-- A bulk interval containing the enlargements `I_0` for large `M`. -/
lemma exists_bulk {a b : ℝ} (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) :
    ∃ β : ℝ, -2 < -β ∧ -β ≤ β ∧ β < 2 ∧ ∀ Cbulk : ℝ, 0 ≤ Cbulk → ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ B : ℝ, 2 ≤ B →
      ∀ E : ℝ, E ∈ intervalJ (Set.Icc a b) M B Cbulk 0 → |E| ≤ β := by
  set A : ℝ := max |a| |b| with hA
  have hA2 : A < 2 := max_lt (abs_lt.2 ⟨ha, hab.trans_lt hb⟩) (abs_lt.2 ⟨ha.trans_le hab, hb⟩)
  have hA0 : 0 ≤ A := (abs_nonneg a).trans (le_max_left _ _)
  have hIcc : ∀ x ∈ Set.Icc a b, |x| ≤ A := fun x hx =>
    abs_le.2 ⟨le_trans (neg_le.1 ((neg_le_abs a).trans (le_max_left _ _))) hx.1,
      hx.2.trans ((le_abs_self b).trans (le_max_right _ _))⟩
  refine ⟨(3 + A / 2) / 2, by linarith, by linarith, by linarith, fun Cbulk hC => ?_⟩
  have hr : Tendsto (fun M : ℕ => Real.exp ((M : ℝ) ^ Numbers.lengthExp) ^ (-2 : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop two_pos).comp (Real.tendsto_exp_atTop.comp
      ((tendsto_rpow_atTop (by unfold Numbers.lengthExp; norm_num)).comp tendsto_natCast_atTop_atTop))
  have hε : 0 < min (1 / 2 : ℝ) ((1 - A / 2) / (4 * (Cbulk + 1))) :=
    lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  obtain ⟨M₀, h⟩ := eventually_atTop.1 (hr.eventually (eventually_le_nhds hε))
  refine ⟨M₀, fun M hM B hB E hE => ?_⟩
  have h1 := le_min_iff.1 (h M hM)
  have h2 := QD.Lib.BulkInterval.abs_le_of_mem_intervalJ hab hIcc hE
  have h3 := QD.Lib.BulkInterval.bulkEnlargement_le (M := M) hB hC 0 h1.1
  have h4 : Cbulk * (2 * Real.exp ((M : ℝ) ^ Numbers.lengthExp) ^ (-2 : ℝ)) ≤ (1 - A / 2) / 2 := by
    have h5 := mul_le_mul_of_nonneg_left h1.2 (show 0 ≤ 2 * (Cbulk + 1) by positivity)
    have e : 2 * (Cbulk + 1) * ((1 - A / 2) / (4 * (Cbulk + 1))) = (1 - A / 2) / 2 := by
      field_simp
      ring
    rw [e] at h5
    have h6 : 0 ≤ Real.exp ((M : ℝ) ^ Numbers.lengthExp) ^ (-2 : ℝ) := Real.rpow_nonneg (Real.exp_pos _).le _
    nlinarith only [h5, h6]
  linarith

/-- `C M^{-p} ≤ μ` for large `M`. -/
lemma eventually_mul_rpow_le (C : ℝ) {p μ : ℝ} (hp : 0 < p) (hμ : 0 < μ) :
    ∀ᶠ M : ℕ in atTop, C * (M : ℝ) ^ (-p) ≤ μ := by
  have h : Tendsto (fun M : ℕ => C * (M : ℝ) ^ (-p)) atTop (𝓝 (C * 0)) :=
    ((tendsto_rpow_neg_atTop hp).comp tendsto_natCast_atTop_atTop).const_mul C
  rw [mul_zero] at h
  exact h.eventually (eventually_le_nhds hμ)

/-- Goodness of a pair only reads the entries with both ends in `Ω⁺`. -/
lemma isGoodPair_congr {cdens cloc E : ℝ} {k : ℕ} {Q Q' : Finset (Fin 3 → ℤ)}
    (H H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (h : ∀ p q : Λ × Fin M, p.1 ∈ M8.regionPlus (M8.pairRegion Λ Q Q' k) →
      q.1 ∈ M8.regionPlus (M8.pairRegion Λ Q Q' k) → H p q = H' p q) :
    M8.IsGoodPair cdens cloc E k Λ Q Q' H ↔ M8.IsGoodPair cdens cloc E k Λ Q Q' H' := by
  set Ω := M8.pairRegion Λ Q Q' k with hΩ
  have hsub : Ω ⊆ M8.regionPlus Ω := Finset.subset_union_left
  have h1 : compress H (orbitalsOf M Ω) = compress H' (orbitalsOf M Ω) := by
    ext p q
    exact h p.1 q.1 (hsub (Finset.mem_product.1 p.2).1) (hsub (Finset.mem_product.1 q.2).1)
  have h2 : orbProjSet M (M8.sitesOf Ω) * H * orbProjSet M (M8.sitesOf (M8.regionPlus Ω \ Ω)) =
      orbProjSet M (M8.sitesOf Ω) * H' * orbProjSet M (M8.sitesOf (M8.regionPlus Ω \ Ω)) := by
    ext p q
    simp only [orbProjSet, Matrix.mul_diagonal, Matrix.diagonal_mul]
    split_ifs with hp hq
    · have hp' : p.1 ∈ Ω := (Finset.mem_map' (Function.Embedding.subtype _)).1 hp
      have hq' : q.1 ∈ M8.regionPlus Ω \ Ω := (Finset.mem_map' (Function.Embedding.subtype _)).1 hq
      rw [h p q (hsub hp') (Finset.mem_sdiff.1 hq').1]
    all_goals simp
  have h3 : M8.localResolvent H Ω E k = M8.localResolvent H' Ω E k := by
    unfold M8.localResolvent
    rw [h1]
  unfold M8.IsGoodPair
  dsimp only
  rw [← hΩ, h3, h2]

end QD.Lib.M9CellsShared
