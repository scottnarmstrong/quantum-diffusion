module

public import QD.Defs.M4.Tests
public import QD.Defs.M4.Bounds
public import QD.Defs.M6.Initial
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import QD.Lib.SchattenNorm

/-!
# Proposition 11.1: the stop bounds at the fixed exponent `ν₀' = 10⁻¹⁶`

§11.1 ("We may decrease `ν₀` afterwards"). Proposition 11.5 is applied with no
further families and the fixed exponent `ν₀' = 10⁻¹⁶`, so its threshold `ε₂₀` is known before `μ₀`. Its hypotheses then read
the bounds at `R' = J^{ν₀'} ≥ R = J^{ν₀}` and the tests of the base family only. This file gives the comparisons: the tests with
further families contain those without; the setup at `ν₀` is one at `ν₀'`; the bounds of Definition 8.9 and (8.4)
weaken from `R` to `R'`; the basic bounds at `R'` follow from those at `R` once the diagonal blocks have moved by at most
`R'^{-2}/10`; and the block change `J^{-1/4}` of the stop is below `R'^{-2}/10`.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace QD.Propagation

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The orbital tests are monotone in the set of tested pairs. -/
lemma orbitalTestsAt_mono {θ : ℝ} {S : Matrix Λ Λ ℝ} {g₀ : Λ → ℂ} {G₀ G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {h b f : ℝ} {w : ℝ → ℝ} {qpol : ℕ} {𝒯 𝒯' : Set ((ℕ → ℝ) × (Fin 3 → ℕ))} {𝒦 : Set (Finset (Fin 3 → ℤ))}
    (hT : 𝒯' ⊆ 𝒯) (h𝒯 : M4.OrbitalTestsAt θ S g₀ G₀ G h b f w qpol 𝒯 𝒦) :
    M4.OrbitalTestsAt θ S g₀ G₀ G h b f w qpol 𝒯' 𝒦 := by
  intro G' hG'
  obtain ⟨h1, h2⟩ := h𝒯 G' hG'
  exact ⟨fun x₀ ψ hψ => ⟨(h1 x₀ ψ hψ).1, fun p hp => (h1 x₀ ψ hψ).2 p (hT hp)⟩, fun p hp => h2 p (hT hp)⟩

/-- The tested pairs of the base family are among those with further families. -/
lemma continuationTested_nil_subset (J h hJ : ℝ) (qstar : ℕ) (Cd : ℝ) (further : List (ℕ × ℝ)) :
    M4.continuationTested J h hJ qstar Cd [] ⊆ M4.continuationTested J h hJ qstar Cd further := by
  intro p hp
  rcases hp with hp | ⟨F, hF, -⟩
  · exact Or.inl hp
  · simp at hF

/-- The tests for the continuation with further families imply those of the base family alone. -/
lemma continuationTests_nil {θ : ℝ} {S : Matrix Λ Λ ℝ} {g₀ : Λ → ℂ} {G₀ G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {n : ℕ}
    {J η s sIn sFin : ℝ} {qstar : ℕ} {Cd : ℝ} {further : List (ℕ × ℝ)}
    (h : M4.ContinuationTests θ S g₀ G₀ G n J η s sIn sFin qstar Cd further) :
    M4.ContinuationTests θ S g₀ G₀ G n J η s sIn sFin qstar Cd [] :=
  orbitalTestsAt_mono (continuationTested_nil_subset _ _ _ _ _ _) h

/-- The setup at `ν₀` is one at every larger admissible exponent. -/
lemma isInitialSetup_mono {ν₀ ν₀' J : ℝ} {n M : ℕ} (h : M6.IsInitialSetup ν₀ J n M) (hle : ν₀ ≤ ν₀')
    (hν' : ν₀' ≤ 10 ^ (-16 : ℝ)) : M6.IsInitialSetup ν₀' J n M := by
  obtain ⟨hJ, hν0, -, hn, hR⟩ := h
  refine ⟨hJ, hν0.trans_le hle, hν', hn, hR.trans ?_⟩
  exact Real.rpow_le_rpow_of_exponent_le (by linarith) hle

/-- (8.4) weakens with `R`. -/
lemma offDiagonalBound_mono {R R' : ℝ} {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hR : 0 ≤ R) (hRR : R ≤ R')
    (h : M4.OffDiagonalBound R H) : M4.OffDiagonalBound R' H :=
  h.trans (pow_le_pow_left₀ hR hRR 2)

/-- The conditions of Definition 8.9 weaken with `R` and `ε₂`. -/
lemma evolutionCore_mono {S : Matrix Λ Λ ℝ} {s η : ℝ} {m : ℂ} {n : ℕ} {R R' ε₂ ε₂' : ℝ}
    {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : Λ → ℂ} (hR : 0 < R) (hRR : R ≤ R') (hε : ε₂ ≤ ε₂')
    (h : M4.EvolutionCore S s η m n R ε₂ G g) : M4.EvolutionCore S s η m n R' ε₂' G g := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hsq : R ^ 2 ≤ R' ^ 2 := pow_le_pow_left₀ hR.le hRR 2
  have hinv : (R' ^ 2)⁻¹ ≤ (R ^ 2)⁻¹ := inv_anti₀ (by positivity) hsq
  have hh : 0 ≤ heightLength (1 - s) η ^ 2 := sq_nonneg _
  refine ⟨fun x y => (h1 x y).trans hsq, fun x => ⟨hinv.trans (h2 x).1, (h2 x).2.trans hsq⟩, h3, ?_, h5, ?_⟩
  · exact h4.trans (mul_le_mul_of_nonneg_right hε hh)
  · exact h6.trans (mul_le_mul_of_nonneg_right hε hh)

/-- `A - a • 1 ⪰ 0` and `b ≤ a` give `A - b • 1 ⪰ 0`. -/
lemma posSemidef_sub_smul_one_of_le {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} {a b : ℝ} (hba : b ≤ a)
    (h : Matrix.PosSemidef (A - ((a : ℝ) : ℂ) • 1)) : Matrix.PosSemidef (A - ((b : ℝ) : ℂ) • 1) := by
  have e : A - ((b : ℝ) : ℂ) • 1 = (A - ((a : ℝ) : ℂ) • 1) + ((a - b : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
    push_cast
    rw [sub_smul]
    abel
  rw [e]
  refine h.add (Matrix.PosSemidef.one.smul ?_)
  exact_mod_cast sub_nonneg.2 hba

/-- `a • 1 - A ⪰ 0` and `a ≤ b` give `b • 1 - A ⪰ 0`. -/
lemma posSemidef_smul_one_sub_of_le {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} {a b : ℝ} (hab : a ≤ b)
    (h : Matrix.PosSemidef (((a : ℝ) : ℂ) • 1 - A)) : Matrix.PosSemidef (((b : ℝ) : ℂ) • 1 - A) := by
  have e : ((b : ℝ) : ℂ) • 1 - A = (((a : ℝ) : ℂ) • 1 - A) + ((b - a : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
    push_cast
    rw [sub_smul]
    abel
  rw [e]
  refine h.add (Matrix.PosSemidef.one.smul ?_)
  exact_mod_cast sub_nonneg.2 hab

/-- The basic bounds at `R' ≥ R`: the reference bounds weaken, and the change of the diagonal blocks is assumed at the scale of
`R'`. -/
lemma basicBounds_of_le {n : ℕ} {L R R' h : ℝ} {G₀ G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hR : 0 < R) (hRR : R ≤ R')
    (hb : M4.BasicBounds n L R h G₀ G) (hG : ∀ x, matOpNorm (block G x x - block G₀ x x) ≤ (R' ^ 2)⁻¹ / 10) :
    M4.BasicBounds n L R' h G₀ G := by
  obtain ⟨h1, h2, h3⟩ := hb
  refine ⟨h1.trans hRR, h2, fun x => ⟨?_, ?_, hG x⟩⟩
  · exact posSemidef_sub_smul_one_of_le (inv_anti₀ hR hRR) (h3 x).1
  · exact posSemidef_smul_one_sub_of_le hRR (h3 x).2.1

/-- The block change `J^{-1/4}` of the stop is strictly below `R'^{-2}/10` for `R' = J^{10⁻¹⁶}` and `J ≥ 10⁵`. -/
lemma rpow_quarter_lt {J : ℝ} (hJ : (10 : ℝ) ^ (5 : ℕ) ≤ J) :
    J ^ (-(1 / 4 : ℝ)) < ((J ^ (10 ^ (-16 : ℝ) : ℝ)) ^ 2)⁻¹ / 10 := by
  have hJ1 : 1 < J := lt_of_lt_of_le (by norm_num) hJ
  have hJ0 : 0 < J := by linarith
  have hsmall : (10 : ℝ) ^ (-16 : ℝ) < 1 / 20 := by
    rw [Real.rpow_neg (by norm_num)]
    have : (20 : ℝ) < 10 ^ (16 : ℝ) := by
      rw [show (16 : ℝ) = ((16 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    rw [inv_lt_comm₀ (by positivity) (by norm_num)]
    simpa using this
  have e1 : (J ^ (10 ^ (-16 : ℝ) : ℝ)) ^ 2 = J ^ (2 * 10 ^ (-16 : ℝ) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hJ0.le, mul_comm]
    norm_num
  have hlt : J ^ (2 * 10 ^ (-16 : ℝ) : ℝ) < J ^ (1 / 20 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt hJ1 (by linarith)
  -- `10 J^{1/20} ≤ J^{1/4}`, i.e. `10 ≤ J^{1/5}`
  have h5 : (10 : ℝ) ≤ J ^ (1 / 5 : ℝ) := by
    have h := Real.rpow_le_rpow (by norm_num) hJ (by norm_num : (0 : ℝ) ≤ 1 / 5)
    refine le_trans (le_of_eq ?_) h
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hsplit : J ^ (1 / 4 : ℝ) = J ^ (1 / 5 : ℝ) * J ^ (1 / 20 : ℝ) := by
    rw [← Real.rpow_add hJ0]
    norm_num
  have hpos : 0 < J ^ (2 * 10 ^ (-16 : ℝ) : ℝ) := Real.rpow_pos_of_pos hJ0 _
  have hq : 0 < J ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hJ0 _
  rw [e1, Real.rpow_neg hJ0.le, inv_div_left, inv_lt_inv₀ hq (by positivity)]
  have h20 : 0 < J ^ (1 / 20 : ℝ) := Real.rpow_pos_of_pos hJ0 _
  calc 10 * J ^ (2 * 10 ^ (-16 : ℝ) : ℝ) = J ^ (2 * 10 ^ (-16 : ℝ) : ℝ) * 10 := mul_comm _ _
    _ < J ^ (1 / 20 : ℝ) * 10 := by gcongr
    _ ≤ J ^ (1 / 20 : ℝ) * J ^ (1 / 5 : ℝ) := by gcongr
    _ = J ^ (1 / 4 : ℝ) := by rw [hsplit, mul_comm]

/-- `x ≤ θ w` with `0 ≤ x`, `0 < θ ≤ θ'` gives `x ≤ θ' w`. -/
lemma le_mul_of_le_mul {x θ θ' w : ℝ} (hx : 0 ≤ x) (hθ : 0 < θ) (hθθ : θ ≤ θ') (h : x ≤ θ * w) : x ≤ θ' * w := by
  have hw : 0 ≤ w := by
    by_contra hneg
    push Not at hneg
    nlinarith
  exact h.trans (mul_le_mul_of_nonneg_right hθθ hw)

/-- The orbital tests weaken when the factor `θ` of the right sides grows, given nonnegative `U(ψ)` (true when
`Im (G₀)ₓₓ ⪰ 0`, e.g. under the basic bounds). -/
lemma orbitalTestsAt_mono_theta {θ θ' : ℝ} {S : Matrix Λ Λ ℝ} {g₀ : Λ → ℂ} {G₀ G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {h b f : ℝ} {w : ℝ → ℝ} {qpol : ℕ} {𝒯 : Set ((ℕ → ℝ) × (Fin 3 → ℕ))} {𝒦 : Set (Finset (Fin 3 → ℤ))}
    (hθ : 0 < θ) (hθθ : θ ≤ θ') (hU : ∀ x₀ ψ, 0 ≤ M4.testU G₀ x₀ ψ)
    (h𝒯 : M4.OrbitalTestsAt θ S g₀ G₀ G h b f w qpol 𝒯 𝒦) : M4.OrbitalTestsAt θ' S g₀ G₀ G h b f w qpol 𝒯 𝒦 := by
  intro G' hG'
  obtain ⟨h1, h2⟩ := h𝒯 G' hG'
  refine ⟨fun x₀ ψ hψ => ⟨?_, fun p hp => ?_⟩, fun p hp => ⟨fun x y => ?_, fun Λ' hΛ' => ?_⟩⟩
  · exact le_mul_of_le_mul (Finset.sum_nonneg fun x _ => sq_nonneg _) hθ hθθ (h1 x₀ ψ hψ).1
  · exact ((h1 x₀ ψ hψ).2 p hp).trans
      (mul_le_mul_of_nonneg_right hθθ (mul_nonneg (sq_nonneg h) (hU x₀ ψ)))
  · exact le_mul_of_le_mul (norm_nonneg _) hθ hθθ ((h2 p hp).1 x y)
  · exact le_mul_of_le_mul (le_max_of_le_left (QD.Lib.SchattenNorm.schattenNorm_nonneg _ _)) hθ hθθ
      ((h2 p hp).2 Λ' hΛ')

/-- The tests for the continuation weaken when `θ` grows (given `U(ψ) ≥ 0`). -/
lemma continuationTests_mono_theta {θ θ' : ℝ} {S : Matrix Λ Λ ℝ} {g₀ : Λ → ℂ} {G₀ G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {n : ℕ} {J η s sIn sFin : ℝ} {qstar : ℕ} {Cd : ℝ} {further : List (ℕ × ℝ)} (hθ : 0 < θ) (hθθ : θ ≤ θ')
    (hU : ∀ x₀ ψ, 0 ≤ M4.testU G₀ x₀ ψ) (h : M4.ContinuationTests θ S g₀ G₀ G n J η s sIn sFin qstar Cd further) :
    M4.ContinuationTests θ' S g₀ G₀ G n J η s sIn sFin qstar Cd further :=
  orbitalTestsAt_mono_theta hθ hθθ hU h

/-- Under the basic bounds `U(ψ) = ⟨ψ, Im (G₀)ₓₓ ψ⟩ ≥ 0`. -/
lemma testU_nonneg_of_basicBounds {n : ℕ} {L R h : ℝ} {G₀ G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hR : 0 < R)
    (hb : M4.BasicBounds n L R h G₀ G) (x₀ : Λ) (ψ : Fin M → ℂ) : 0 ≤ M4.testU G₀ x₀ ψ := by
  have h1 := (hb.2.2 x₀).1
  have h2 : Matrix.PosSemidef (matImPart (block G₀ x₀ x₀) - ((0 : ℝ) : ℂ) • 1) :=
    posSemidef_sub_smul_one_of_le (inv_nonneg.2 hR.le) h1
  rw [Complex.ofReal_zero, zero_smul, sub_zero] at h2
  have := h2.dotProduct_mulVec_nonneg ψ
  exact (Complex.nonneg_iff.1 this).1

end QD.Propagation
