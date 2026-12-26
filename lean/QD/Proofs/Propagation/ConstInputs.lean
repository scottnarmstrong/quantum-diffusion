module

public import QD.Proofs.Propagation.ContSame

/-!
# Proposition 11.1: the constants of the inputs

§11.1. The constants that the inputs choose, read off their
statements in the order of `QD.Propagation.Stmt`: `C_w`, `q*₀`, `C_d⁰`, `μ₀`, `C_fam⁰` of Lemma 11.2 (at the least
admissible input order `q₀ = ⌊10^{13}(q_*+1)⌋ + 1`, so that they do not depend on `q₀`); `ε₂₀`, `C_fam⁰`, `q*₀` of Proposition 8.11
(with
`C_w` of Lemma 11.2, `q_pol = 10⁹`, `C_cor = 1`); `ε₂₀` of Lemma 7.12 and `M3MomentconsClaim` (with `C₀ = 1`, since
`h ≤ n`); `ε₂₀` of Proposition 11.5 (no further families, `ν₀' = 10^{-16}`); the constants `c₀`, `C` of Lemma 5.17,
Lemma 5.13, Lemma 5.14 and Corollary 5.12. Each is chosen where the hypotheses of its input hold, and is a harmless
default elsewhere.
-/

@[expose] public section

namespace QD.Propagation

/-- The least input order `⌊10^{13}(q_*+1)⌋ + 1` allowed at the base order `q_*`. -/
noncomputable def qMin (qStar : ℕ) : ℕ := ⌊(10 : ℝ) ^ (13 : ℕ) * ((qStar : ℝ) + 1)⌋₊ + 1

lemma lt_qMin (qStar : ℕ) : (10 : ℝ) ^ (13 : ℕ) * ((qStar : ℝ) + 1) < qMin qStar := by
  unfold qMin
  push_cast
  exact Nat.lt_floor_add_one _

/-! ### Lemma 11.2 -/

/-- `C_w` of Lemma 11.2. -/
noncomputable def ciCw (hy : Hyps) (B : Base) : ℝ :=
  (hy.contInitial B.cstar B.hc0 B.hc1 B.a B.b B.ha B.hab B.hb B.Cpr B.hCpr B.Cgrid B.hCgrid B.Cemp B.hCemp).choose

lemma one_le_ciCw (hy : Hyps) (B : Base) : 1 ≤ ciCw hy B :=
  (hy.contInitial B.cstar B.hc0 B.hc1 B.a B.b B.ha B.hab B.hb B.Cpr B.hCpr B.Cgrid B.hCgrid B.Cemp B.hCemp).choose_spec.1

/-- `q*₀` of Lemma 11.2. -/
noncomputable def ciQ (hy : Hyps) (B : Base) : ℕ :=
  (hy.contInitial B.cstar B.hc0 B.hc1 B.a B.b B.ha B.hab B.hb B.Cpr B.hCpr B.Cgrid B.hCgrid B.Cemp B.hCemp).choose_spec.2.choose

/-- `C_d⁰` of Lemma 11.2 at `q_*`. -/
noncomputable def ciCd0 (hy : Hyps) (B : Base) (qStar : ℕ) : ℝ :=
  if h : ciQ hy B ≤ qStar ∧ (10 : ℝ) ^ (8 : ℕ) < (10 : ℝ) ^ (-6 : ℤ) * qStar then
    ((hy.contInitial B.cstar B.hc0 B.hc1 B.a B.b B.ha B.hab B.hb B.Cpr B.hCpr B.Cgrid B.hCgrid B.Cemp
      B.hCemp).choose_spec.2.choose_spec qStar h.1 h.2).choose
  else 0

/-- `μ₀` of Lemma 11.2 at `q_*`, `C_d` and the least input order `qMin q_*`. -/
noncomputable def ciMu0 (hy : Hyps) (B : Base) (qStar : ℕ) (Cd : ℝ) : ℝ :=
  if h : ciQ hy B ≤ qStar ∧ (10 : ℝ) ^ (8 : ℕ) < (10 : ℝ) ^ (-6 : ℤ) * qStar then
    if h' : ciCd0 hy B qStar ≤ Cd ∧ 100 ≤ Cd then
      (((hy.contInitial B.cstar B.hc0 B.hc1 B.a B.b B.ha B.hab B.hb B.Cpr B.hCpr B.Cgrid B.hCgrid B.Cemp
        B.hCemp).choose_spec.2.choose_spec qStar h.1 h.2).choose_spec Cd (by rw [ciCd0, dite_eq_left h] at h'; exact h'.1)
          h'.2 (qMin qStar) (lt_qMin qStar)).choose
    else 1
  else 1

lemma ciMu0_pos (hy : Hyps) (B : Base) (qStar : ℕ) (Cd : ℝ) : 0 < ciMu0 hy B qStar Cd := by
  unfold ciMu0
  split_ifs with h h'
  · exact (((hy.contInitial B.cstar B.hc0 B.hc1 B.a B.b B.ha B.hab B.hb B.Cpr B.hCpr B.Cgrid B.hCgrid B.Cemp B.hCemp).choose_spec.2.choose_spec qStar h.1 h.2).choose_spec Cd
      (by rw [ciCd0, dite_eq_left h] at h'; exact h'.1) h'.2 (qMin qStar) (lt_qMin qStar)).choose_spec.1
  · exact one_pos
  · exact one_pos

/-- `C_fam⁰` of Lemma 11.2 at `q_*`, `C_d` and the least input order `qMin q_*`. -/
noncomputable def ciCfam (hy : Hyps) (B : Base) (qStar : ℕ) (Cd : ℝ) : ℕ → ℝ :=
  if h : ciQ hy B ≤ qStar ∧ (10 : ℝ) ^ (8 : ℕ) < (10 : ℝ) ^ (-6 : ℤ) * qStar then
    if h' : ciCd0 hy B qStar ≤ Cd ∧ 100 ≤ Cd then
      (((hy.contInitial B.cstar B.hc0 B.hc1 B.a B.b B.ha B.hab B.hb B.Cpr B.hCpr B.Cgrid B.hCgrid B.Cemp
        B.hCemp).choose_spec.2.choose_spec qStar h.1 h.2).choose_spec Cd (by rw [ciCd0, dite_eq_left h] at h'; exact h'.1)
          h'.2 (qMin qStar) (lt_qMin qStar)).choose_spec.2.2.choose
    else 0
  else 0

/-! ### Proposition 8.11 -/

/-- `ε₂₀` of Proposition 8.11. -/
noncomputable def persistEps (hy : Hyps) (B : Base) : ℝ :=
  (hy.persist B.cstar B.hc0 B.hc1 B.a B.b B.ha B.hab B.hb).choose

lemma persistEps_pos (hy : Hyps) (B : Base) : 0 < persistEps hy B :=
  (hy.persist B.cstar B.hc0 B.hc1 B.a B.b B.ha B.hab B.hb).choose_spec.1

/-- `C_fam⁰` of Proposition 8.11 at `C_w` of Lemma 11.2. -/
noncomputable def persistCfam (hy : Hyps) (B : Base) : ℕ → ℝ :=
  ((hy.persist B.cstar B.hc0 B.hc1 B.a B.b B.ha B.hab B.hb).choose_spec.2 (ciCw hy B) (one_le_ciCw hy B)).choose

/-- `q*₀` of Proposition 8.11 at `q_pol = 10⁹`. -/
noncomputable def persistQ (hy : Hyps) (B : Base) : ℕ :=
  (((hy.persist B.cstar B.hc0 B.hc1 B.a B.b B.ha B.hab B.hb).choose_spec.2 (ciCw hy B)
    (one_le_ciCw hy B)).choose_spec.2 (10 ^ 9)).choose

/-! ### Lemma 7.12, `M3MomentconsClaim` and Proposition 11.5 -/

/-- `ε₂₀` of Lemma 7.12 at `C₀ = 1`. -/
noncomputable def momentEps (hy : Hyps) (B : Base) : ℝ :=
  (hy.moment B.cstar B.hc0 B.hc1 B.a B.b B.ha B.hab B.hb 1 le_rfl).choose_spec.choose

lemma momentEps_pos (hy : Hyps) (B : Base) : 0 < momentEps hy B :=
  (hy.moment B.cstar B.hc0 B.hc1 B.a B.b B.ha B.hab B.hb 1 le_rfl).choose_spec.choose_spec.2.1

/-- `C₂₀₀` of Lemma 7.12 at `C₀ = 1` (the same `choose` as `momentEps`; the `ε₃` of (7.49)). -/
noncomputable def momC200 (hy : Hyps) (B : Base) : ℝ :=
  (hy.moment B.cstar B.hc0 B.hc1 B.a B.b B.ha B.hab B.hb 1 le_rfl).choose

lemma momC200_pos (hy : Hyps) (B : Base) : 0 < momC200 hy B :=
  (hy.moment B.cstar B.hc0 B.hc1 B.a B.b B.ha B.hab B.hb 1 le_rfl).choose_spec.choose_spec.1

/-- `ε₂₀` of `M3MomentconsClaim` at `C₀ = 1`. -/
noncomputable def mcEps (hy : Hyps) (B : Base) : ℝ :=
  (hy.momentcons B.cstar B.hc0 B.hc1 B.a B.b B.ha B.hab B.hb 1 le_rfl).choose_spec.choose

lemma mcEps_pos (hy : Hyps) (B : Base) : 0 < mcEps hy B :=
  (hy.momentcons B.cstar B.hc0 B.hc1 B.a B.b B.ha B.hab B.hb 1 le_rfl).choose_spec.choose_spec.2.1

/-- The threshold `ε₂'` of `M3MomentconsClaim` at `C₀ = 1` and the error `δ > 0` (a default `1` otherwise).
-/
noncomputable def mcEps2 (hy : Hyps) (B : Base) (δ : ℝ) : ℝ :=
  if h : 0 < δ then
    ((hy.momentcons B.cstar B.hc0 B.hc1 B.a B.b B.ha B.hab B.hb 1 le_rfl).choose_spec.choose_spec.2.2 δ h).choose
  else 1

lemma mcEps2_pos (hy : Hyps) (B : Base) (δ : ℝ) : 0 < mcEps2 hy B δ := by
  by_cases h : 0 < δ
  · rw [mcEps2, dite_eq_left h]
    exact ((hy.momentcons B.cstar B.hc0 B.hc1 B.a B.b B.ha B.hab B.hb 1 le_rfl).choose_spec.choose_spec.2.2 δ h).choose_spec.choose_spec.choose_spec.1
  · rw [mcEps2, dite_eq_right h]
    exact one_pos

/-- The threshold `h₀'` of `M3MomentconsClaim` at `C₀ = 1` and the error `δ > 0` (a default `1` otherwise).
-/
noncomputable def mcH0 (hy : Hyps) (B : Base) (δ : ℝ) : ℝ :=
  if h : 0 < δ then
    ((hy.momentcons B.cstar B.hc0 B.hc1 B.a B.b B.ha B.hab B.hb 1 le_rfl).choose_spec.choose_spec.2.2 δ
      h).choose_spec.choose
  else 1

/-- The threshold `Δ'` of `M3MomentconsClaim` at `C₀ = 1` and the error `δ > 0` (a default `1` otherwise).
-/
noncomputable def mcDelta (hy : Hyps) (B : Base) (δ : ℝ) : ℝ :=
  if h : 0 < δ then
    ((hy.momentcons B.cstar B.hc0 B.hc1 B.a B.b B.ha B.hab B.hb 1 le_rfl).choose_spec.choose_spec.2.2 δ
      h).choose_spec.choose_spec.choose
  else 1

lemma mcDelta_pos (hy : Hyps) (B : Base) (δ : ℝ) : 0 < mcDelta hy B δ := by
  by_cases h : 0 < δ
  · rw [mcDelta, dite_eq_left h]
    exact ((hy.momentcons B.cstar B.hc0 B.hc1 B.a B.b B.ha B.hab B.hb 1 le_rfl).choose_spec.choose_spec.2.2 δ h).choose_spec.choose_spec.choose_spec.2.2.1
  · rw [mcDelta, dite_eq_right h]
    exact one_pos

/-- `ε₂₀` of Proposition 11.5 at `q_*`, `C_d`, no further families and `ν₀' = 10^{-16}`. -/
noncomputable def fcEps (hy : Hyps) (B : Base) (qStar : ℕ) (Cd : ℝ) : ℝ :=
  if h : (10 : ℝ) ^ (14 : ℕ) < qStar ∧ 100 ≤ Cd then
    (hy.fCont B.cstar B.hc0 B.hc1 B.a B.b B.ha B.hab B.hb B.Cgrid B.hCgrid qStar h.1 Cd h.2 []
      (fun _ hF => absurd hF List.not_mem_nil) (10 ^ (-16 : ℝ)) (by positivity) le_rfl).choose
  else 1

lemma fcEps_pos (hy : Hyps) (B : Base) (qStar : ℕ) (Cd : ℝ) : 0 < fcEps hy B qStar Cd := by
  by_cases h : (10 : ℝ) ^ (14 : ℕ) < qStar ∧ 100 ≤ Cd
  · rw [fcEps, dite_eq_left h]
    exact (hy.fCont B.cstar B.hc0 B.hc1 B.a B.b B.ha B.hab B.hb B.Cgrid B.hCgrid qStar h.1 Cd h.2 [] (fun _ hF => absurd hF List.not_mem_nil) (10 ^ (-16 : ℝ)) (by positivity) le_rfl).choose_spec.1
  · rw [fcEps, dite_eq_right h]
    exact one_pos

/-! ### The deterministic lemmas of §5 -/

/-- `c₀` of Lemma 5.17. -/
noncomputable def exitC0 (hy : Hyps) (B : Base) : ℝ := (hy.exit B.cstar B.hc0 B.hc1 B.a B.b B.ha B.hab B.hb).choose

/-- `C` of Lemma 5.17. -/
noncomputable def exitC (hy : Hyps) (B : Base) : ℝ :=
  (hy.exit B.cstar B.hc0 B.hc1 B.a B.b B.ha B.hab B.hb).choose_spec.choose

lemma exitC0_pos (hy : Hyps) (B : Base) : 0 < exitC0 hy B :=
  (hy.exit B.cstar B.hc0 B.hc1 B.a B.b B.ha B.hab B.hb).choose_spec.choose_spec.1

lemma exitC_pos (hy : Hyps) (B : Base) : 0 < exitC hy B :=
  (hy.exit B.cstar B.hc0 B.hc1 B.a B.b B.ha B.hab B.hb).choose_spec.choose_spec.2.1

/-- `c₀` of Lemma 5.13. -/
noncomputable def recC0 (hy : Hyps) (B : Base) : ℝ := (hy.recov B.cstar B.hc0 B.hc1).choose

/-- `C` of Lemma 5.13. -/
noncomputable def recC (hy : Hyps) (B : Base) : ℝ := (hy.recov B.cstar B.hc0 B.hc1).choose_spec.choose

lemma recC0_pos (hy : Hyps) (B : Base) : 0 < recC0 hy B := (hy.recov B.cstar B.hc0 B.hc1).choose_spec.choose_spec.1

lemma recC_pos (hy : Hyps) (B : Base) : 0 < recC hy B := (hy.recov B.cstar B.hc0 B.hc1).choose_spec.choose_spec.2.1

/-- `c₀` of Lemma 5.14. -/
noncomputable def twoC0 (hy : Hyps) (B : Base) : ℝ := (hy.two B.cstar B.hc0 B.hc1).choose

/-- `C` of Lemma 5.14. -/
noncomputable def twoC (hy : Hyps) (B : Base) : ℝ := (hy.two B.cstar B.hc0 B.hc1).choose_spec.choose

lemma twoC0_pos (hy : Hyps) (B : Base) : 0 < twoC0 hy B := (hy.two B.cstar B.hc0 B.hc1).choose_spec.choose_spec.1

lemma twoC_pos (hy : Hyps) (B : Base) : 0 < twoC hy B := (hy.two B.cstar B.hc0 B.hc1).choose_spec.choose_spec.2.1

/-- `c₀` of Corollary 5.12. -/
noncomputable def chainC0 (hy : Hyps) (B : Base) : ℝ := (hy.realChain B.cstar B.hc0 B.hc1).choose

/-- `C` of Corollary 5.12. -/
noncomputable def chainC (hy : Hyps) (B : Base) : ℝ := (hy.realChain B.cstar B.hc0 B.hc1).choose_spec.choose

lemma chainC0_pos (hy : Hyps) (B : Base) : 0 < chainC0 hy B :=
  (hy.realChain B.cstar B.hc0 B.hc1).choose_spec.choose_spec.1

lemma chainC_pos (hy : Hyps) (B : Base) : 0 < chainC hy B :=
  (hy.realChain B.cstar B.hc0 B.hc1).choose_spec.choose_spec.2.1

/-- The product `(C_cont + 1)(C_exit + 1)(C_rec + 1)(C_two + 1)(C_chain + 1)` of the constants of §5. -/
noncomputable def cAll (hy : Hyps) (B : Base) : ℝ :=
  (contC hy B + 1) * (exitC hy B + 1) * (recC hy B + 1) * (twoC hy B + 1) * (chainC hy B + 1)

lemma contC_add_one_le_cAll (hy : Hyps) (B : Base) : contC hy B + 1 ≤ cAll hy B := by
  have h1 := contC_pos hy B
  have h2 := exitC_pos hy B
  have h3 := recC_pos hy B
  have h4 := twoC_pos hy B
  have h5 := chainC_pos hy B
  unfold cAll
  have e1 : (1 : ℝ) ≤ (exitC hy B + 1) * (recC hy B + 1) * (twoC hy B + 1) * (chainC hy B + 1) := by
    have a1 : (1 : ℝ) ≤ (exitC hy B + 1) * (recC hy B + 1) := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
    have a2 : (1 : ℝ) ≤ (exitC hy B + 1) * (recC hy B + 1) * (twoC hy B + 1) :=
      one_le_mul_of_one_le_of_one_le a1 (by linarith)
    exact one_le_mul_of_one_le_of_one_le a2 (by linarith)
  calc contC hy B + 1 = (contC hy B + 1) * 1 := (mul_one _).symm
    _ ≤ (contC hy B + 1) * ((exitC hy B + 1) * (recC hy B + 1) * (twoC hy B + 1) * (chainC hy B + 1)) :=
        mul_le_mul_of_nonneg_left e1 (by linarith)
    _ = _ := by ring

lemma one_le_cAll (hy : Hyps) (B : Base) : 1 ≤ cAll hy B := by
  have := contC_add_one_le_cAll hy B
  have := contC_pos hy B
  linarith

/-- The smallest of the radii `c₀` of §5. -/
noncomputable def cSmall (hy : Hyps) (B : Base) : ℝ :=
  min (exitC0 hy B) (min (recC0 hy B) (min (twoC0 hy B) (chainC0 hy B)))

lemma cSmall_pos (hy : Hyps) (B : Base) : 0 < cSmall hy B :=
  lt_min (exitC0_pos hy B) (lt_min (recC0_pos hy B) (lt_min (twoC0_pos hy B) (chainC0_pos hy B)))

lemma cSmall_le_exitC0 (hy : Hyps) (B : Base) : cSmall hy B ≤ exitC0 hy B := min_le_left _ _

lemma cSmall_le_twoC0 (hy : Hyps) (B : Base) : cSmall hy B ≤ twoC0 hy B :=
  (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))

lemma cSmall_le_chainC0 (hy : Hyps) (B : Base) : cSmall hy B ≤ chainC0 hy B :=
  (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))

/-- The geometric factor `2^{0.2}/(1 - 2^{-0.2})` of the sums over the doubling intervals. -/
noncomputable def geomK : ℝ := (2 : ℝ) ^ (0.2 : ℝ) / (1 - (2 : ℝ) ^ (-(0.2 : ℝ)))

lemma geomK_pos : 0 < geomK := by
  have h : (2 : ℝ) ^ (-(0.2 : ℝ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  exact div_pos (by positivity) (by linarith only [h])

end QD.Propagation
