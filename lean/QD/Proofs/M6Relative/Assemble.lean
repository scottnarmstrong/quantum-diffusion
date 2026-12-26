module

public import QD.Statements.M6.M6Relative

/-!
# Lemma 10.7: the conclusion clause by clause

The statement has the form "outside an event of probability at most `(n+M)^{C_q}exp(-cM^{0.96})`, simultaneously for every time
reached up to the stopping time and every start of a doubling interval before it, a clause holds". `Part Q` is that form for a
clause `Q` of the data `(v_s, X_s)`, `(v_{s_a}, X_{s_a})`. Two parts combine (`Part.and`, union bound), a clause may be weakened
deterministically (`Part.imp`), and the target is `Part targetClause` (`stmt_iff`). The target clause follows from six parts
(`stmt_of_parts`): the two invertibility clauses, the trace part, the matrix part and the relative-norm part of the distance,
and at `η = 0` the difference of the real comparison matrices.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexConjugate NNReal ENNReal ComplexOrder

namespace QD.M6Relative

/-- A clause of the conclusion, read at `M Λ S E η C_q s s_a v_s X_s v_{s_a} X_{s_a}`. -/
abbrev Clause : Type :=
  (M : ℕ) → (Λ : Finset (Fin 3 → ℤ)) → Matrix Λ Λ ℝ → ℝ → ℝ → ℝ → ℝ≥0 → ℝ≥0 → (Λ → ℂ) → Matrix Λ Λ ℂ → (Λ → ℂ) →
    Matrix Λ Λ ℂ → Prop

/-- The bad event of a clause: some time `s` up to which the path is live and some start `s_a ≤ s` of a doubling interval
containing `s` at which the clause fails. -/
def Bad (Q : Clause) (M n : ℕ) (Λ : Finset (Fin 3 → ℤ)) (cd : Cond) (E η b A Cpr q CH Cpos Cmom Cop Cq : ℝ) {Ω : Type}
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ) (gp : ℝ≥0 → Ω → Λ → ℂ) : Set Ω :=
    let S := walkMatrix cd Λ
    let z : ℂ := ⟨E, η⟩
    let m : ℂ := if 0 < η then scStieltjes z else mscBoundary E
    let H : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun s ω => hermitianBM S W s ω
    let G : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun s ω => shiftedResolvent (H s ω) S s z (gp s ω)
    let h : ℝ≥0 → ℝ := fun s => heightLength (1 - s) η
    let Live : ℝ≥0 → Ω → Prop := fun s ω => ∀ u : ℝ≥0, u ≤ s →
      (u : ℝ) ≤ 1 ∧ (η = 0 → (u : ℝ) < 1) ∧ h u ≤ min ((M : ℝ) ^ b) (A * n) ∧
      (if 0 < η then IsUpperSolution (H u ω) S u z (gp u ω) else IsPositiveBranch (H u ω) S u E (gp u ω)) ∧
      M6.StoppingBounds S Cpr q CH Cpos Cmom Cop u η z m (H u ω) (gp u ω)
    let v : ℝ≥0 → Ω → Λ → ℂ := fun u ω => traceGap (gp u ω) (fun x => conj (gp u ω x))
    let X : ℝ≥0 → Ω → Matrix Λ Λ ℂ := fun u ω => twoRes (G u ω) (G u ω)ᴴ
    {ω | ¬ ∀ s : ℝ≥0, Live s ω → ∀ sa : ℝ≥0, sa ≤ s → (∃ k : ℕ, h sa = h 0 * 2 ^ k) → h s ≤ 2 * h sa →
        Q M Λ S E η Cq s sa (v s ω) (X s ω) (v sa ω) (X sa ω)}

/-- The form of the statement for a clause `Q`, with the constants in the order of the statement. -/
def Part (Q : Clause) : Prop :=
  ∀ a b' : ℝ, -2 < a → a ≤ b' → b' < 2 → ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 → ∀ A : ℝ, 0 < A →
  ∃ Cpr₀ : ℝ, 1 ≤ Cpr₀ ∧ ∀ Cpr : ℝ, Cpr₀ ≤ Cpr →
  ∀ CH Cpos : ℝ, 0 < CH → 4 < Cpos → ∀ b : ℝ, 0 < b →
  ∃ q₀ : ℝ, 10003 ≤ q₀ ∧ ∀ q : ℝ, q₀ ≤ q → ∀ Cmom Cop : ℝ, 4 < Cmom → 16 < Cop →
  ∃ Cq c : ℝ, 0 < Cq ∧ 0 < c ∧ ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
  ∀ n : ℕ, Real.log ((n : ℝ) + 1) ≤ (M : ℝ) ^ (0.95 : ℝ) →
  ∀ Λ : Finset (Fin 3 → ℤ), IsCubeOfSide Λ n →
  ∀ cd : Cond, (∀ x j, cstar ≤ cd x j) → (∀ x, cd.degree x ≤ 1 / 2) →
  ∀ E : ℝ, a ≤ E → E ≤ b' → ∀ η : ℝ, (η = 0 ∨ ((n : ℝ) ^ (-2 : ℝ) ≤ η ∧ η ≤ 1)) →
  ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
  ∀ gp : ℝ≥0 → Ω → Λ → ℂ,
    P (Bad Q M n Λ cd E η b A Cpr q CH Cpos Cmom Cop Cq W gp) ≤
      ENNReal.ofReal (((n : ℝ) + M) ^ Cq * Real.exp (-(c * (M : ℝ) ^ (0.96 : ℝ))))

/-- The clause is monotone in the constant `C_q`. -/
def Clause.Mono (Q : Clause) : Prop :=
  ∀ M Λ S E η Cq Cq' s sa vs Xs va Xa, 0 < Cq → Cq ≤ Cq' → Q M Λ S E η Cq s sa vs Xs va Xa →
    Q M Λ S E η Cq' s sa vs Xs va Xa

/-- The exceptional probability is monotone in `C_q` and antitone in `c`. -/
lemma tail_mono {n M : ℕ} (hM : 1 ≤ M) {Cq Cq' c c' : ℝ} (hCq : Cq ≤ Cq') (hc : c' ≤ c) :
    ((n : ℝ) + M) ^ Cq * Real.exp (-(c * (M : ℝ) ^ (0.96 : ℝ))) ≤
      ((n : ℝ) + M) ^ Cq' * Real.exp (-(c' * (M : ℝ) ^ (0.96 : ℝ))) := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) + M := by
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hM0 : (0 : ℝ) ≤ (M : ℝ) ^ (0.96 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg M) _
  refine mul_le_mul (Real.rpow_le_rpow_of_exponent_le h1 hCq) ?_ (Real.exp_pos _).le (by positivity)
  exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hc hM0))

/-- Two exceptional probabilities add up to one with `C_q + 1`, for `n + M ≥ 2`. -/
lemma tail_add {n M : ℕ} (hM : 2 ≤ M) {Cq c : ℝ} :
    2 * (((n : ℝ) + M) ^ Cq * Real.exp (-(c * (M : ℝ) ^ (0.96 : ℝ)))) ≤
      ((n : ℝ) + M) ^ (Cq + 1) * Real.exp (-(c * (M : ℝ) ^ (0.96 : ℝ))) := by
  have h2 : (2 : ℝ) ≤ (n : ℝ) + M := by
    have : (2 : ℝ) ≤ M := by exact_mod_cast hM
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  rw [Real.rpow_add (by linarith), Real.rpow_one]
  have h0 : 0 ≤ ((n : ℝ) + M) ^ Cq := Real.rpow_nonneg (by linarith) _
  have e : (2 : ℝ) * (((n : ℝ) + M) ^ Cq * Real.exp (-(c * (M : ℝ) ^ (0.96 : ℝ)))) =
      ((n : ℝ) + M) ^ Cq * (2 * Real.exp (-(c * (M : ℝ) ^ (0.96 : ℝ)))) := by ring
  rw [e, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le) h0

/-- The bad event of a conjunction is in the union of the bad events. -/
lemma bad_and_subset {Q₁ Q₂ : Clause} (hm₁ : Q₁.Mono) (hm₂ : Q₂.Mono) {M n : ℕ} {Λ : Finset (Fin 3 → ℤ)} {cd : Cond}
    {E η b A Cpr q CH Cpos Cmom Cop Cq₁ Cq₂ Cq : ℝ} (h₁ : 0 < Cq₁) (h₂ : 0 < Cq₂) (h₁' : Cq₁ ≤ Cq) (h₂' : Cq₂ ≤ Cq)
    {Ω : Type} (W : LatticeDirection M → ℝ≥0 → Ω → ℝ) (gp : ℝ≥0 → Ω → Λ → ℂ) :
    Bad (fun M Λ S E η Cq s sa vs Xs va Xa => Q₁ M Λ S E η Cq s sa vs Xs va Xa ∧ Q₂ M Λ S E η Cq s sa vs Xs va Xa)
        M n Λ cd E η b A Cpr q CH Cpos Cmom Cop Cq W gp ⊆
      Bad Q₁ M n Λ cd E η b A Cpr q CH Cpos Cmom Cop Cq₁ W gp ∪ Bad Q₂ M n Λ cd E η b A Cpr q CH Cpos Cmom Cop Cq₂ W gp := by
  intro ω hω
  by_contra hn
  simp only [Set.mem_union, not_or] at hn
  obtain ⟨hn₁, hn₂⟩ := hn
  simp only [Bad, Set.mem_ofPred_eq, not_not] at hn₁ hn₂ hω
  exact hω fun s hs sa hsa hk hh =>
    ⟨hm₁ _ _ _ _ _ _ _ _ _ _ _ _ _ h₁ h₁' (hn₁ s hs sa hsa hk hh), hm₂ _ _ _ _ _ _ _ _ _ _ _ _ _ h₂ h₂' (hn₂ s hs sa hsa hk hh)⟩

/-- **Union bound**: two parts give their conjunction. -/
theorem Part.and {Q₁ Q₂ : Clause} (h₁ : Part Q₁) (h₂ : Part Q₂) (hm₁ : Q₁.Mono) (hm₂ : Q₂.Mono) :
    Part (fun M Λ S E η Cq s sa vs Xs va Xa => Q₁ M Λ S E η Cq s sa vs Xs va Xa ∧ Q₂ M Λ S E η Cq s sa vs Xs va Xa) := by
  intro a b' ha hab hb' cstar hcs hcs' A hA
  obtain ⟨C₁, hC₁, k₁⟩ := h₁ a b' ha hab hb' cstar hcs hcs' A hA
  obtain ⟨C₂, hC₂, k₂⟩ := h₂ a b' ha hab hb' cstar hcs hcs' A hA
  refine ⟨max C₁ C₂, hC₁.trans (le_max_left _ _), fun Cpr hCpr CH Cpos hCH hCpos b hb => ?_⟩
  obtain ⟨q₁, hq₁, l₁⟩ := k₁ Cpr ((le_max_left _ _).trans hCpr) CH Cpos hCH hCpos b hb
  obtain ⟨q₂, hq₂, l₂⟩ := k₂ Cpr ((le_max_right _ _).trans hCpr) CH Cpos hCH hCpos b hb
  refine ⟨max q₁ q₂, hq₁.trans (le_max_left _ _), fun q hq Cmom Cop hCmom hCop => ?_⟩
  obtain ⟨Cq₁, c₁, hCq₁, hc₁, M₁, j₁⟩ := l₁ q ((le_max_left _ _).trans hq) Cmom Cop hCmom hCop
  obtain ⟨Cq₂, c₂, hCq₂, hc₂, M₂, j₂⟩ := l₂ q ((le_max_right _ _).trans hq) Cmom Cop hCmom hCop
  refine ⟨max Cq₁ Cq₂ + 1, min c₁ c₂, by positivity, lt_min hc₁ hc₂, max (max M₁ M₂) 2, fun M hM n hn Λ hΛ cd hcd hdeg
    E haE hEb η hη Ω mΩ P ℱ W hW gp => ?_⟩
  have hM₁ : M₁ ≤ M := (le_max_left _ _).trans ((le_max_left _ _).trans hM)
  have hM₂ : M₂ ≤ M := (le_max_right _ _).trans ((le_max_left _ _).trans hM)
  have hM2 : 2 ≤ M := (le_max_right _ _).trans hM
  have p₁ := j₁ M hM₁ n hn Λ hΛ cd hcd hdeg E haE hEb η hη Ω mΩ P ℱ W hW gp
  have p₂ := j₂ M hM₂ n hn Λ hΛ cd hcd hdeg E haE hEb η hη Ω mΩ P ℱ W hW gp
  have hsub := bad_and_subset (cd := cd) (E := E) (η := η) (b := b) (A := A) (Cpr := Cpr) (q := q) (CH := CH)
    (Cpos := Cpos) (Cmom := Cmom) (Cop := Cop) (n := n) hm₁ hm₂ hCq₁ hCq₂
    ((le_max_left Cq₁ Cq₂).trans (le_add_of_nonneg_right zero_le_one))
    ((le_max_right Cq₁ Cq₂).trans (le_add_of_nonneg_right zero_le_one)) W gp
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  set B : ℝ := ((n : ℝ) + M) ^ (max Cq₁ Cq₂) * Real.exp (-(min c₁ c₂ * (M : ℝ) ^ (0.96 : ℝ))) with hB
  have hM1 : 1 ≤ M := le_trans (by norm_num) hM2
  have e₁ := tail_mono (n := n) hM1 (le_max_left Cq₁ Cq₂) (min_le_left c₁ c₂)
  have e₂ := tail_mono (n := n) hM1 (le_max_right Cq₁ Cq₂) (min_le_right c₁ c₂)
  have hB0 : 0 ≤ ((n : ℝ) + M) ^ Cq₁ * Real.exp (-(c₁ * (M : ℝ) ^ (0.96 : ℝ))) := by
    have : (0 : ℝ) ≤ (n : ℝ) + M := by positivity
    exact mul_nonneg (Real.rpow_nonneg this _) (Real.exp_pos _).le
  calc P (Bad Q₁ M n Λ cd E η b A Cpr q CH Cpos Cmom Cop Cq₁ W gp) +
        P (Bad Q₂ M n Λ cd E η b A Cpr q CH Cpos Cmom Cop Cq₂ W gp)
      ≤ ENNReal.ofReal B + ENNReal.ofReal B :=
        add_le_add (p₁.trans (ENNReal.ofReal_le_ofReal e₁)) (p₂.trans (ENNReal.ofReal_le_ofReal e₂))
    _ = ENNReal.ofReal (2 * B) := by
        rw [← ENNReal.ofReal_add (hB0.trans e₁) (hB0.trans e₁), two_mul]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (tail_add hM2)

/-- **Deterministic weakening**: a clause implying another with `C_q` multiplied by `K ≥ 1`. -/
theorem Part.imp {Q₁ Q₂ : Clause} (K : ℝ) (hK : 1 ≤ K)
    (h : ∀ M Λ S E η Cq s sa vs Xs va Xa, 0 < Cq → Q₁ M Λ S E η Cq s sa vs Xs va Xa → Q₂ M Λ S E η (K * Cq) s sa vs Xs va Xa)
    (h₁ : Part Q₁) : Part Q₂ := by
  intro a b' ha hab hb' cstar hcs hcs' A hA
  obtain ⟨C₁, hC₁, k₁⟩ := h₁ a b' ha hab hb' cstar hcs hcs' A hA
  refine ⟨C₁, hC₁, fun Cpr hCpr CH Cpos hCH hCpos b hb => ?_⟩
  obtain ⟨q₁, hq₁, l₁⟩ := k₁ Cpr hCpr CH Cpos hCH hCpos b hb
  refine ⟨q₁, hq₁, fun q hq Cmom Cop hCmom hCop => ?_⟩
  obtain ⟨Cq, c, hCq, hc, M₁, j₁⟩ := l₁ q hq Cmom Cop hCmom hCop
  refine ⟨K * Cq, c, by positivity, hc, max M₁ 1, fun M hM n hn Λ hΛ cd hcd hdeg E haE hEb η hη Ω mΩ P ℱ W hW gp => ?_⟩
  have p₁ := j₁ M ((le_max_left _ _).trans hM) n hn Λ hΛ cd hcd hdeg E haE hEb η hη Ω mΩ P ℱ W hW gp
  have hsub : Bad Q₂ M n Λ cd E η b A Cpr q CH Cpos Cmom Cop (K * Cq) W gp ⊆
      Bad Q₁ M n Λ cd E η b A Cpr q CH Cpos Cmom Cop Cq W gp := by
    intro ω hω
    simp only [Bad, Set.mem_ofPred_eq] at hω ⊢
    exact fun hn' => hω fun s hs sa hsa hk hh => h _ _ _ _ _ _ _ _ _ _ _ _ hCq (hn' s hs sa hsa hk hh)
  refine (measure_mono hsub).trans (p₁.trans (ENNReal.ofReal_le_ofReal ?_))
  exact tail_mono ((le_max_right _ _).trans hM) (le_mul_of_one_le_left hCq.le hK) le_rfl

/-- The clause of the statement. -/
def targetClause : Clause := fun M Λ S E η Cq s sa vs Xs va Xa =>
  let z : ℂ := ⟨E, η⟩
  let m : ℂ := if 0 < η then scStieltjes z else mscBoundary E
  let 𝒬 := cellAverage (M6.singletonGrid Λ)
  let Δ : ℂ := specGap z (conj z)
  let vS : ℂ := vStarPair m (conj m)
  IsUnit (1 - ((s - sa : ℝ) : ℂ) • (Xa * cplx S)) ∧
    M7.contErrorOpp S 𝒬 s sa Δ vS vs Xs va Xa ≤ ENNReal.ofReal (Cq * (M : ℝ) ^ (-0.516 : ℝ)) ∧
    (η = 0 →
      IsUnit (1 + ((1 - s : ℝ) : ℂ) • (continuation S (s - sa) Xa * (1 - cplx S))) ∧
      relNorm (energyForm S (1 - s) 0)
          (comparisonC (transformT 𝒬 (1 - s) 0 vS vs) (transfer S (1 - s) Xs) -
            comparisonC (transformT 𝒬 (1 - s) 0 vS va) (transfer S (1 - s) (continuation S (s - sa) Xa))) ≤
        ENNReal.ofReal (Cq * (M : ℝ) ^ (-0.516 : ℝ)))

/-- The statement is the form `Part` of its clause. -/
theorem stmt_iff : QD.M6Relative.Stmt ↔ Part targetClause := Iff.rfl

/-- Conjunctions of monotone clauses are monotone. -/
lemma Clause.Mono.and {Q₁ Q₂ : Clause} (h₁ : Q₁.Mono) (h₂ : Q₂.Mono) :
    Clause.Mono (fun M Λ S E η Cq s sa vs Xs va Xa => Q₁ M Λ S E η Cq s sa vs Xs va Xa ∧ Q₂ M Λ S E η Cq s sa vs Xs va Xa) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ hC hCC h => ⟨h₁ _ _ _ _ _ _ _ _ _ _ _ _ _ hC hCC h.1, h₂ _ _ _ _ _ _ _ _ _ _ _ _ _ hC hCC h.2⟩

/-- First clause: the continuation inverse from `s_a` to `s` exists. -/
def unitClause : Clause := fun _ _ S _ _ _ s sa _ _ _ Xa => IsUnit (1 - ((s - sa : ℝ) : ℂ) • (Xa * cplx S))

/-- The trace part of the distance. -/
def traceClause : Clause := fun M Λ _ _ _ Cq _ _ vs _ va _ =>
  matOpNorm (Matrix.diagonal (fun x => vs x - va x) * cellAverage (M6.singletonGrid Λ)) ≤ Cq * (M : ℝ) ^ (-0.516 : ℝ)

/-- The matrix part of the distance, `(τ + |Δ|)‖X_s - 𝒴‖`. -/
def matrixClause : Clause := fun M _ S E η Cq s sa _ Xs _ Xa =>
  ((1 - s : ℝ) + ‖specGap (⟨E, η⟩ : ℂ) (conj ⟨E, η⟩)‖) * matOpNorm (Xs - continuation S (s - sa) Xa) ≤
    Cq * (M : ℝ) ^ (-0.516 : ℝ)

/-- The relative-norm part of the distance, the comparison matrices `C_τ` of the two data. -/
def centredClause : Clause := fun M Λ S E η Cq s sa vs Xs va Xa =>
  let z : ℂ := ⟨E, η⟩
  let m : ℂ := if 0 < η then scStieltjes z else mscBoundary E
  let 𝒬 := cellAverage (M6.singletonGrid Λ)
  let Δ : ℂ := specGap z (conj z)
  let vS : ℂ := vStarPair m (conj m)
  relNorm (energyForm S (1 - s) ‖Δ‖)
      (centredC S (1 - s) Xs (transformT 𝒬 (1 - s) Δ vS vs) -
        centredC S (1 - s) (continuation S (s - sa) Xa) (transformT 𝒬 (1 - s) Δ vS va)) ≤
    ENNReal.ofReal (Cq * (M : ℝ) ^ (-0.516 : ℝ))

/-- At `η = 0`, the transfer of the continued data is defined. -/
def realUnitClause : Clause := fun _ _ S _ η _ s sa _ _ _ Xa =>
  η = 0 → IsUnit (1 + ((1 - s : ℝ) : ℂ) • (continuation S (s - sa) Xa * (1 - cplx S)))

/-- At `η = 0`, the difference of the real comparison matrices. -/
def realClause : Clause := fun M Λ S E η Cq s sa vs Xs va Xa =>
  let z : ℂ := ⟨E, η⟩
  let m : ℂ := if 0 < η then scStieltjes z else mscBoundary E
  let 𝒬 := cellAverage (M6.singletonGrid Λ)
  let vS : ℂ := vStarPair m (conj m)
  η = 0 →
    relNorm (energyForm S (1 - s) 0)
        (comparisonC (transformT 𝒬 (1 - s) 0 vS vs) (transfer S (1 - s) Xs) -
          comparisonC (transformT 𝒬 (1 - s) 0 vS va) (transfer S (1 - s) (continuation S (s - sa) Xa))) ≤
      ENNReal.ofReal (Cq * (M : ℝ) ^ (-0.516 : ℝ))

lemma bound_mono {M : ℕ} {Cq Cq' x : ℝ} (hCC : Cq ≤ Cq') (h : x ≤ Cq * (M : ℝ) ^ (-0.516 : ℝ)) :
    x ≤ Cq' * (M : ℝ) ^ (-0.516 : ℝ) :=
  h.trans (mul_le_mul_of_nonneg_right hCC (Real.rpow_nonneg (Nat.cast_nonneg M) _))

lemma ebound_mono {M : ℕ} {Cq Cq' : ℝ} {x : ℝ≥0∞} (hCC : Cq ≤ Cq') (h : x ≤ ENNReal.ofReal (Cq * (M : ℝ) ^ (-0.516 : ℝ))) :
    x ≤ ENNReal.ofReal (Cq' * (M : ℝ) ^ (-0.516 : ℝ)) :=
  h.trans (ENNReal.ofReal_le_ofReal (bound_mono hCC le_rfl))

lemma unitClause_mono : unitClause.Mono := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h
lemma traceClause_mono : traceClause.Mono := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hCC h => bound_mono hCC h
lemma matrixClause_mono : matrixClause.Mono := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hCC h => bound_mono hCC h
lemma centredClause_mono : centredClause.Mono := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hCC h => ebound_mono hCC h
lemma realUnitClause_mono : realUnitClause.Mono := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h
lemma realClause_mono : realClause.Mono := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hCC h h0 => ebound_mono hCC (h h0)

/-- **Assembly**: the statement from its six parts. -/
theorem stmt_of_parts (h₁ : Part unitClause) (h₂ : Part traceClause) (h₃ : Part matrixClause) (h₄ : Part centredClause)
    (h₅ : Part realUnitClause) (h₆ : Part realClause) : QD.M6Relative.Stmt := by
  have m₅₆ := realUnitClause_mono.and realClause_mono
  have m₄ := centredClause_mono.and m₅₆
  have m₃ := matrixClause_mono.and m₄
  have m₂ := traceClause_mono.and m₃
  have p := h₁.and (h₂.and (h₃.and (h₄.and (h₅.and h₆ realUnitClause_mono realClause_mono) centredClause_mono m₅₆)
    matrixClause_mono m₄) traceClause_mono m₃) unitClause_mono m₂
  rw [stmt_iff]
  refine Part.imp 3 (by norm_num) ?_ p
  rintro M Λ S E η Cq s sa vs Xs va Xa hCq ⟨hU, hT, hX, hC, hRU, hR⟩
  have hx : 0 ≤ Cq * (M : ℝ) ^ (-0.516 : ℝ) := mul_nonneg hCq.le (Real.rpow_nonneg (Nat.cast_nonneg M) _)
  refine ⟨hU, ?_, fun h0 => ⟨hRU h0, ebound_mono (by linarith) (hR h0)⟩⟩
  change distOpp _ _ _ _ _ _ _ _ _ ≤ _
  unfold distOpp
  have e : ENNReal.ofReal (3 * Cq * (M : ℝ) ^ (-0.516 : ℝ)) =
      ENNReal.ofReal (Cq * (M : ℝ) ^ (-0.516 : ℝ)) + ENNReal.ofReal (Cq * (M : ℝ) ^ (-0.516 : ℝ)) +
        ENNReal.ofReal (Cq * (M : ℝ) ^ (-0.516 : ℝ)) := by
    rw [← ENNReal.ofReal_add hx hx, ← ENNReal.ofReal_add (by positivity) hx]
    congr 1
    ring
  rw [e]
  exact add_le_add (add_le_add (ENNReal.ofReal_le_ofReal hT) (ENNReal.ofReal_le_ofReal hX)) hC

end QD.M6Relative
