module

public import QD.Proofs.Persist.SchattenGood
public import QD.Proofs.Persist.SchattenSteps
public import QD.Proofs.Persist.SchattenDouble

/-!
# Persistence: the Schatten test for the continuation over the doubling intervals

Proposition 8.11 (Step 5). On the `m`-th doubling interval `[d_m, e_m]`, for every box
`Λ' ∈ 𝒦(h_in 2^m)` and orientation, the window bound of `QD.Persist.schatten_max_window` (the hypothesis `hwin`, the window has
no correction for the continuation); on the complement of these events, `QD.Persist.schatten_steps` with
`QD.Persist.schatten_double` (the boxes of the next interval) gives the Schatten test with `3/4` on every box of the current
interval at every time up to `τ`. The normalized test of `schatten_steps`, `(N/𝖿h²)²`, is the maximum `Y = max(X_l, X_r)/ξ` of the
window, `ξ = γ_{|k|}² (𝖿h²)²` (`schatten_sq_ratio`); the damping ratio is `ξ(d_m)/ξ(t)`, at most `c_f` at the end of a complete
interval (the hypothesis `hρend`, from `QD.Persist.integral_dTime` and the rate).
-/

public section

open MeasureTheory
open scoped Matrix NNReal ENNReal

namespace QD.Persist

open QD.Lib.SchattenNorm

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The normalized Schatten test is the maximum of the two undisplaced sides divided by `ξ = γ² (𝖿h²)²`. -/
lemma schatten_sq_ratio {qpol : ℕ} (hq : 1 ≤ qpol) (S : Matrix Λ Λ ℝ) (g₀ : Λ → ℂ) {γ : ℕ → ℝ} {k : Fin 3 → ℕ}
    (hγ : γ (multiIndexAbs k) ≠ 0) {th ξ : ℝ} (hth : 0 < th) (hξ : ξ = γ (multiIndexAbs k) ^ 2 * th ^ 2)
    (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (Λ' : Finset (Fin 3 → ℤ)) :
    (max (schattenNorm (2 * qpol) (orbProjSet M Λ' * M4.weightedDisplaced S g₀ γ k G))
        (schattenNorm (2 * qpol) (M4.weightedDisplaced S g₀ γ k G * orbProjSet M Λ')) / th) ^ 2 =
      max (schattenNorm (2 * qpol) (sideL M Λ' false * M4.weightedDisplaced S g₀ (fun _ => 1) k G *
          sideR M Λ' false) ^ 2 / ξ)
        (schattenNorm (2 * qpol) (sideL M Λ' true * M4.weightedDisplaced S g₀ (fun _ => 1) k G *
          sideR M Λ' true) ^ 2 / ξ) := by
  have hp : (0 : ℝ) < 2 * qpol := by
    have : (1 : ℝ) ≤ qpol := by exact_mod_cast hq
    linarith
  simp only [sideL, sideR, Bool.false_eq_true, ↓reduceIte, mul_one, one_mul]
  rw [weightedDisplaced_norm, Matrix.mul_smul, Matrix.smul_mul, schattenNorm_smul hp, schattenNorm_smul hp, norm_inv,
    Complex.norm_real, Real.norm_eq_abs, ← mul_max_of_nonneg _ _ (inv_nonneg.2 (abs_nonneg _))]
  set a := schattenNorm (2 * qpol) (orbProjSet M Λ' * M4.weightedDisplaced S g₀ (fun _ => 1) k G)
  set b := schattenNorm (2 * qpol) (M4.weightedDisplaced S g₀ (fun _ => 1) k G * orbProjSet M Λ')
  have ha : 0 ≤ a := schattenNorm_nonneg _ _
  have hb : 0 ≤ b := schattenNorm_nonneg _ _
  have hξ0 : 0 < ξ := by rw [hξ]; positivity
  rw [max_div_div_right hξ0.le]
  have hmax : max (a ^ 2) (b ^ 2) = max a b ^ 2 := by
    rcases le_total a b with h | h
    · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ ha h 2)]
    · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ hb h 2)]
  rw [hmax, hξ, div_pow, mul_pow, inv_pow, sq_abs]
  field_simp

/-- **Step 5**: the Schatten test for the continuation on the boxes of each doubling interval. -/
theorem schatten_cont_good (hSI : QD.SchattenInequalities.Stmt) {n : ℕ} (hcube : IsCubeOfSide Λ n) (hn : 1 ≤ n)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {A : Set Ω} {τ : Ω → ℝ} {S : Matrix Λ Λ ℝ}
    {g₀ : Ω → Λ → ℂ} {G : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {qpol : ℕ} (hq : 1 ≤ qpol) {k : Fin 3 → ℕ}
    {ξ ff hf : ℝ → ℝ} {γ : ℝ → ℕ → ℝ} {cf o hIn : ℝ} (hIn0 : 0 < hIn) {mlast : ℕ} {dN eN : ℕ → ℝ≥0}
    {err : ℕ → ℝ≥0 → ℝ} {ε' : ℝ≥0∞} :
    let Bx : ℕ → Finset (Finset (Fin 3 → ℤ)) := fun m =>
      @Finset.filter _ (fun Λ' => M4.IsContinuationBox Λ n (hIn * 2 ^ m) Λ') (Classical.decPred _) Λ.powerset
    let X : Bool → Finset (Fin 3 → ℤ) → Bool → ℝ≥0 → Ω → ℝ := fun adj Λ' i t ω =>
      schattenNorm (2 * qpol) (sideL M Λ' i * M4.weightedDisplaced S (g₀ ω) (fun _ => 1) k
        (Matrix.of (Matrix.of.symm (if adj then (G t ω)ᴴ else G t ω))) * sideR M Λ' i) ^ 2
    let Y : Bool → Finset (Fin 3 → ℤ) → ℝ≥0 → Ω → ℝ := fun adj Λ' t ω =>
      max (X adj Λ' false t ω / ξ t) (X adj Λ' true t ω / ξ t)
    (∀ m ≤ mlast, dN m ≤ eN m) → (∀ m < mlast, eN m = dN (m + 1)) →
    (∀ m ≤ mlast, ∀ u : ℝ≥0, dN m ≤ u → u ≤ eN m → 0 < ξ u) →
    (∀ m ≤ mlast, ∀ u u' : ℝ≥0, dN m ≤ u → u ≤ u' → u' ≤ eN m → ξ u ≤ ξ u') →
    (∀ m ≤ mlast, ∀ u : ℝ≥0, dN m ≤ u → u ≤ eN m →
      ξ u = γ u (multiIndexAbs k) ^ 2 * (ff u * hf u ^ 2) ^ 2 ∧ 0 < ff u * hf u ^ 2) →
    (∀ m < mlast, ξ (dN m) / ξ (dN (m + 1)) ≤ cf) → 0 ≤ cf →
    16 ^ 6 * (2 * cf + o) ≤ 1 / 4 → 1 / 4 + cf + o ≤ 9 / 16 →
    (∀ m ≤ mlast, ∀ Λ' ∈ Bx m, ∀ adj : Bool, P (A ∩ {ω | ∃ t : ℝ≥0, dN m ≤ t ∧ t ≤ eN m ∧ (t : ℝ) ≤ τ ω ∧
        ξ (dN m) / ξ t * Y adj Λ' (dN m) ω + cf * (1 - ξ (dN m) / ξ t) + err m t < Y adj Λ' t ω}) ≤ ε') →
    (∀ ω, ∀ Λ' ∈ Bx 0, SchattenK (1 / 8) (ff (dN 0)) (hf (dN 0)) qpol S (g₀ ω) (γ (dN 0)) k (G (dN 0) ω) Λ') →
    (∀ ω, ∀ m ≤ mlast, ∀ t : ℝ≥0, dN m ≤ t → t ≤ eN m → (t : ℝ) ≤ τ ω → err m t ≤ o) →
    P (A ∩ {ω | ∃ m ≤ mlast, ∃ t : ℝ≥0, dN m ≤ t ∧ t ≤ eN m ∧ (t : ℝ) ≤ τ ω ∧
        ∃ Λ' ∈ Bx m, ¬ SchattenK (3 / 4) (ff t) (hf t) qpol S (g₀ ω) (γ t) k (G t ω) Λ'}) ≤
      (∑ m ∈ Finset.range (mlast + 1), 2 * (Bx m).card : ℕ) * ε' := by
  intro Bx X Y hde hed hξ0 hξ hξγ hρend hcf0 hc1 hc2 hwin hstart hint
  classical
  let I : Finset (Σ _ : ℕ, Finset (Fin 3 → ℤ) × Bool) :=
    (Finset.range (mlast + 1)).sigma fun m => Bx m ×ˢ (Finset.univ : Finset Bool)
  let Eb : (Σ _ : ℕ, Finset (Fin 3 → ℤ) × Bool) → Set Ω := fun i => {ω | ∃ t : ℝ≥0, dN i.1 ≤ t ∧ t ≤ eN i.1 ∧
      (t : ℝ) ≤ τ ω ∧ ξ (dN i.1) / ξ t * Y i.2.2 i.2.1 (dN i.1) ω + cf * (1 - ξ (dN i.1) / ξ t) + err i.1 t <
        Y i.2.2 i.2.1 t ω}
  have hmemI : ∀ m ≤ mlast, ∀ Λ' ∈ Bx m, ∀ adj : Bool, (⟨m, (Λ', adj)⟩ : Σ _ : ℕ, Finset (Fin 3 → ℤ) × Bool) ∈ I :=
    fun m hm Λ' hΛ' adj => Finset.mem_sigma.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hm),
      Finset.mem_product.2 ⟨hΛ', Finset.mem_univ _⟩⟩
  have hE : ∀ i ∈ I, P (A ∩ Eb i) ≤ ε' := by
    rintro ⟨m, Λ', adj⟩ hi
    obtain ⟨hm, hΛ'⟩ := Finset.mem_sigma.1 hi
    exact hwin m (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)) Λ' (Finset.mem_product.1 hΛ').1 adj
  have hsub : A ∩ {ω | ∃ m ≤ mlast, ∃ t : ℝ≥0, dN m ≤ t ∧ t ≤ eN m ∧ (t : ℝ) ≤ τ ω ∧
      ∃ Λ' ∈ Bx m, ¬ SchattenK (3 / 4) (ff t) (hf t) qpol S (g₀ ω) (γ t) k (G t ω) Λ'} ⊆ ⋃ i ∈ I, A ∩ Eb i := by
    rintro ω ⟨hωA, m₀, hm₀, t₀, ht₀1, ht₀2, ht₀3, Λ₀, hΛ₀, hbad⟩
    by_contra hnot
    simp only [Set.mem_iUnion, not_exists] at hnot
    have hgood : ∀ i ∈ I, ω ∉ Eb i := fun i hi hω => hnot i hi ⟨hωA, hω⟩
    apply hbad
    have hp : (1 : ℝ) ≤ 2 * qpol := by
      have : (1 : ℝ) ≤ qpol := by exact_mod_cast hq
      linarith
    let thf : ℝ → ℝ := fun t => if 0 < ff t * hf t ^ 2 then ff t * hf t ^ 2 else 1
    have hthf : ∀ t, 0 < thf t := fun t => by
      simp only [thf]
      split_ifs with h
      · exact h
      · exact one_pos
    have hthf_eq : ∀ m ≤ mlast, ∀ u : ℝ≥0, dN m ≤ u → u ≤ eN m → thf u = ff u * hf u ^ 2 := fun m hm u h1 h2 => by
      simp only [thf, (hξγ m hm u h1 h2).2, ↓reduceIte]
    have hγne : ∀ m ≤ mlast, ∀ u : ℝ≥0, dN m ≤ u → u ≤ eN m → γ u (multiIndexAbs k) ≠ 0 := by
      intro m hm u h1 h2 h
      have := hξ0 m hm u h1 h2
      rw [(hξγ m hm u h1 h2).1, h] at this
      simp at this
    have hsteps : ∀ adj : Bool, ∀ m ≤ mlast, ∀ t : ℝ, (dN m : ℝ) ≤ t → t ≤ eN m → t ≤ τ ω →
        ∀ Λ' ∈ {Λ' | M4.IsContinuationBox Λ n (hIn * 2 ^ m) Λ'},
        max (schattenNorm (2 * qpol) (orbProjSet M Λ' * M4.weightedDisplaced S (g₀ ω) (γ t) k
            (if adj then (G t.toNNReal ω)ᴴ else G t.toNNReal ω)))
          (schattenNorm (2 * qpol) (M4.weightedDisplaced S (g₀ ω) (γ t) k
            (if adj then (G t.toNNReal ω)ᴴ else G t.toNNReal ω) * orbProjSet M Λ')) ≤ 3 / 4 * thf t := by
      intro adj
      refine schatten_steps (K := fun h₀ => {Λ' | M4.IsContinuationBox Λ n h₀ Λ'}) (hIn := hIn)
        (d := fun m => (dN m : ℝ)) (e := fun m => (eN m : ℝ))
        (ρ := fun m t => max 0 (min 1 (ξ (dN m) / ξ t))) (cf := cf) (o := o) (τ := τ ω)
        (fun t Λ' => le_max_of_le_left (schattenNorm_nonneg _ _)) hthf
        (fun m hm => NNReal.coe_le_coe.2 (hde m hm)) (fun m hm => congrArg _ (hed m hm)) ?_ ?_
        (fun m _ t => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩)
        (fun m hm => max_le hcf0 ((min_le_right _ _).trans (hρend m hm))) ?_ hc1 hc2
      · -- the start
        intro _ Λ' hΛ'
        have hd0 : dN 0 ≤ eN 0 := hde 0 (Nat.zero_le _)
        have hB : Λ' ∈ Bx 0 := Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hΛ'.1, by simpa using hΛ'⟩
        have h0 := hstart ω Λ' hB (if adj then (G (dN 0) ω)ᴴ else G (dN 0) ω) (by cases adj <;> simp)
        unfold M4.SchattenTest at h0
        simp only [Real.toNNReal_coe]
        rw [hthf_eq 0 (Nat.zero_le _) (dN 0) le_rfl hd0]
        have hpos := (hξγ 0 (Nat.zero_le _) (dN 0) le_rfl hd0).2
        linarith
      · -- the boxes of the next interval
        intro m hm Yb hY Λ'' hΛ''
        have e1 : ((dN (m + 1) : ℝ)).toNNReal = dN (m + 1) := Real.toNNReal_coe
        simp only [e1] at hY ⊢
        have h2 : hIn * 2 ^ (m + 1) = 2 * (hIn * 2 ^ m) := by ring
        rw [Set.mem_ofPred_eq, h2] at hΛ''
        exact schatten_double hSI hcube hn (by positivity) hp _ (fun Λ' hΛ' => hY Λ' hΛ') hΛ''
      · -- the comparison on each interval
        intro m hm Λ' hΛ' t h1 h2 h3
        have ht0 : 0 ≤ t := (NNReal.coe_nonneg _).trans h1
        obtain ⟨t', rfl⟩ : ∃ t' : ℝ≥0, (t' : ℝ) = t := ⟨t.toNNReal, Real.coe_toNNReal _ ht0⟩
        have h1' : dN m ≤ t' := NNReal.coe_le_coe.1 h1
        have h2' : t' ≤ eN m := NNReal.coe_le_coe.1 h2
        have hdm : dN m ≤ eN m := hde m hm
        have hB : Λ' ∈ Bx m := Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hΛ'.1, hΛ'⟩
        have hng := hgood _ (hmemI m hm Λ' hB adj)
        simp only [Eb, Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hng
        have hYt := hng t' h1' h2' h3
        have hI := hint ω m hm t' h1' h2' h3
        have hξd := hξ0 m hm (dN m) le_rfl hdm
        have hξt := hξ0 m hm t' h1' h2'
        have hρ1 : ξ (dN m) / ξ t' ≤ 1 := (div_le_one hξt).2 (hξ m hm (dN m) t' le_rfl h1' h2')
        have hρ0 : 0 ≤ ξ (dN m) / ξ t' := (div_pos hξd hξt).le
        have hρ : max 0 (min 1 (ξ (dN m) / ξ t')) = ξ (dN m) / ξ t' := by
          rw [min_eq_right hρ1, max_eq_right hρ0]
        simp only [Real.toNNReal_coe]
        rw [hρ, hthf_eq m hm t' h1' h2', hthf_eq m hm (dN m) le_rfl hdm,
          schatten_sq_ratio hq S (g₀ ω) (hγne m hm t' h1' h2') (hξγ m hm t' h1' h2').2 (hξγ m hm t' h1' h2').1,
          schatten_sq_ratio hq S (g₀ ω) (hγne m hm (dN m) le_rfl hdm) (hξγ m hm (dN m) le_rfl hdm).2
            (hξγ m hm (dN m) le_rfl hdm).1]
        simp only [Y, X, Equiv.apply_symm_apply] at hYt
        have hcf1 : cf * (1 - ξ (dN m) / ξ t') ≤ cf := by nlinarith
        linarith
    -- the conclusion at `(m₀, t₀, Λ₀)`
    have hd : dN m₀ ≤ eN m₀ := hde m₀ hm₀
    have hΛ₀' : Λ₀ ∈ {Λ' | M4.IsContinuationBox Λ n (hIn * 2 ^ m₀) Λ'} := (Finset.mem_filter.1 hΛ₀).2
    have key : ∀ adj : Bool, M4.SchattenTest (3 / 4) (ff t₀) (hf t₀) qpol
        (M4.weightedDisplaced S (g₀ ω) (γ t₀) k (if adj then (G t₀ ω)ᴴ else G t₀ ω)) Λ₀ := by
      intro adj
      have h := hsteps adj m₀ hm₀ t₀ (NNReal.coe_le_coe.2 ht₀1) (NNReal.coe_le_coe.2 ht₀2) ht₀3 Λ₀ hΛ₀'
      simp only [Real.toNNReal_coe] at h
      rw [hthf_eq m₀ hm₀ t₀ ht₀1 ht₀2] at h
      exact h
    intro G' hG'
    rcases hG' with rfl | hG'
    · exact key false
    · rw [Set.mem_singleton_iff] at hG'
      subst hG'
      exact key true
  have hcard : I.card = ∑ m ∈ Finset.range (mlast + 1), 2 * (Bx m).card := by
    simp only [I, Finset.card_sigma, Finset.card_product, Finset.card_univ, Fintype.card_bool]
    exact Finset.sum_congr rfl fun m _ => mul_comm _ _
  calc P (A ∩ _) ≤ P (⋃ i ∈ I, A ∩ Eb i) := measure_mono hsub
    _ ≤ ∑ i ∈ I, P (A ∩ Eb i) := measure_biUnion_finset_le I _
    _ ≤ ∑ _i ∈ I, ε' := Finset.sum_le_sum hE
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hcard]

end QD.Persist
