module

public import QD.Proofs.Persist.SchattenMax
public import QD.Lib.SchattenNorm

/-!
# Persistence: the Schatten test on one box up to the exit

Proposition 8.11 (Step 4: "With jumps the Schatten test is global, and (8.32) gives
`Y_{s'} ≤ 1/64 + 1/16 + o(1) + 1/8 ≤ 1/4`, so its norm is at most half its threshold"). The normalized Schatten test of the pair
`(γ, k)` on a box `Λ'` is `max(‖P_{Λ'}Φ_k‖, ‖Φ_k P_{Λ'}‖)² / (𝖿h²)²`, which is `Y = max(X_l, X_r)/ξ` with the undisplaced
normalization `X = ‖P_l Φ_1 P_r‖²` and `ξ = γ_{|k|}² (𝖿h²)²` (`schattenTest_iff`). Given the window bound of
`QD.Persist.schatten_max_window` for both orientations (the hypothesis `hwin`), on the complement of the two events the
start `Y ≤ 1/64`, `c_f ≤ 1/8`, the jumps `≤ 1/8` and the error terms `≤ 1/8` give `Y ≤ 3/8 ≤ (3/4)²`.
-/

public section

open MeasureTheory
open scoped Matrix NNReal ENNReal

namespace QD.Persist

open QD.Lib.SchattenNorm

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The Schatten part of the tests for the pair `(γ, k)` on the box `Λ'`, right sides multiplied by `θ`. -/
@[expose] def SchattenK (θ f hh : ℝ) (qpol : ℕ) (S : Matrix Λ Λ ℝ) (g₀ : Λ → ℂ) (γ : ℕ → ℝ) (k : Fin 3 → ℕ)
    (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (Λ' : Finset (Fin 3 → ℤ)) : Prop :=
  ∀ G' ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)),
    M4.SchattenTest θ f hh qpol (M4.weightedDisplaced S g₀ γ k G') Λ'

/-- The left factor of the two sides: `P_{Λ'}` on the left side (`false`), `1` on the right side (`true`). -/
@[expose] noncomputable def sideL (M : ℕ) (Λ' : Finset (Fin 3 → ℤ)) : Bool → Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  fun i => if i then 1 else orbProjSet M Λ'

/-- The right factor of the two sides. -/
@[expose] noncomputable def sideR (M : ℕ) (Λ' : Finset (Fin 3 → ℤ)) : Bool → Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  fun i => if i then orbProjSet M Λ' else 1

lemma weightedDisplaced_norm (S : Matrix Λ Λ ℝ) (g₀ : Λ → ℂ) (γ : ℕ → ℝ) (k : Fin 3 → ℕ)
    (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    M4.weightedDisplaced S g₀ γ k G = ((γ (multiIndexAbs k))⁻¹ : ℂ) • M4.weightedDisplaced S g₀ (fun _ => 1) k G := by
  unfold M4.weightedDisplaced orbDisplaceNorm
  simp

/-- **The Schatten test through the undisplaced normalization.** -/
lemma schattenTest_iff {θ f hh : ℝ} (hθ : 0 ≤ θ) (hfh : 0 ≤ f * hh ^ 2) {qpol : ℕ} (hq : 1 ≤ qpol)
    (S : Matrix Λ Λ ℝ) (g₀ : Λ → ℂ) {γ : ℕ → ℝ} {k : Fin 3 → ℕ} (hγ : γ (multiIndexAbs k) ≠ 0)
    (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (Λ' : Finset (Fin 3 → ℤ)) :
    M4.SchattenTest θ f hh qpol (M4.weightedDisplaced S g₀ γ k G) Λ' ↔
      max (schattenNorm (2 * qpol) (sideL M Λ' false * M4.weightedDisplaced S g₀ (fun _ => 1) k G *
          sideR M Λ' false) ^ 2)
        (schattenNorm (2 * qpol) (sideL M Λ' true * M4.weightedDisplaced S g₀ (fun _ => 1) k G * sideR M Λ' true) ^ 2) ≤
        θ ^ 2 * (γ (multiIndexAbs k) ^ 2 * (f * hh ^ 2) ^ 2) := by
  have hp : (0 : ℝ) < 2 * qpol := by
    have : (1 : ℝ) ≤ qpol := by exact_mod_cast hq
    linarith
  unfold M4.SchattenTest
  simp only [sideL, sideR, Bool.false_eq_true, ↓reduceIte, mul_one, one_mul]
  rw [weightedDisplaced_norm, Matrix.mul_smul, Matrix.smul_mul, schattenNorm_smul hp, schattenNorm_smul hp, norm_inv,
    Complex.norm_real, Real.norm_eq_abs, ← mul_max_of_nonneg _ _ (inv_nonneg.2 (abs_nonneg _)),
    inv_mul_le_iff₀ (abs_pos.2 hγ)]
  set a := schattenNorm (2 * qpol) (orbProjSet M Λ' * M4.weightedDisplaced S g₀ (fun _ => 1) k G)
  set b := schattenNorm (2 * qpol) (M4.weightedDisplaced S g₀ (fun _ => 1) k G * orbProjSet M Λ')
  have ha : 0 ≤ a := schattenNorm_nonneg _ _
  have hb : 0 ≤ b := schattenNorm_nonneg _ _
  have hmax : max (a ^ 2) (b ^ 2) = max a b ^ 2 := by
    rcases le_total a b with h | h
    · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ ha h 2)]
    · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ hb h 2)]
  have hR : θ ^ 2 * (γ (multiIndexAbs k) ^ 2 * (f * hh ^ 2) ^ 2) = (|γ (multiIndexAbs k)| * (θ * (f * hh ^ 2))) ^ 2 := by
    rw [mul_pow (|γ (multiIndexAbs k)|), sq_abs]
    ring
  rw [hmax, hR]
  exact (pow_le_pow_iff_left₀ (le_max_of_le_left ha) (by positivity) two_ne_zero).symm

/-- **The Schatten test on one box persists**, given the window bounds for both orientations. -/
theorem schatten_good {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {A : Set Ω} {τ : Ω → ℝ} {sIn w : ℝ≥0}
    (hw : sIn < w) {S : Matrix Λ Λ ℝ} {g₀ : Ω → Λ → ℂ} {G Gpre : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {qpol : ℕ} (hq : 1 ≤ qpol) {k : Fin 3 → ℕ} {Λ' : Finset (Fin 3 → ℤ)} {ξ ff hf : ℝ → ℝ} {γ : ℝ → ℕ → ℝ} {cf : ℝ}
    {Tw : Finset ℝ≥0} {err : ℝ≥0 → ℝ} {ε' : ℝ≥0∞} (Q : ℝ≥0 → Prop) :
    let X : Bool → Bool → ℝ≥0 → Ω → ℝ := fun adj i t ω =>
      schattenNorm (2 * qpol) (sideL M Λ' i * M4.weightedDisplaced S (g₀ ω) (fun _ => 1) k
        (Matrix.of (Matrix.of.symm (if adj then (G t ω)ᴴ else G t ω))) * sideR M Λ' i) ^ 2
    let Xp : Bool → Bool → ℝ≥0 → Ω → ℝ := fun adj i t ω =>
      schattenNorm (2 * qpol) (sideL M Λ' i * M4.weightedDisplaced S (g₀ ω) (fun _ => 1) k
        (Matrix.of (Matrix.of.symm (if adj then (Gpre t ω)ᴴ else Gpre t ω))) * sideR M Λ' i) ^ 2
    let Y : Bool → ℝ≥0 → Ω → ℝ := fun adj t ω => max (X adj false t ω / ξ t) (X adj true t ω / ξ t)
    let Ypre : Bool → ℝ≥0 → Ω → ℝ := fun adj t ω => max (Xp adj false t ω / ξ t) (Xp adj true t ω / ξ t)
    (∀ u : ℝ≥0, sIn ≤ u → u ≤ w → 0 < ξ u) → (∀ u u' : ℝ≥0, sIn ≤ u → u ≤ u' → u' ≤ w → ξ u ≤ ξ u') →
    (∀ u : ℝ≥0, sIn ≤ u → u ≤ w → ξ u = γ u (multiIndexAbs k) ^ 2 * (ff u * hf u ^ 2) ^ 2 ∧ 0 ≤ ff u * hf u ^ 2) →
    0 ≤ cf → cf ≤ 1 / 8 →
    (∀ adj : Bool, P (A ∩ {ω | ∃ t : ℝ≥0, sIn ≤ t ∧ t ≤ w ∧ (t : ℝ) ≤ τ ω ∧
        ξ sIn / ξ t * Y adj sIn ω + cf * (1 - ξ sIn / ξ t) +
          (err t + ∑ u ∈ Tw with u ≤ t, |Y adj u ω - Ypre adj u ω|) < Y adj t ω}) ≤ ε') →
    (∀ ω, SchattenK (1 / 8) (ff sIn) (hf sIn) qpol S (g₀ ω) (γ sIn) k (G sIn ω) Λ') →
    (∀ ω (t : ℝ≥0), sIn < t → (t : ℝ) ≤ τ ω → t ≤ w → Q t → ∀ adj : Bool,
      ∑ u ∈ Tw with u ≤ t, |Y adj u ω - Ypre adj u ω| ≤ 1 / 8) →
    (∀ ω (t : ℝ≥0), sIn < t → (t : ℝ) ≤ τ ω → t ≤ w → Q t → err t ≤ 1 / 8) →
    P (A ∩ {ω | ∃ t : ℝ≥0, sIn < t ∧ (t : ℝ) ≤ τ ω ∧ t ≤ w ∧ Q t ∧
        ¬ SchattenK (3 / 4) (ff t) (hf t) qpol S (g₀ ω) (γ t) k (G t ω) Λ'}) ≤ 2 * ε' := by
  intro X Xp Y Ypre hξ0 hξ hξγ hcf0 hcf hwin hstart hjump hint
  let Eb : Bool → Set Ω := fun adj => {ω | ∃ t : ℝ≥0, sIn ≤ t ∧ t ≤ w ∧ (t : ℝ) ≤ τ ω ∧
        ξ sIn / ξ t * Y adj sIn ω + cf * (1 - ξ sIn / ξ t) +
          (err t + ∑ u ∈ Tw with u ≤ t, |Y adj u ω - Ypre adj u ω|) < Y adj t ω}
  have hsub : A ∩ {ω | ∃ t : ℝ≥0, sIn < t ∧ (t : ℝ) ≤ τ ω ∧ t ≤ w ∧ Q t ∧
      ¬ SchattenK (3 / 4) (ff t) (hf t) qpol S (g₀ ω) (γ t) k (G t ω) Λ'} ⊆ (A ∩ Eb false) ∪ (A ∩ Eb true) := by
    rintro ω ⟨hωA, t, ht1, ht2, htw, hQ, hbad⟩
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    apply hbad
    have hξs : 0 < ξ sIn := hξ0 sIn le_rfl hw.le
    have hξt : 0 < ξ t := hξ0 t ht1.le htw
    have hρ1 : ξ sIn / ξ t ≤ 1 := (div_le_one hξt).2 (hξ sIn t le_rfl ht1.le htw)
    have hρ0 : 0 ≤ ξ sIn / ξ t := (div_pos hξs hξt).le
    obtain ⟨hξγs, hfhs⟩ := hξγ sIn le_rfl hw.le
    obtain ⟨hξγt, hfht⟩ := hξγ t ht1.le htw
    have hγs : γ sIn (multiIndexAbs k) ≠ 0 := by
      rintro h
      rw [h] at hξγs
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at hξγs
      exact hξs.ne' hξγs
    have hγt : γ t (multiIndexAbs k) ≠ 0 := by
      rintro h
      rw [h] at hξγt
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at hξγt
      exact hξt.ne' hξγt
    have key : ∀ adj : Bool, M4.SchattenTest (3 / 4) (ff t) (hf t) qpol
        (M4.weightedDisplaced S (g₀ ω) (γ t) k (if adj then (G t ω)ᴴ else G t ω)) Λ' := by
      intro adj
      have hng : ω ∉ Eb adj := fun h => by cases adj <;> simp_all
      simp only [Eb, Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hng
      have hYt := hng t ht1.le htw ht2
      have hY0 : Y adj sIn ω ≤ 1 / 64 := by
        have h0 := (schattenTest_iff (by norm_num) hfhs hq S (g₀ ω) hγs _ Λ').1
          (hstart ω (if adj then (G sIn ω)ᴴ else G sIn ω) (by cases adj <;> simp))
        simp only [Y, X, Equiv.apply_symm_apply]
        rw [max_div_div_right hξs.le, div_le_iff₀ hξs, hξγs]
        linarith
      have hJ := hjump ω t ht1 ht2 htw hQ adj
      have hI := hint ω t ht1 ht2 htw hQ
      have hYt' : Y adj t ω ≤ 3 / 8 := by
        have h1 : ξ sIn / ξ t * Y adj sIn ω ≤ ξ sIn / ξ t * (1 / 64) := mul_le_mul_of_nonneg_left hY0 hρ0
        have h2 : cf * (1 - ξ sIn / ξ t) ≤ 1 / 8 * (1 - ξ sIn / ξ t) :=
          mul_le_mul_of_nonneg_right hcf (by linarith)
        nlinarith
      simp only [Y, X, Equiv.apply_symm_apply] at hYt'
      rw [max_div_div_right hξt.le, div_le_iff₀ hξt, hξγt] at hYt'
      refine (schattenTest_iff (by norm_num) hfht hq S (g₀ ω) hγt _ Λ').2 ?_
      have hpos : 0 ≤ γ t (multiIndexAbs k) ^ 2 * (ff t * hf t ^ 2) ^ 2 := by positivity
      nlinarith
    intro G' hG'
    rcases hG' with rfl | hG'
    · exact key false
    · rw [Set.mem_singleton_iff] at hG'
      subst hG'
      exact key true
  calc P (A ∩ _) ≤ P ((A ∩ Eb false) ∪ (A ∩ Eb true)) := measure_mono hsub
    _ ≤ P (A ∩ Eb false) + P (A ∩ Eb true) := measure_union_le _ _
    _ ≤ ε' + ε' := add_le_add (hwin false) (hwin true)
    _ = 2 * ε' := (two_mul ε').symm

end QD.Persist
