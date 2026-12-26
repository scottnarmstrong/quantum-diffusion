module

public import QD.Statements.P1.Coefficients
public import QD.Lib.AhomExistence
public import QD.Lib.QuadOpNorm

/-!
# Library: the diffusion matrix `𝒟_M = (2v_*/ρ_M) a_M` of Theorems 2–3

§4.1 (proof of the assertions on `𝒟_M`), with `a_M, ρ_M` from Proposition 3.6
(`QD.Coefficients.Stmt`, taken as a hypothesis) and `𝒟_M` as in (3.4), §3.5.

* `exists_diffusionMatrix`: for an admissible law and a compact `[a, b] ⊂ (-2, 2)` there are `M₀, C` such that for every
  `M ≥ M₀` one deterministic `D` is symmetric, Hölder continuous, between `C⁻¹ Id` and `C Id`, within `C M^{-1/3}` of
  `√(4 - E²) ā` on `[a, b]`, and is the diffusion matrix (`QD.IsDiffusionMatrix`) on `[a, b]` of every probability space
  carrying `(c, H)` and every family of Borel calculi. Used by Theorem 2/Theorem 3 (`QD.RandomLocal.proof`) and by Theorem 1
  (to make `𝒟_M` scalar through `QD.DMScalarClaim.Stmt`).
* Helpers: `vStarReal_eq`, matrix-norm and Hölder arithmetic.
-/

@[expose] public section

open MeasureTheory Filter Topology Matrix UnboundedSpectral

namespace QD.Lib.RandomLocalCore

/-- `v_*(E) = √(4 - E²)/2`. -/
theorem vStarReal_eq (E : ℝ) : vStarReal E = Real.sqrt (4 - E ^ 2) / 2 := by
  simp [vStarReal, mscBoundary]
  ring

section Norms

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem matOpNorm_add_le_re (A B : Matrix n n ℝ) : matOpNorm (A + B) ≤ matOpNorm A + matOpNorm B := by
  unfold matOpNorm
  rw [map_add]
  exact norm_add_le _ _

theorem matOpNorm_smul_re (c : ℝ) (A : Matrix n n ℝ) : matOpNorm (c • A) = |c| * matOpNorm A := by
  unfold matOpNorm
  rw [map_smul, norm_smul, Real.norm_eq_abs]

theorem matOpNorm_nonneg_re (A : Matrix n n ℝ) : 0 ≤ matOpNorm A := norm_nonneg _

omit [DecidableEq n] in
/-- The quadratic form of `k • A`. -/
theorem quad_smul (k : ℝ) (A : Matrix n n ℝ) (ξ : n → ℝ) :
    dotProduct ξ ((k • A) *ᵥ ξ) = k * dotProduct ξ (A *ᵥ ξ) := by
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- A form close to one bounded below is bounded below. -/
theorem quad_ge_of_close (A B : Matrix n n ℝ) (ξ : n → ℝ) :
    dotProduct ξ (B *ᵥ ξ) - matOpNorm (A - B) * dotProduct ξ ξ ≤ dotProduct ξ (A *ᵥ ξ) := by
  have h := QD.Lib.QuadOpNorm.abs_dotProduct_mulVec_le_matOpNorm (A - B) ξ
  rw [sub_mulVec, dotProduct_sub] at h
  linarith [neg_abs_le (dotProduct ξ (A *ᵥ ξ) - dotProduct ξ (B *ᵥ ξ))]

end Norms

section Holder

/-- On `[a, b] ⊂ (-2, 2)`, `4 - E² ≥ min (4 - a²) (4 - b²)`. -/
theorem min_le_four_sub_sq {a b E : ℝ} (hE : E ∈ Set.Icc a b) : min (4 - a ^ 2) (4 - b ^ 2) ≤ 4 - E ^ 2 := by
  rcases le_total 0 E with h | h
  · exact (min_le_right _ _).trans (by nlinarith [hE.2])
  · exact (min_le_left _ _).trans (by nlinarith [hE.1])

theorem min_four_sub_sq_pos {a b : ℝ} (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) : 0 < min (4 - a ^ 2) (4 - b ^ 2) :=
  lt_min (by nlinarith) (by nlinarith)

/-- `√` is Lipschitz above a positive level. -/
theorem abs_sqrt_sub_le {m x y : ℝ} (hm : 0 < m) (hx : m ≤ x) (hy : m ≤ y) :
    |Real.sqrt x - Real.sqrt y| ≤ |x - y| / Real.sqrt m := by
  have hsx : Real.sqrt m ≤ Real.sqrt x := Real.sqrt_le_sqrt hx
  have hm' : 0 < Real.sqrt m := Real.sqrt_pos.2 hm
  have hpos : 0 < Real.sqrt x + Real.sqrt y := by linarith [Real.sqrt_nonneg y]
  have e : (Real.sqrt x - Real.sqrt y) * (Real.sqrt x + Real.sqrt y) = x - y := by
    rw [show (Real.sqrt x - Real.sqrt y) * (Real.sqrt x + Real.sqrt y) = Real.sqrt x ^ 2 - Real.sqrt y ^ 2 by ring,
      Real.sq_sqrt (hm.le.trans hx), Real.sq_sqrt (hm.le.trans hy)]
  rw [le_div_iff₀ hm', ← e, abs_mul, abs_of_pos hpos]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg y]) (abs_nonneg _)

/-- A Hölder exponent can be lowered on a bounded set. -/
theorem rpow_le_rpow_mul {x L α β : ℝ} (hx : 0 ≤ x) (hxL : x ≤ L) (hL : 1 ≤ L) (hβ : 0 < β) (hβα : β ≤ α)
    (hα : α ≤ 1) : x ^ α ≤ L * x ^ β := by
  have hL0 : 0 < L := one_pos.trans_le hL
  have h1 : (x / L) ^ α ≤ (x / L) ^ β :=
    Real.rpow_le_rpow_of_exponent_ge' (div_nonneg hx hL0.le) ((div_le_one hL0).2 hxL) hβ.le hβα
  rw [Real.div_rpow hx hL0.le, Real.div_rpow hx hL0.le, div_le_iff₀ (Real.rpow_pos_of_pos hL0 α)] at h1
  have h2 : 1 ≤ L ^ β := Real.one_le_rpow hL hβ.le
  have h3 : L ^ α ≤ L := by
    simpa using Real.rpow_le_rpow_of_exponent_le hL hα
  have h4 : 0 ≤ x ^ β := Real.rpow_nonneg hx β
  calc x ^ α ≤ x ^ β / L ^ β * L ^ α := h1
    _ ≤ x ^ β * L := by
        gcongr
        exact div_le_self h4 h2
    _ = L * x ^ β := mul_comm _ _

/-- Two Hölder bounds with exponents in `(0, 1]` give one, on a set of diameter at most `L ≥ 1`. -/
theorem holder_combine {I : Set ℝ} {L : ℝ} (hL : 1 ≤ L) (hI : ∀ s ∈ I, ∀ t ∈ I, |s - t| ≤ L) {α₁ α₂ K₁ K₂ : ℝ}
    (h₁ : 0 < α₁) (h₁' : α₁ ≤ 1) (h₂ : 0 < α₂) (h₂' : α₂ ≤ 1) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) {F : ℝ → ℝ → ℝ}
    (hF : ∀ s ∈ I, ∀ t ∈ I, F s t ≤ K₁ * |s - t| ^ α₁ + K₂ * |s - t| ^ α₂) :
    ∃ C α : ℝ, 0 < α ∧ α ≤ 1 ∧ ∀ s ∈ I, ∀ t ∈ I, F s t ≤ C * |s - t| ^ α := by
  refine ⟨(K₁ + K₂) * L, min α₁ α₂, lt_min h₁ h₂, (min_le_left _ _).trans h₁', fun s hs t ht => ?_⟩
  have e₁ := rpow_le_rpow_mul (abs_nonneg (s - t)) (hI s hs t ht) hL (lt_min h₁ h₂) (min_le_left _ _) h₁'
  have e₂ := rpow_le_rpow_mul (abs_nonneg (s - t)) (hI s hs t ht) hL (lt_min h₁ h₂) (min_le_right _ _) h₂'
  calc F s t ≤ K₁ * |s - t| ^ α₁ + K₂ * |s - t| ^ α₂ := hF s hs t ht
    _ ≤ K₁ * (L * |s - t| ^ min α₁ α₂) + K₂ * (L * |s - t| ^ min α₁ α₂) := by gcongr
    _ = (K₁ + K₂) * L * |s - t| ^ min α₁ α₂ := by ring

/-- A product of a bounded Hölder scalar and a bounded Hölder matrix is Hölder. -/
theorem holder_smul {I : Set ℝ} {L : ℝ} (hL : 1 ≤ L) (hI : ∀ s ∈ I, ∀ t ∈ I, |s - t| ≤ L) {g : ℝ → ℝ}
    {A : ℝ → Matrix (Fin 3) (Fin 3) ℝ} (hg : IsHolderRealOn g I) (hA : IsHolderMatOn A I) {Kg KA : ℝ}
    (hKg : ∀ s ∈ I, |g s| ≤ Kg) (hKA : ∀ s ∈ I, matOpNorm (A s) ≤ KA) :
    IsHolderMatOn (fun s => g s • A s) I := by
  obtain ⟨Cg, αg, hαg, hαg', hCg⟩ := hg
  obtain ⟨CA, αA, hαA, hαA', hCA⟩ := hA
  refine holder_combine hL hI hαg hαg' hαA hαA' (mul_nonneg (abs_nonneg Cg) (abs_nonneg KA))
    (mul_nonneg (abs_nonneg Kg) (abs_nonneg CA)) fun s hs t ht => ?_
  have e : g s • A s - g t • A t = (g s - g t) • A s + g t • (A s - A t) := by module
  have h1 : |g s - g t| ≤ |Cg| * |s - t| ^ αg :=
    (hCg s hs t ht).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (abs_nonneg _) _))
  have h2 : matOpNorm (A s - A t) ≤ |CA| * |s - t| ^ αA :=
    (hCA s hs t ht).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (abs_nonneg _) _))
  have h3 : matOpNorm (A s) ≤ |KA| := (hKA s hs).trans (le_abs_self _)
  have h4 : |g t| ≤ |Kg| := (hKg t ht).trans (le_abs_self _)
  have hp := Real.rpow_nonneg (abs_nonneg (s - t)) αg
  have hq := Real.rpow_nonneg (abs_nonneg (s - t)) αA
  calc matOpNorm (g s • A s - g t • A t)
      ≤ |g s - g t| * matOpNorm (A s) + |g t| * matOpNorm (A s - A t) := by
        rw [e, ← matOpNorm_smul_re, ← matOpNorm_smul_re]
        exact matOpNorm_add_le_re _ _
    _ ≤ (|Cg| * |s - t| ^ αg) * |KA| + |Kg| * (|CA| * |s - t| ^ αA) := by
        gcongr
        all_goals exact matOpNorm_nonneg_re _
    _ = |Cg| * |KA| * |s - t| ^ αg + |Kg| * |CA| * |s - t| ^ αA := by ring

/-- A quotient of a bounded Hölder function by a Hölder function `≥ ½` is Hölder. -/
theorem holder_div {I : Set ℝ} {L : ℝ} (hL : 1 ≤ L) (hI : ∀ s ∈ I, ∀ t ∈ I, |s - t| ≤ L) {v ρ : ℝ → ℝ}
    (hv : IsHolderRealOn v I) (hρ : IsHolderRealOn ρ I) {Kv : ℝ} (hKv : ∀ s ∈ I, |v s| ≤ Kv)
    (hρ₁ : ∀ s ∈ I, 1 / 2 ≤ ρ s) : IsHolderRealOn (fun s => v s / ρ s) I := by
  obtain ⟨Cv, αv, hαv, hαv', hCv⟩ := hv
  obtain ⟨Cρ, αρ, hαρ, hαρ', hCρ⟩ := hρ
  refine holder_combine hL hI hαv hαv' hαρ hαρ' (mul_nonneg zero_le_two (abs_nonneg Cv))
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (abs_nonneg Kv)) (abs_nonneg Cρ)) fun s hs t ht => ?_
  have hs0 : 0 < ρ s := one_half_pos.trans_le (hρ₁ s hs)
  have ht0 : 0 < ρ t := one_half_pos.trans_le (hρ₁ t ht)
  have e : v s / ρ s - v t / ρ t = (v s - v t) / ρ s + v t * (ρ t - ρ s) / (ρ s * ρ t) := by
    field_simp
    ring
  have h1 : |v s - v t| ≤ |Cv| * |s - t| ^ αv :=
    (hCv s hs t ht).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (abs_nonneg _) _))
  have h2 : |ρ t - ρ s| ≤ |Cρ| * |s - t| ^ αρ := by
    rw [abs_sub_comm]
    exact (hCρ s hs t ht).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (abs_nonneg _) _))
  have h3 : |v t| ≤ |Kv| := (hKv t ht).trans (le_abs_self _)
  have hst : (1 : ℝ) / 4 ≤ ρ s * ρ t := by nlinarith [hρ₁ s hs, hρ₁ t ht]
  have hA : |(v s - v t) / ρ s| ≤ 2 * (|Cv| * |s - t| ^ αv) := by
    rw [abs_div, abs_of_pos hs0, div_le_iff₀ hs0]
    nlinarith [hρ₁ s hs, abs_nonneg (v s - v t)]
  have hB : |v t * (ρ t - ρ s) / (ρ s * ρ t)| ≤ 4 * |Kv| * (|Cρ| * |s - t| ^ αρ) := by
    rw [abs_div, abs_mul, abs_of_pos (mul_pos hs0 ht0), div_le_iff₀ (mul_pos hs0 ht0)]
    have h4 : |v t| * |ρ t - ρ s| ≤ |Kv| * (|Cρ| * |s - t| ^ αρ) :=
      mul_le_mul h3 h2 (abs_nonneg _) (abs_nonneg _)
    have h5 : 0 ≤ |Kv| * (|Cρ| * |s - t| ^ αρ) :=
      mul_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _))
    nlinarith
  calc |v s / ρ s - v t / ρ t| ≤ |(v s - v t) / ρ s| + |v t * (ρ t - ρ s) / (ρ s * ρ t)| := by
        rw [e]
        exact abs_add_le _ _
    _ ≤ 2 * (|Cv| * |s - t| ^ αv) + 4 * |Kv| * (|Cρ| * |s - t| ^ αρ) := add_le_add hA hB
    _ = 2 * |Cv| * |s - t| ^ αv + 4 * |Kv| * |Cρ| * |s - t| ^ αρ := by ring

/-- `E ↦ 2v_*(E) = √(4 - E²)` is Lipschitz on `[a, b] ⊂ (-2, 2)`. -/
theorem holder_two_vStar {a b : ℝ} (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) :
    IsHolderRealOn (fun s => 2 * vStarReal s) (Set.Icc a b) := by
  set m := min (4 - a ^ 2) (4 - b ^ 2)
  have hm := min_four_sub_sq_pos ha hab hb
  refine ⟨4 / Real.sqrt m, 1, one_pos, le_rfl, fun s hs t ht => ?_⟩
  simp only [vStarReal_eq, Real.rpow_one]
  have h := abs_sqrt_sub_le hm (min_le_four_sub_sq hs) (min_le_four_sub_sq ht)
  have e : 4 - s ^ 2 - (4 - t ^ 2) = (t - s) * (t + s) := by ring
  have hts : |t + s| ≤ 4 := abs_le.2 ⟨by linarith [hs.1, ht.1], by linarith [hs.2, ht.2]⟩
  rw [e, abs_mul, abs_sub_comm t s] at h
  have hsm : 0 < Real.sqrt m := Real.sqrt_pos.2 hm
  calc |2 * (Real.sqrt (4 - s ^ 2) / 2) - 2 * (Real.sqrt (4 - t ^ 2) / 2)|
      = |Real.sqrt (4 - s ^ 2) - Real.sqrt (4 - t ^ 2)| := by ring_nf
    _ ≤ |s - t| * |t + s| / Real.sqrt m := h
    _ ≤ |s - t| * 4 / Real.sqrt m := by gcongr
    _ = 4 / Real.sqrt m * |s - t| := by ring

end Holder

section Core

theorem dotProduct_self_nonneg' (ξ : Fin 3 → ℝ) : 0 ≤ dotProduct ξ ξ :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (ξ i)

/-- The bounds on `(2v/ρ) a` at one energy (§4.1), from `‖a - ā‖ + |ρ - 1| ≤ e ≤ min (1/2) (c_*/2)`,
`c_* Id ⪯ ā` and `0 < v ≤ 1`. -/
theorem pointwise_bounds {A₀ a : Matrix (Fin 3) (Fin 3) ℝ} {ρ v cstar e : ℝ}
    (hA₀ : ∀ ξ : Fin 3 → ℝ, cstar * dotProduct ξ ξ ≤ dotProduct ξ (A₀ *ᵥ ξ)) (hv0 : 0 < v) (hv1 : v ≤ 1)
    (he : matOpNorm (a - A₀) + |ρ - 1| ≤ e) (he1 : e ≤ 1 / 2) (he2 : e ≤ cstar / 2) :
    1 / 2 ≤ ρ ∧ matOpNorm a ≤ matOpNorm A₀ + 1 ∧ |2 * v / ρ| ≤ 4 ∧
    matOpNorm ((2 * v / ρ) • a - (2 * v) • A₀) ≤ 4 * (matOpNorm A₀ + 1) * (matOpNorm (a - A₀) + |ρ - 1|) ∧
    ∀ ξ : Fin 3 → ℝ, 2 / 3 * v * cstar * dotProduct ξ ξ ≤ dotProduct ξ (((2 * v / ρ) • a) *ᵥ ξ) ∧
      dotProduct ξ (((2 * v / ρ) • a) *ᵥ ξ) ≤ 4 * (matOpNorm A₀ + 1) * dotProduct ξ ξ := by
  have hn0 := matOpNorm_nonneg_re (a - A₀)
  have hK0 := matOpNorm_nonneg_re A₀
  have hρ' : |ρ - 1| ≤ 1 / 2 := by linarith
  have hρl : 1 / 2 ≤ ρ := by linarith [(abs_le.1 hρ').1]
  have hρu : ρ ≤ 3 / 2 := by linarith [(abs_le.1 hρ').2]
  have hρ0 : 0 < ρ := by linarith
  have hna : matOpNorm a ≤ matOpNorm A₀ + 1 := by
    have h := matOpNorm_add_le_re (a - A₀) A₀
    rw [sub_add_cancel] at h
    linarith [abs_nonneg (ρ - 1)]
  have hg0 : 0 ≤ 2 * v / ρ := div_nonneg (by linarith) hρ0.le
  have hg4 : 2 * v / ρ ≤ 4 := by
    rw [div_le_iff₀ hρ0]
    linarith
  have hgl : 4 / 3 * v ≤ 2 * v / ρ := by
    rw [le_div_iff₀ hρ0]
    nlinarith
  refine ⟨hρl, hna, by rwa [abs_of_nonneg hg0], ?_, fun ξ => ?_⟩
  · have e : (2 * v / ρ) • a - (2 * v) • A₀ = (2 * v / ρ) • (a - A₀) + (2 * v / ρ * (1 - ρ)) • A₀ := by
      have h2v : (2 * v) • A₀ = (2 * v / ρ * ρ) • A₀ := by rw [div_mul_cancel₀ _ hρ0.ne']
      rw [h2v]
      module
    rw [e]
    refine (matOpNorm_add_le_re _ _).trans ?_
    rw [matOpNorm_smul_re, matOpNorm_smul_re, abs_mul, abs_of_nonneg hg0, abs_sub_comm]
    have h1 : 2 * v / ρ * matOpNorm (a - A₀) ≤ 4 * matOpNorm (a - A₀) := mul_le_mul_of_nonneg_right hg4 hn0
    have h2 : 2 * v / ρ * |ρ - 1| * matOpNorm A₀ ≤ 4 * |ρ - 1| * matOpNorm A₀ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hg4 (abs_nonneg _)) hK0
    nlinarith [abs_nonneg (ρ - 1)]
  · have hξ := dotProduct_self_nonneg' ξ
    have hq := quad_ge_of_close a A₀ ξ
    have hqu := (le_abs_self _).trans (QD.Lib.QuadOpNorm.abs_dotProduct_mulVec_le_matOpNorm a ξ)
    have hql : cstar / 2 * dotProduct ξ ξ ≤ dotProduct ξ (a *ᵥ ξ) := by
      have : matOpNorm (a - A₀) * dotProduct ξ ξ ≤ cstar / 2 * dotProduct ξ ξ :=
        mul_le_mul_of_nonneg_right (by linarith [abs_nonneg (ρ - 1)]) hξ
      linarith [hA₀ ξ]
    have hcs : 0 ≤ cstar := by linarith [abs_nonneg (ρ - 1)]
    have hq0 : 0 ≤ dotProduct ξ (a *ᵥ ξ) := le_trans (mul_nonneg (by linarith) hξ) hql
    rw [quad_smul]
    constructor
    · calc 2 / 3 * v * cstar * dotProduct ξ ξ = 4 / 3 * v * (cstar / 2 * dotProduct ξ ξ) := by ring
        _ ≤ 2 * v / ρ * dotProduct ξ (a *ᵥ ξ) := mul_le_mul hgl hql (by positivity) hg0
    · calc 2 * v / ρ * dotProduct ξ (a *ᵥ ξ) ≤ 4 * ((matOpNorm A₀ + 1) * dotProduct ξ ξ) :=
            mul_le_mul hg4 (hqu.trans (mul_le_mul_of_nonneg_right hna hξ)) hq0 (by norm_num)
        _ = 4 * (matOpNorm A₀ + 1) * dotProduct ξ ξ := by ring

/-- `v₀ ≤ v_*(E) ≤ 1` on `[a, b]`, with `v₀ = √(min (4 - a²) (4 - b²))/2`. -/
theorem vStar_bounds {a b E : ℝ} (hE : E ∈ Set.Icc a b) :
    Real.sqrt (min (4 - a ^ 2) (4 - b ^ 2)) / 2 ≤ vStarReal E ∧ vStarReal E ≤ 1 := by
  rw [vStarReal_eq]
  refine ⟨by gcongr; exact min_le_four_sub_sq hE, ?_⟩
  have : Real.sqrt (4 - E ^ 2) ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith⟩
  linarith

/-- **The diffusion matrix of Theorems 2–3** (§4.1). For an admissible law `μc` and a compact `[a, b] ⊂ (-2, 2)` there
are `M₀, C > 0` such that for every `M ≥ M₀` one deterministic `D` (namely `(2v_*/ρ_M) a_M` with `a_M, ρ_M` of Proposition 3.6)
is symmetric, Hölder continuous, between `C⁻¹ Id` and `C Id`, within `C M^{-1/3}` of `√(4 - E²) ā` on `[a, b]`, and is the
diffusion matrix `QD.IsDiffusionMatrix P Φ E (D E)` for `E ∈ [a, b]`, for every probability space carrying `(c, H)` with
`law(c) = μc` and every family `Φ` of Borel calculi of the closures. -/
theorem exists_diffusionMatrix (hcoef : QD.Coefficients.Stmt) {μc : Measure Cond} {cstar : ℝ} {R : ℕ}
    (hμ : IsAdmissibleLaw μc cstar R) {a b : ℝ} (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) :
    ∃ M₀ C : ℝ, 0 < C ∧ ∀ M : ℕ, M₀ ≤ M → ∃ D : ℝ → Matrix (Fin 3) (Fin 3) ℝ,
      (∀ E ∈ Set.Icc a b, (D E).IsSymm) ∧ IsHolderMatOn D (Set.Icc a b) ∧
      (∀ E ∈ Set.Icc a b, IsLoewnerBetween C⁻¹ C (D E)) ∧
      (∀ A : Matrix (Fin 3) (Fin 3) ℝ, IsHomogenizedMatrix μc A → ∀ E ∈ Set.Icc a b,
        matOpNorm (D E - Real.sqrt (4 - E ^ 2) • A) ≤ C * (M : ℝ) ^ (-(1 / 3 : ℝ))) ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (cf : Ω → Cond) (H : Ω → Mat M),
        P.map cf = μc → IsConditionalHamiltonian M P cf H →
        ∀ Φ : Ω → (ℝ → ℂ) → Hil M →L[ℂ] Hil M, (∀ᵐ w ∂P, IsBorelCalculus (hamOp (H w)).closure (Φ w)) →
          ∀ E ∈ Set.Icc a b, IsDiffusionMatrix P Φ E (D E) := by
  have : IsProbabilityMeasure μc := hμ.1
  have hcs : 0 < cstar := hμ.2.1
  have hell : IsElliptic cstar μc := hμ.2.2.2.2.2.2
  obtain ⟨A₀, hA₀⟩ := QD.Lib.AhomExistence.exists_isHomogenizedMatrix (QD.Lib.AhomEnergy.condBounds hcs hell)
  have hlow : ∀ ξ : Fin 3 → ℝ, cstar * dotProduct ξ ξ ≤ dotProduct ξ (A₀ *ᵥ ξ) := fun ξ => by
    rw [hA₀.2 ξ]
    exact QD.Lib.AhomEnergy.le_ahomQuad_of_stationary hcs hell hμ.2.2.2.2.1 ξ
  obtain ⟨_B, _c, C₀, M₀, _hc, hM⟩ := (hcoef μc cstar R hμ a b ha hab hb).exists
  set K := matOpNorm A₀ with hK
  have hK0 : 0 ≤ K := matOpNorm_nonneg_re A₀
  have hm0 := min_four_sub_sq_pos ha hab hb
  set v₀ := Real.sqrt (min (4 - a ^ 2) (4 - b ^ 2)) / 2 with hv₀
  have hv₀0 : 0 < v₀ := half_pos (Real.sqrt_pos.2 hm0)
  set ε := min (1 / 2 : ℝ) (cstar / 2) with hε
  have hε0 : 0 < ε := lt_min one_half_pos (half_pos hcs)
  have hC1 : (0 : ℝ) < |C₀| + 1 := by positivity
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 0.38)).eventually
    (gt_mem_nhds (div_pos hε0 hC1)))
  set C := 4 * (K + 1) * (|C₀| + 1) + 3 / (2 * v₀ * cstar) with hC
  have hC0 : 0 < C := by positivity
  refine ⟨max (max M₀ 1) N, C, hC0, fun M hMM => ?_⟩
  have hM0 : M₀ ≤ M := (le_max_left _ _).trans ((le_max_left _ _).trans hMM)
  have hM1 : (1 : ℝ) ≤ M := (le_max_right _ _).trans ((le_max_left _ _).trans hMM)
  obtain ⟨aM, ρM, hsym, hHa, hHρ, -, hclose, hchar⟩ := hM M hM0
  have hx := (lt_div_iff₀ hC1).1 (hN M ((le_max_right _ _).trans hMM))
  have hxpos : 0 ≤ (M : ℝ) ^ (-0.38 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hx13 : (M : ℝ) ^ (-0.38 : ℝ) ≤ (M : ℝ) ^ (-(1 / 3 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
  have hCa : C₀ * (M : ℝ) ^ (-0.38 : ℝ) ≤ |C₀| * (M : ℝ) ^ (-0.38 : ℝ) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) hxpos
  have hCx : C₀ * (M : ℝ) ^ (-0.38 : ℝ) ≤ |C₀| * (M : ℝ) ^ (-(1 / 3 : ℝ)) :=
    hCa.trans (mul_le_mul_of_nonneg_left hx13 (abs_nonneg _))
  have hCε : C₀ * (M : ℝ) ^ (-0.38 : ℝ) ≤ ε := by nlinarith
  have pb : ∀ E ∈ Set.Icc a b, _ := fun E hE =>
    pointwise_bounds hlow (hv₀0.trans_le (vStar_bounds hE).1) (vStar_bounds hE).2
      ((hclose A₀ hA₀ E hE).trans hCε) (min_le_left _ _) (min_le_right _ _)
  have hI : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, |s - t| ≤ b - a + 1 := fun s hs t ht =>
    abs_le.2 ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
  have hL : (1 : ℝ) ≤ b - a + 1 := by linarith
  refine ⟨fun E => (2 * vStarReal E / ρM E) • aM E, fun E hE => (hsym E hE).1.smul _, ?_, ?_, ?_, ?_⟩
  · refine holder_smul hL hI (holder_div hL hI (holder_two_vStar ha hab hb) hHρ (Kv := 2) (fun s hs => ?_)
      (fun s hs => (pb s hs).1)) hHa (Kg := 4) (KA := K + 1) (fun s hs => (pb s hs).2.2.1) fun s hs => (pb s hs).2.1
    have h := vStar_bounds hs
    rw [abs_of_nonneg (by linarith)]
    linarith
  · intro E hE ξ
    have hξ := dotProduct_self_nonneg' ξ
    obtain ⟨hlo, hhi⟩ := (pb E hE).2.2.2.2 ξ
    have hv := (vStar_bounds hE).1
    have hinv : C⁻¹ ≤ 2 / 3 * vStarReal E * cstar := by
      have h1 : 3 / (2 * v₀ * cstar) ≤ C := by
        have : 0 ≤ 4 * (K + 1) * (|C₀| + 1) := by positivity
        linarith
      calc C⁻¹ ≤ (3 / (2 * v₀ * cstar))⁻¹ := inv_anti₀ (by positivity) h1
        _ = 2 / 3 * v₀ * cstar := by field_simp
        _ ≤ 2 / 3 * vStarReal E * cstar := by gcongr
    have h4 : 4 * (K + 1) ≤ C := by
      have : 4 * (K + 1) ≤ 4 * (K + 1) * (|C₀| + 1) := le_mul_of_one_le_right (by positivity) (by linarith [abs_nonneg C₀])
      have : 0 ≤ 3 / (2 * v₀ * cstar) := by positivity
      linarith
    exact ⟨(mul_le_mul_of_nonneg_right hinv hξ).trans hlo, hhi.trans (mul_le_mul_of_nonneg_right h4 hξ)⟩
  · intro A hA E hE
    have hAA : A = A₀ := QD.Lib.AhomEnergy.eq_of_isSymm_of_quad hA.1 hA₀.1 fun x => by rw [hA.2, hA₀.2]
    have h2v : Real.sqrt (4 - E ^ 2) = 2 * vStarReal E := by rw [vStarReal_eq]; ring
    rw [hAA, h2v]
    refine ((pb E hE).2.2.2.1).trans ?_
    have h1 := hclose A₀ hA₀ E hE
    have h4 : 4 * (K + 1) * |C₀| ≤ C := by
      have : 4 * (K + 1) * |C₀| ≤ 4 * (K + 1) * (|C₀| + 1) := by gcongr; linarith
      have : 0 ≤ 3 / (2 * v₀ * cstar) := by positivity
      linarith
    have hMp : 0 ≤ (M : ℝ) ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg (by linarith) _
    calc 4 * (K + 1) * (matOpNorm (aM E - A₀) + |ρM E - 1|) ≤ 4 * (K + 1) * (|C₀| * (M : ℝ) ^ (-(1 / 3 : ℝ))) :=
          mul_le_mul_of_nonneg_left (h1.trans hCx) (by positivity)
      _ = 4 * (K + 1) * |C₀| * (M : ℝ) ^ (-(1 / 3 : ℝ)) := by ring
      _ ≤ C * (M : ℝ) ^ (-(1 / 3 : ℝ)) := mul_le_mul_of_nonneg_right h4 hMp
  · intro Ω _ P _ cf H hmap hcond Φ hΦ E hE
    exact ⟨aM E, ρM E, hchar Ω P cf H hmap hcond Φ hΦ E hE, rfl⟩

end Core

end QD.Lib.RandomLocalCore
