module

public import QD.Proofs.Schatten.Linear
public import QD.Lib.OrbitalNorms
public import QD.Defs.M4.Bounds
public import QD.Defs.M4.Setting
public import QD.Lib.Box
public import QD.Lib.SupDist
public import QD.Lib.SiteFacts

/-!
# Facts of the setting used by the proof of Lemma 8.18

Projections onto sets of sites, the weights `R⁻¹ ≤ S Im g_{s₀} ≤ R` (§8.1), the doubling interval `h ≤ 2h₀`, the cube
and its boxes (Step 2), the range of the noise directions, and (8.23) in the orientation `G^*`.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace QD.Schatten

open QD.Lib (orbProjSet_conjTranspose)

open QD.Lib.SchattenNorm

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-! ### Projections -/

lemma orbProjSet_self : (orbProjSet M Λ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) = 1 := by
  ext p r
  simp only [orbProjSet, Matrix.diagonal_apply, Matrix.one_apply, p.1.2, ite_true]

lemma orbProjSet_add_sdiff (A : Finset (Fin 3 → ℤ)) :
    (orbProjSet M A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) + orbProjSet M (Λ \ A) = 1 := by
  ext p r
  simp only [orbProjSet, Matrix.add_apply, Matrix.diagonal_apply, Matrix.one_apply, Finset.mem_sdiff, p.1.2, true_and]
  split_ifs <;> simp_all

lemma orbProjSet_empty : (orbProjSet M ∅ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) = 0 := by
  ext p r
  simp [orbProjSet]

/-! ### The weights -/

lemma trace_field_eq {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {S : Matrix Λ Λ ℝ} {s : ℝ} {z : ℂ} {g : Λ → ℂ}
    (h : M4.IsStabilityBranch H S s z g) (x : Λ) : g x = siteTrace (shiftedResolvent H S s z g) x := by
  rcases h with ⟨_, ⟨_, hg⟩, _⟩ | ⟨hz, _, ⟨_, hg⟩, _⟩
  · exact hg x
  · have e : ((z.re : ℝ) : ℂ) = z := Complex.ext (by simp) (by simp [hz])
    rw [e] at hg
    exact hg x

lemma weight_bounds (S : Matrix Λ Λ ℝ) (hS : ∀ x y, 0 ≤ S x y) (hrow : ∀ x, ∑ y, S x y = 1) (g₀ : Λ → ℂ) {R : ℝ}
    (hg : ∀ y, R⁻¹ ≤ (g₀ y).im ∧ (g₀ y).im ≤ R) (x : Λ) :
    R⁻¹ ≤ M4.weightField S g₀ x ∧ M4.weightField S g₀ x ≤ R := by
  have e : M4.weightField S g₀ x = ∑ y, S x y * (g₀ y).im := rfl
  rw [e]
  constructor
  · calc R⁻¹ = ∑ y, S x y * R⁻¹ := by rw [← Finset.sum_mul, hrow, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hg y).1 (hS x y)
  · calc ∑ y, S x y * (g₀ y).im ≤ ∑ y, S x y * R := Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hg y).2 (hS x y)
      _ = R := by rw [← Finset.sum_mul, hrow, one_mul]

/-! ### The doubling interval -/

lemma le_two_doublingStart {hIn hFin h : ℝ} (hIn0 : 0 < hIn) (hh : 0 < h) (hhF : h ≤ hFin) :
    h ≤ 2 * M4.doublingStart hIn hFin h := by
  unfold M4.doublingStart M4.doublingIndex
  set m := min ⌊Real.logb 2 (h / hIn)⌋₊ (⌈Real.logb 2 (hFin / hIn)⌉₊ - 1) with hm
  have key : ∀ r : ℝ, 0 < r → Real.logb 2 r ≤ (m : ℝ) + 1 → r ≤ 2 * 2 ^ m := by
    intro r hr hle
    have h2 : r = (2 : ℝ) ^ Real.logb 2 r := (Real.rpow_logb (by norm_num) (by norm_num) hr).symm
    rw [h2]
    calc (2 : ℝ) ^ Real.logb 2 r ≤ (2 : ℝ) ^ ((m : ℝ) + 1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
      _ = 2 * 2 ^ m := by
        rw [Real.rpow_add (by norm_num), Real.rpow_one, Real.rpow_natCast]
        ring
  have hfin0 : 0 < hFin := hh.trans_le hhF
  rcases min_choice ⌊Real.logb 2 (h / hIn)⌋₊ (⌈Real.logb 2 (hFin / hIn)⌉₊ - 1) with e | e
  · rw [← hm] at e
    have hx := Nat.lt_floor_add_one (Real.logb 2 (h / hIn))
    rw [← e] at hx
    have := key (h / hIn) (div_pos hh hIn0) hx.le
    rw [div_le_iff₀ hIn0] at this
    linarith
  · rw [← hm] at e
    have hy := Nat.le_ceil (Real.logb 2 (hFin / hIn))
    have hc : (⌈Real.logb 2 (hFin / hIn)⌉₊ : ℝ) ≤ (m : ℝ) + 1 := by
      rw [e]
      have : ⌈Real.logb 2 (hFin / hIn)⌉₊ ≤ ⌈Real.logb 2 (hFin / hIn)⌉₊ - 1 + 1 := by omega
      exact_mod_cast this
    have := key (hFin / hIn) (div_pos hfin0 hIn0) (hy.trans hc)
    rw [div_le_iff₀ hIn0] at this
    linarith

/-! ### The cube and its boxes -/

lemma card_cube (a : Fin 3 → ℤ) (n : ℕ) : (cube a n).card = n ^ 3 := by
  unfold cube box
  rw [Pi.card_Icc]
  simp only [Int.card_Icc, Fin.prod_univ_three]
  have : ∀ i : Fin 3, (a i + n + 1 - (a i + 1)).toNat = n := fun i => by omega
  rw [this 0, this 1, this 2]
  ring

lemma supDist_lt_of_mem_cube {a x y : Fin 3 → ℤ} {n : ℕ} (hx : x ∈ cube a n) (hy : y ∈ cube a n) :
    supDist x y < n := by
  rw [cube, QD.Lib.Box.mem_box_iff] at hx hy
  have hn : 0 < n := by
    have := hx 0
    omega
  unfold supDist
  rw [Finset.sup_lt_iff (by omega)]
  intro i _
  have := hx i
  have := hy i
  omega

lemma abs_mono_le_of_mem_cube {a x y : Fin 3 → ℤ} {n : ℕ} (hx : x ∈ cube a n) (hy : y ∈ cube a n)
    (k : Fin 3 → ℕ) : |(displacementMonomial k (x - y) : ℝ)| ≤ (n : ℝ) ^ multiIndexAbs k := by
  rw [cube, QD.Lib.Box.mem_box_iff] at hx hy
  unfold displacementMonomial multiIndexAbs
  push_cast
  rw [Finset.abs_prod, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => ?_
  rw [abs_pow]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ _
  have := hx i
  have := hy i
  have h : |x i - y i| ≤ (n : ℤ) := abs_le.2 ⟨by omega, by omega⟩
  simp only [Pi.sub_apply]
  exact_mod_cast h

lemma box_bounds_of_subset {a lo hi : Fin 3 → ℤ} {n : ℕ} (hle : lo ≤ hi) (hsub : box lo hi ⊆ cube a n) (i : Fin 3) :
    a i + 1 ≤ lo i ∧ hi i ≤ a i + n := by
  have hlo : lo ∈ box lo hi := (QD.Lib.Box.mem_box_iff _ _ _).2 fun j => ⟨le_rfl, hle j⟩
  have hhi : hi ∈ box lo hi := (QD.Lib.Box.mem_box_iff _ _ _).2 fun j => ⟨hle j, le_rfl⟩
  have h1 := hsub hlo
  have h2 := hsub hhi
  rw [cube, QD.Lib.Box.mem_box_iff] at h1 h2
  exact ⟨(h1 i).1, (h2 i).2⟩

lemma cbox_isContinuationBox {a lo : Fin 3 → ℤ} {n : ℕ} {h₀ : ℝ} (hd1 : 1 ≤ min n ⌈h₀ ^ 4⌉₊)
    (hlo1 : ∀ i, a i + 1 ≤ lo i) (hlo2 : ∀ i, lo i + (min n ⌈h₀ ^ 4⌉₊ : ℕ) - 1 ≤ a i + n) (e : Fin 3 → Fin 3) :
    M4.IsContinuationBox (cube a n) n h₀ (cbox a lo n (min n ⌈h₀ ^ 4⌉₊) e) := by
  refine ⟨cbox_subset (min_le_left _ _) hlo1 hlo2 e, _, _, fun i => ?_, rfl, fun i => ?_⟩
  · have : (1 : ℤ) ≤ ((min n ⌈h₀ ^ 4⌉₊ : ℕ) : ℤ) := by exact_mod_cast hd1
    simp only
    omega
  · unfold boxSide
    ring

lemma far_sep {a lo hi : Fin 3 → ℤ} {n : ℕ} {h₀ : ℝ} (hsub : box lo hi ⊆ cube a n)
    (hside : ∀ i, hi i - lo i + 1 = ((min n ⌈h₀ ^ 4⌉₊ : ℕ) : ℤ)) (x y : Fin 3 → ℤ) (hx : x ∈ box lo hi)
    (hy : y ∈ cube a n) (hyA : y ∉ cunion a lo n (min n ⌈h₀ ^ 4⌉₊)) : ⌈h₀ ^ 4⌉₊ < supDist x y := by
  have hx' : ∀ i, lo i ≤ x i ∧ x i ≤ lo i + ((min n ⌈h₀ ^ 4⌉₊ : ℕ) : ℤ) - 1 := by
    intro i
    have := (QD.Lib.Box.mem_box_iff _ _ _).1 hx i
    have := hside i
    constructor <;> omega
  have h1 := lt_supDist_of_not_mem_cunion x y hx' hy hyA
  rcases min_choice n ⌈h₀ ^ 4⌉₊ with e | e
  · rw [e] at h1
    have := supDist_lt_of_mem_cube (hsub hx) hy
    omega
  · rwa [e] at h1

/-- **The cut** on the right: `‖Φ P_𝒜‖_{2q} ≤ 6 max_e ‖Φ P_{Λ_e}‖_{2q}`. -/
lemma schatten_cunion_right (hSI : QD.SchattenInequalities.Stmt) {q : ℝ} (hq : 1 ≤ q) {a lo : Fin 3 → ℤ} {n d : ℕ}
    (Φ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {B : ℝ}
    (hB : ∀ e, schattenNorm (2 * q) (Φ * orbProjSet M (cbox a lo n d e)) ≤ B) :
    schattenNorm (2 * q) (Φ * orbProjSet M (cunion a lo n d)) ≤ 6 * B := by
  have h1 := schattenNorm_mul_orbProjSet_biUnion_sq hSI hq (cbox a lo n d) Φ
  have hB0 : 0 ≤ B := (schattenNorm_nonneg _ _).trans (hB (fun _ => 0))
  have h2 : ∑ e, schattenNorm (2 * q) (Φ * orbProjSet M (cbox a lo n d e)) ^ 2 ≤ 27 * B ^ 2 := by
    calc ∑ e, schattenNorm (2 * q) (Φ * orbProjSet M (cbox a lo n d e)) ^ 2 ≤ ∑ _e : Fin 3 → Fin 3, B ^ 2 :=
          Finset.sum_le_sum fun e _ => pow_le_pow_left₀ (schattenNorm_nonneg _ _) (hB e) 2
      _ = 27 * B ^ 2 := by simp
  have hx0 := schattenNorm_nonneg (2 * q) (Φ * orbProjSet M (cunion a lo n d))
  unfold cunion at hx0 ⊢
  nlinarith

lemma schatten_cunion_left (hSI : QD.SchattenInequalities.Stmt) {q : ℝ} (hq : 1 ≤ q) {a lo : Fin 3 → ℤ} {n d : ℕ}
    (Φ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {B : ℝ}
    (hB : ∀ e, schattenNorm (2 * q) (orbProjSet M (cbox a lo n d e) * Φ) ≤ B) :
    schattenNorm (2 * q) (orbProjSet M (cunion a lo n d) * Φ) ≤ 6 * B := by
  have hp : (2 * q) ≠ 0 := by positivity
  have e : ∀ Q : Finset (Fin 3 → ℤ), schattenNorm (2 * q) (orbProjSet M Q * Φ) = schattenNorm (2 * q) (Φᴴ * orbProjSet M Q) := by
    intro Q
    rw [← schattenNorm_conjTranspose hp, conjTranspose_mul, orbProjSet_conjTranspose]
  rw [e]
  exact schatten_cunion_right hSI hq Φᴴ fun e' => (e _).symm.le.trans (hB e')

/-! ### The noise directions and (8.23) -/

lemma displacementMonomial_single (i : Fin 3) (d : Fin 3 → ℤ) : displacementMonomial (Pi.single i 1) d = d i := by
  unfold displacementMonomial
  rw [Finset.prod_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, pow_zero]) (by simp)]
  simp

lemma multiIndexAbs_single (i : Fin 3) : multiIndexAbs (Pi.single i 1 : Fin 3 → ℕ) = 1 := by
  unfold multiIndexAbs
  simp

lemma supDist_le_one_of_mono {x y : Fin 3 → ℤ}
    (h : ∀ k : Fin 3 → ℕ, 0 < multiIndexAbs k → |(displacementMonomial k (x - y) : ℝ)| ≤ 1) : supDist x y ≤ 1 := by
  unfold supDist
  refine Finset.sup_le fun i _ => ?_
  have h1 := h (Pi.single i 1) (by rw [multiIndexAbs_single]; norm_num)
  rw [displacementMonomial_single] at h1
  have h2 : |(x - y) i| ≤ 1 := by exact_mod_cast h1
  have h3 := abs_le.1 h2
  simp only [Pi.sub_apply] at h3
  omega

lemma block_conjTranspose (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) : block Zᴴ x y = (block Z y x)ᴴ := by
  ext a b
  rfl

lemma combes_conjTranspose {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {α c κ : ℝ}
    (hG : ∀ x y, ‖block G x y‖ ≤ α * Real.exp (-(c * supDist x.1 y.1 / κ))) (x y : Λ) :
    ‖block Gᴴ x y‖ ≤ α * Real.exp (-(c * supDist x.1 y.1 / κ)) := by
  rw [block_conjTranspose, Matrix.l2_opNorm_conjTranspose, QD.Lib.SupDist.supDist_comm]
  exact hG y x

end QD.Schatten
