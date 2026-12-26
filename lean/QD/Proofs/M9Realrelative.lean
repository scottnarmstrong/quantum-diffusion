module

public import QD.Statements.M9.M9Realrelative
public import QD.Statements.M1.M1Sums
public import QD.Statements.M9.M9Base
public import QD.Statements.M9.M9Full
public import QD.Statements.M9.M9Relative
public import QD.Statements.M9.M9EventClaim
public import QD.Statements.M9.M9WalkClaim
public import QD.Proofs.M9Realrelative.Assembly
public import QD.Proofs.M9Realrelative.Event
public import QD.Proofs.M9Realrelative.Forms
public import QD.Proofs.M9Realrelative.Sign
public import QD.Proofs.M9Realrelative.Symmetric
public import QD.Proofs.M9Realrelative.Tails
public import QD.Lib.BulkInterval
public import QD.Lib.CubeBlocks
public import QD.Lib.ErrorBoundForm
public import QD.Lib.ErrorBoundSmall
public import QD.Lib.RpowEventually
public import QD.Lib.CoordLaw
public import QD.Lib.CoordHerm
public import QD.Lib.SiteFacts
public import QD.Lib.Semicircle
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Lemma 14.22

Step 1: on the event the real difference `𝒞⁰ - (𝒞⁰)ᵗ` and the mixed difference `𝒞 - α_τ diag(Tᵗ𝟙) - 𝒞⁰` are localized
(Lemma 14.10), have zero sums (`M9SumsClaim`, `M1TransfersumsClaim`), are transposed by conjugation and have small norm, so
Lemma 14.13 bounds them in `ℰ_τ`. Step 2: the relative error `‖𝒞⁰ - 𝒰‖_𝒰` follows from (14.37) and
Lemma 14.14 (files `Symmetric`, `Step2`, `Disp`).

The inputs Lemma 5.8, Lemma 14.21, Lemma 14.20 and `M9WalkClaim` are not used: their content is part of the event
(`M9EventClaim`), and the walk is Lemma 5.5. A negative `C_𝖾`, which `M9EventClaim` excludes, is handled in the file
`Sign`.
-/

@[expose] public section

open Matrix MeasureTheory Filter QD.Lib.CoordLaw QD.Lib.CoordSymmetry
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate ENNReal NNReal

namespace QD.M9Realrelative

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-! ### Large lengths -/

/-- The smallness conditions on a length. -/
structure GoodLen (J B κ g Cev J₁ : ℝ) : Prop where
  ten : 10 ≤ J
  above : J₁ ≤ J
  five : J ^ (-5 : ℝ) ≤ κ ^ 2 / 40
  near : J ^ (-10 : ℝ) ≤ g / 2
  logs : Real.log 2 + B ^ 3 * Real.log J ≤ J ^ ((10 : ℝ) ^ (-16 : ℤ))
  cells : 6 * (ellOf J : ℝ) ≤ J
  slow : Cev * J ^ (-0.0001 : ℝ) ≤ κ / 80
  fast : Cev * J ^ (-0.1 : ℝ) ≤ κ / 80

lemma eventually_logs {B : ℝ} (hB : 0 ≤ B) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ J : ℝ in atTop, Real.log 2 + B ^ 3 * Real.log J ≤ J ^ r := by
  have hB3 : 0 ≤ B ^ 3 := pow_nonneg hB 3
  have h1 := (isLittleO_log_rpow_atTop hr).bound (show (0 : ℝ) < 1 / (2 * (B ^ 3 + 1)) by positivity)
  filter_upwards [h1, (tendsto_rpow_atTop hr).eventually_ge_atTop (2 * Real.log 2), eventually_ge_atTop 1] with J h h2 hJ
  have hJr : 0 ≤ J ^ r := Real.rpow_nonneg (by linarith) _
  rw [Real.norm_of_nonneg (Real.log_nonneg hJ), Real.norm_of_nonneg hJr] at h
  have h3 : B ^ 3 * Real.log J ≤ J ^ r / 2 := by
    refine (mul_le_mul_of_nonneg_left h hB3).trans ?_
    rw [div_mul_eq_mul_div, one_mul, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  linarith

lemma eventually_cells : ∀ᶠ J : ℝ in atTop, 6 * (ellOf J : ℝ) ≤ J := by
  filter_upwards [QD.Lib.RpowEventually.eventually_const_mul_rpow_lt_mul_rpow 12
    (show Numbers.cellExp < 1 by unfold Numbers.cellExp; norm_num) one_pos, eventually_ge_atTop 12] with J h hJ
  rw [Real.rpow_one, one_mul] at h
  have h1 : (ellOf J : ℝ) < J ^ Numbers.cellExp + 1 :=
    Nat.ceil_lt_add_one (Real.rpow_nonneg (by linarith) _)
  linarith

lemma eventually_goodLen {B κ g Cev : ℝ} (hB : 0 ≤ B) (hκ : 0 < κ) (hg : 0 < g) (J₁ : ℝ) :
    ∀ᶠ J : ℝ in atTop, GoodLen J B κ g Cev J₁ := by
  have hk2 : 0 < κ ^ 2 / 40 := by positivity
  filter_upwards [eventually_ge_atTop 10, eventually_ge_atTop J₁,
    QD.Lib.RpowEventually.eventually_const_mul_rpow_lt 1 (a := -5) (by norm_num) hk2,
    QD.Lib.RpowEventually.eventually_const_mul_rpow_lt 1 (a := -10) (by norm_num) (half_pos hg),
    eventually_logs hB (r := (10 : ℝ) ^ (-16 : ℤ)) (by positivity), eventually_cells,
    QD.Lib.RpowEventually.eventually_const_mul_rpow_lt Cev (a := -0.0001) (by norm_num) (show 0 < κ / 80 by positivity),
    QD.Lib.RpowEventually.eventually_const_mul_rpow_lt Cev (a := -0.1) (by norm_num) (show 0 < κ / 80 by positivity)]
    with J h1 h2 h3 h4 h5 h6 h7 h8
  rw [one_mul] at h3 h4
  exact ⟨h1, h2, h3.le, h4.le, h5, h6, h7.le, h8.le⟩

/-- The smallness conditions on the number of orbitals. -/
structure GoodOrbital (M : ℕ) (B Ca Ce γ₃ κ A g Cbulk J₁ : ℝ) : Prop where
  pos : 0 < M
  le_length : (M : ℝ) ≤ Real.exp ((M : ℝ) ^ Numbers.lengthExp)
  length : J₁ ≤ Real.exp ((M : ℝ) ^ Numbers.lengthExp)
  same : (M : ℝ) ^ (-Numbers.sameSignExp) ≤ 1
  same' : (M : ℝ) ^ (-Numbers.sameSignExp) * (16 / (4 - A ^ 2)) ≤ 1 / 2
  initial : 2 * (M : ℝ) ^ (-Numbers.initialErrorExp) ≤ κ / 20
  errorA : ∀ j, errorBoundA M B Ca j ≤ κ / 40
  errorE : ∀ j, errorBoundE M B Ce γ₃ j ≤ 1 / 2
  half : Real.exp ((M : ℝ) ^ Numbers.lengthExp) ^ (-2 : ℝ) ≤ 1 / 2
  bulk : Cbulk * (2 * Real.exp ((M : ℝ) ^ Numbers.lengthExp) ^ (-2 : ℝ)) ≤ g / 2

lemma eventually_goodOrbital {B γ₃ κ A g : ℝ} (hB : 2 ≤ B) (hγ : 0 < γ₃) (hκ : 0 < κ)
    (hg : 0 < g) (Ca Ce Cbulk J₁ : ℝ) : ∀ᶠ M : ℕ in atTop, GoodOrbital M B Ca Ce γ₃ κ A g Cbulk J₁ := by
  have hcast : Tendsto (fun M : ℕ => (M : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hexp : Tendsto (fun M : ℕ => Real.exp ((M : ℝ) ^ Numbers.lengthExp)) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop (show 0 < Numbers.lengthExp by
      unfold Numbers.lengthExp; norm_num)).comp hcast)
  have hneg : ∀ a : ℝ, 0 < a → Tendsto (fun M : ℕ => (M : ℝ) ^ (-a)) atTop (nhds 0) := fun a ha =>
    (tendsto_rpow_neg_atTop ha).comp hcast
  have h43 := hneg Numbers.sameSignExp (by unfold Numbers.sameSignExp; norm_num)
  have h46 := hneg Numbers.initialErrorExp (by unfold Numbers.initialErrorExp; norm_num)
  have hsq : Tendsto (fun M : ℕ => Real.exp ((M : ℝ) ^ Numbers.lengthExp) ^ (-2 : ℝ)) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop two_pos).comp hexp
  have hlog : ∀ᶠ M : ℕ in atTop, (M : ℝ) ≤ Real.exp ((M : ℝ) ^ Numbers.lengthExp) := by
    have h := hcast.eventually ((isLittleO_log_rpow_atTop (show 0 < Numbers.lengthExp by
      unfold Numbers.lengthExp; norm_num)).bound one_pos)
    filter_upwards [h, eventually_ge_atTop 1] with M h1 hM
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    rw [Real.norm_of_nonneg (Real.log_nonneg hM1), one_mul,
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg M) _)] at h1
    exact (Real.log_le_iff_le_exp (by linarith)).1 h1
  have hE : ∀ᶠ M : ℕ in atTop, ∀ j, errorBoundE M B Ce γ₃ j ≤ 1 / 2 := by
    filter_upwards [QD.Lib.ErrorBoundForm.eventually_errorBoundE_le (one_lt_two.trans_le hB) hγ Ce,
      (hneg 0.41 (by norm_num)).eventually_le_const (u := 1 / 2) (by norm_num)] with M h1 h2 j
    exact (h1 j).trans h2
  have h43a : ∀ᶠ M : ℕ in atTop, (M : ℝ) ^ (-Numbers.sameSignExp) * (16 / (4 - A ^ 2)) ≤ 1 / 2 := by
    have h := h43.mul_const (16 / (4 - A ^ 2))
    rw [zero_mul] at h
    exact h.eventually_le_const (by norm_num)
  have h46a : ∀ᶠ M : ℕ in atTop, 2 * (M : ℝ) ^ (-Numbers.initialErrorExp) ≤ κ / 20 := by
    have h := h46.const_mul 2
    rw [mul_zero] at h
    exact h.eventually_le_const (by positivity)
  have hb : ∀ᶠ M : ℕ in atTop, Cbulk * (2 * Real.exp ((M : ℝ) ^ Numbers.lengthExp) ^ (-2 : ℝ)) ≤ g / 2 := by
    have h := (hsq.const_mul 2).const_mul Cbulk
    rw [mul_zero, mul_zero] at h
    exact h.eventually_le_const (half_pos hg)
  filter_upwards [eventually_gt_atTop 0, hlog, hexp.eventually_ge_atTop J₁, h43.eventually_le_const zero_lt_one, h43a,
    h46a, QD.Lib.ErrorBoundSmall.eventually_errorBoundA_le_of_pos hB Ca (show 0 < κ / 40 by positivity), hE,
    hsq.eventually_le_const (u := 1 / 2) (by norm_num), hb] with M h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

/-! ### The groups of coordinates -/

lemma pow_three_le_card_block {a₀ : Fin 3 → ℤ} {n L : ℕ} (hL : 0 < L) (hn : L ≤ n) :
    ∀ Q ∈ (QD.Lib.CubeBlocks.blocks a₀ n L).parts, L ^ 3 ≤ Q.card := by
  intro Q hQ
  obtain ⟨y, hy, rfl⟩ := QD.Lib.CubeBlocks.mem_blocks.1 hQ
  set k := QD.Lib.CubeBlocks.blockIndex a₀ n L y with hk
  have hq : 1 ≤ n / L := (Nat.one_le_div_iff hL).2 hn
  have hki : ∀ i, k i ≤ n / L - 1 := fun i => min_le_right _ _
  have hfit : ∀ i, (k i + 1) * L ≤ n := fun i => by
    have h1 := hki i
    exact (Nat.mul_le_mul_right L (by omega)).trans (Nat.div_mul_le_self n L)
  set f : (Fin 3 → Fin L) → (Fin 3 → ℤ) := fun t i => a₀ i + 1 + (k i * L : ℕ) + (t i : ℕ) with hf
  have hinj : Function.Injective f := fun t t' h => by
    funext i
    have h1 := congrFun h i
    simp only [hf] at h1
    exact Fin.ext (by omega)
  have hsub : Finset.univ.image f ⊆ QD.Lib.CubeBlocks.block3 a₀ n L k := by
    intro x hx
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hx
    have hb : ∀ i, a₀ i + 1 ≤ f t i ∧ f t i ≤ a₀ i + n := fun i => by
      have h1 := (t i).2
      have h2 := hfit i
      rw [Nat.add_one_mul] at h2
      simp only [hf]
      omega
    refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨fun i => (hb i).1, fun i => (hb i).2⟩, ?_⟩
    funext i
    have h1 := (t i).2
    have e : (f t i - a₀ i - 1).toNat = (t i : ℕ) + k i * L := by
      simp only [hf]
      omega
    change min ((f t i - a₀ i - 1).toNat / L) (n / L - 1) = k i
    rw [e, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt h1, zero_add, min_eq_left (hki i)]
  have h := Finset.card_le_card hsub
  rwa [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin] at h

/-- The groups of coordinates of side comparable to `J^{1+γ}`. -/
lemma exists_groups {a₀ : Fin 3 → ℤ} {n : ℕ} {J γ : ℝ} (hJ : 10 ≤ J) (hn : J ^ (90 : ℝ) ≤ n) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    ∃ Pgrp : Finpartition (cube a₀ n), ∀ Q ∈ Pgrp.parts, IsBox Q ∧
      (∀ x ∈ Q, ∀ y ∈ Q, (supDist x y : ℝ) ≤ 4 * J ^ (1 + γ)) ∧ (J ^ (1 + γ) / 4) ^ 3 ≤ (Q.card : ℝ) := by
  have hJ1 : 1 ≤ J := by linarith
  set R := J ^ (1 + γ) with hR
  have hR1 : 1 ≤ R := Real.one_le_rpow hJ1 (by linarith)
  set L := ⌈R⌉₊ with hLdef
  have hL : 0 < L := Nat.ceil_pos.2 (by linarith)
  have hLR : (L : ℝ) ≤ 2 * R := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ R by linarith)
    rw [← hLdef] at h
    linarith
  have hLn : L ≤ n := by
    have h1 : R ≤ J ^ 2 := by
      have h := Real.rpow_le_rpow_of_exponent_le hJ1 (show 1 + γ ≤ (2 : ℕ) by push_cast; linarith)
      rwa [Real.rpow_natCast] at h
    have h2 : J ^ 3 ≤ J ^ (90 : ℝ) := by
      have h := Real.rpow_le_rpow_of_exponent_le hJ1 (show ((3 : ℕ) : ℝ) ≤ 90 by norm_num)
      rwa [Real.rpow_natCast] at h
    have h3 : 2 * J ^ 2 ≤ J ^ 3 := by
      rw [pow_succ' J 2]
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    have h4 : (L : ℝ) ≤ n := by linarith
    exact_mod_cast h4
  refine ⟨QD.Lib.CubeBlocks.blocks a₀ n L, fun Q hQ => ⟨QD.Lib.CubeBlocks.isBox_blocks hL hLn Q hQ,
    fun x hx y hy => ?_, ?_⟩⟩
  · obtain ⟨u, hu, rfl⟩ := QD.Lib.CubeBlocks.mem_blocks.1 hQ
    obtain ⟨hxc, hxi⟩ := Finset.mem_filter.1 hx
    obtain ⟨hyc, hyi⟩ := Finset.mem_filter.1 hy
    have h := QD.Lib.CubeBlocks.supDist_le_of_block hL hLn hxc hyc (hxi.trans hyi.symm)
    have h' : (supDist x y : ℝ) ≤ 2 * L := by exact_mod_cast h
    linarith
  · have h := pow_three_le_card_block hL hLn Q hQ
    have h' : (L : ℝ) ^ 3 ≤ Q.card := by exact_mod_cast h
    refine le_trans (pow_le_pow_left₀ (by positivity) ?_ 3) h'
    have h5 : R ≤ L := Nat.le_ceil R
    linarith

/-! ### Small facts -/

lemma twoRes_conj_im (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) : (twoRes G Gᴴ x y).im = 0 := by
  have e : conj (twoRes G Gᴴ x y) = twoRes G Gᴴ x y := by
    change conj ((M : ℂ)⁻¹ * ∑ i, ∑ j, G (x, i) (y, j) * Gᴴ (y, j) (x, i)) =
      (M : ℂ)⁻¹ * ∑ i, ∑ j, G (x, i) (y, j) * Gᴴ (y, j) (x, i)
    simp only [map_mul, map_inv₀, map_natCast, map_sum, conjTranspose_apply, Complex.star_def, Complex.conj_conj,
      mul_comm]
  exact Complex.conj_eq_iff_im.1 e

lemma isBox_cube {a₀ : Fin 3 → ℤ} {n : ℕ} (hn : 1 ≤ n) : IsBox (cube a₀ n) :=
  ⟨fun i => a₀ i + 1, fun i => a₀ i + n, fun i => by
    change a₀ i + 1 ≤ a₀ i + (n : ℤ)
    omega, rfl⟩

/-- The `rpow` bound behind both differences: `C J^{2γ}(C_e J^{-a}) + 2 n^{-10} ≤ (|C| C_e + 2) J^{-b}`. -/
lemma difference_size {C Cev J γ a b : ℝ} {n : ℕ} (hJ : 1 ≤ J) (hCev : 0 ≤ Cev) (hab : 2 * γ + b ≤ a)
    (hb : b ≤ 900) (hn : J ^ (90 : ℝ) ≤ n) :
    C * J ^ (2 * γ) * (Cev * J ^ (-a)) + 2 * (n : ℝ) ^ (-10 : ℝ) ≤ (|C| * Cev + 2) * J ^ (-b) := by
  have hJ0 : 0 < J := by linarith
  have h1 : J ^ (2 * γ) * J ^ (-a) ≤ J ^ (-b) := by
    rw [← Real.rpow_add hJ0]
    exact Real.rpow_le_rpow_of_exponent_le hJ (by linarith)
  have h2 : (n : ℝ) ^ (-10 : ℝ) ≤ J ^ (-b) := by
    have h3 := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hJ0 _) hn (show (-10 : ℝ) ≤ 0 by norm_num)
    rw [← Real.rpow_mul hJ0.le] at h3
    exact h3.trans (Real.rpow_le_rpow_of_exponent_le hJ (by linarith))
  have h4 : C * J ^ (2 * γ) * (Cev * J ^ (-a)) ≤ |C| * Cev * J ^ (-b) := by
    have e : C * J ^ (2 * γ) * (Cev * J ^ (-a)) = C * Cev * (J ^ (2 * γ) * J ^ (-a)) := by ring
    rw [e]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self C) hCev) h1
      (mul_nonneg (Real.rpow_nonneg hJ0.le _) (Real.rpow_nonneg hJ0.le _)) (mul_nonneg (abs_nonneg _) hCev)
  linarith

/-! ### The conclusions on one input of the event -/

variable {cf : Cond} {a₀ : Fin 3 → ℤ} {n j : ℕ} {𝒢 : Finpartition (cube a₀ n)} {J E A a e C N₀ Cpr K : ℝ} {p : M9.Params}
  {Z : List ℂ} {H : Matrix (cube a₀ n × Fin M) (cube a₀ n × Fin M) ℂ}

/-- The transform at the energy is within `1/10` of the identity. -/
lemma norm_realT_le (hF : Facts (walkMatrix cf (cube a₀ n)) cf 𝒢 J E A a e C n j p Cpr N₀ Z H) :
    ‖realT (cellAverage 𝒢) (timeOf J) E (gsel (walkMatrix cf (cube a₀ n)) J E H) - 1‖ ≤ 1 / 10 := by
  have h := (hF.base.norm_T hF.near hF.near).1
  rwa [Tmat_real] at h

/-- **The real difference in `𝒰`** (proof of Lemma 14.22). -/
lemma concl_real (hvar : QD.M1Variational.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) (hn : 1 ≤ n)
    (hc : ∀ x j, cstar ≤ cf x j) (hF : Facts (walkMatrix cf (cube a₀ n)) cf 𝒢 J E A a e C n j p Cpr N₀ Z H)
    {b : ℝ} (hb : 0 ≤ b)
    (hreal : relNorm (energyForm (walkMatrix cf (cube a₀ n)) (tauOf J) 0)
      (Dreal (walkMatrix cf (cube a₀ n)) (cellAverage 𝒢) J E H) ≤ ENNReal.ofReal b) :
    let S := walkMatrix cf (cube a₀ n)
    let g := gsel S J E H
    let CC := realC S (cellAverage 𝒢) (timeOf J) E g (shiftedResolvent H S (timeOf J) (E : ℂ) g)
    relNorm (realU S (cellAverage 𝒢) (timeOf J) E g) (CC - CCᵀ) ≤ ENNReal.ofReal (2 * b) := by
  intro S g CC
  have es : 1 - timeOf J = tauOf J := hF.base.sizes.2.2.2.2.2.2
  rw [Dreal, Cmat_real] at hreal
  refine relNorm_le_of_form_lower hb (fun f => ?_) hreal
  have h := (form_lower hvar hc0 hc1 (isBox_cube hn) hc hF.base.degree hF.base.toWalk.time.2 (norm_realT_le hF) f).1
  rwa [es] at h

/-- **The mixed difference** (proof of Lemma 14.22). -/
lemma concl_mix (hF : Facts (walkMatrix cf (cube a₀ n)) cf 𝒢 J E A a e C n j p Cpr N₀ Z H) (hZ : ∀ z ∈ Z, 0 < z.im)
    {b : ℝ≥0∞} {z₁ z₂ : ℂ} (h₁ : z₁ ∈ Z) (h₂ : z₂ ∈ Z) {gZ : ℂ → cube a₀ n → ℂ}
    (hgZ : ∀ z ∈ Z, IsUpperSolution H (walkMatrix cf (cube a₀ n)) (timeOf J) z (gZ z))
    (hmix : relNorm (energyForm (walkMatrix cf (cube a₀ n)) (tauOf J) 0)
      (Dmix (walkMatrix cf (cube a₀ n)) (cellAverage 𝒢) J E z₁ z₂ H) ≤ b) :
    let S := walkMatrix cf (cube a₀ n)
    let g := gsel S J E H
    let X := twoRes (shiftedResolvent H S (timeOf J) z₁ (gZ z₁)) (shiftedResolvent H S (timeOf J) z₂ (gZ z₂))ᴴ
    let T := pairT (cellAverage 𝒢) (timeOf J) z₁ (conj z₂) (scStieltjes z₁) (scStieltjes (conj z₂)) (gZ z₁)
      (fun x => conj (gZ z₂ x))
    IsUnit (1 + (tauOf J : ℂ) • (X * (1 - cplx S))) ∧
      relNorm (energyForm S (tauOf J) 0)
        (comparisonC T (transfer S (tauOf J) X) -
          alphaTau (tauOf J) (specGap z₁ (conj z₂)) (vStarPair (scStieltjes z₁) (scStieltjes (conj z₂))) •
            diagonal (Tᵀ *ᵥ fun _ => 1) -
          realC S (cellAverage 𝒢) (timeOf J) E g (shiftedResolvent H S (timeOf J) (E : ℂ) g)) ≤ b := by
  intro S g X T
  have e₁ := hF.upper gZ hgZ z₁ h₁
  have e₂ := hF.upper gZ hgZ z₂ h₂
  have m₁ := mOf_upper (hZ z₁ h₁)
  have m₂ : conj (mOf z₂) = scStieltjes (conj z₂) := by
    rw [mOf_upper (hZ z₂ h₂), QD.Lib.Semicircle.scStieltjes_conj]
  have hX : X = Xmat S J H z₁ z₂ (gsel S J z₁ H) (gsel S J z₂ H) := by
    change twoRes _ _ = twoRes _ _
    rw [e₁, e₂]
  have hT : T = Tmat (cellAverage 𝒢) J z₁ z₂ (gsel S J z₁ H) (gsel S J z₂ H) := by
    change pairT _ _ _ _ _ _ _ _ = pairT _ _ _ _ _ _ _ _
    rw [e₁, e₂, m₁, m₂]
  refine ⟨by rw [hX]; exact (hF.pairs z₁ z₂ (Or.inr ⟨h₁, h₂⟩)).2, ?_⟩
  rw [Dmix, Cmat_real, Cmat, Amat, m₁, m₂, ← hT, ← hX] at hmix
  exact hmix

/-- The coefficient of (14.37) is nonnegative: a point mass has positive form. -/
lemma nonneg_of_event (hvar : QD.M1Variational.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) (hn : 2 ≤ n)
    (hc : ∀ x j, cstar ≤ cf x j) (hbox : IsBox (cube a₀ n))
    (hF : Facts (walkMatrix cf (cube a₀ n)) cf 𝒢 J E A a e C n j p Cpr N₀ Z H) (hj : j ≠ 0) : 0 ≤ e := by
  have es : 1 - timeOf J = tauOf J := hF.base.sizes.2.2.2.2.2.2
  have hτ : 0 < tauOf J := hF.base.sizes.2.2.2.2.1
  have hJ0 : 0 < J := hF.base.sizes.1
  obtain ⟨x⟩ : Nonempty (cube a₀ n) := by
    refine ⟨⟨fun i => a₀ i + 1, Finset.mem_Icc.2 ⟨le_rfl, fun i => ?_⟩⟩⟩
    change a₀ i + 1 ≤ a₀ i + (n : ℤ)
    omega
  have hx : IsSupportedInBox (J ^ (1.05 : ℝ)) (Pi.single x 1 : cube a₀ n → ℝ) := by
    refine ⟨x.1, fun y hy => ?_⟩
    have e : y = x := by
      by_contra h
      exact hy (Pi.single_eq_of_ne h _)
    rw [e, QD.Lib.Walk.supDist_self, Nat.cast_zero]
    exact Real.rpow_nonneg hJ0.le _
  have h := hF.supported hj _ hx
  have ec : (fun y => (((Pi.single x 1 : cube a₀ n → ℝ) y : ℝ) : ℂ)) = Pi.single x 1 := by
    funext y
    rcases eq_or_ne y x with rfl | hy
    · rw [Pi.single_eq_same, Pi.single_eq_same, Complex.ofReal_one]
    · rw [Pi.single_eq_of_ne hy, Pi.single_eq_of_ne hy, Complex.ofReal_zero]
  rw [ec] at h
  have h1 := (form_lower hvar hc0 hc1 hbox hc hF.base.degree hF.base.toWalk.time.2 (norm_realT_le hF) (Pi.single x 1)).1
  rw [es] at h1
  have h2 := energyForm_point_pos hc0 hc hF.base.degree hn hτ x
  have es' : star (Pi.single x 1 : cube a₀ n → ℂ) = Pi.single x 1 := by
    funext y
    rcases eq_or_ne y x with rfl | hy
    · rw [Pi.star_apply, Pi.single_eq_same, star_one]
    · rw [Pi.star_apply, Pi.single_eq_of_ne hy, star_zero]
  rw [es'] at h1 h2
  exact nonneg_of_mul_nonneg_left (le_trans (norm_nonneg _) h) (lt_of_lt_of_le (mul_pos (by norm_num) h2) h1)

/-! ### The two exceptional events -/

/-- The localization of `𝒞` and of `α_τ diag(Tᵗ𝟙)` of one pair under the replacement of one group. -/
def LocGood (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (J : ℝ) (n : ℕ) (Cf N₀ γ₄ : ℝ) (Pgrp : Finpartition Λ) (z z' : ℂ)
    (v v' : CubeDirection Λ M → ℝ) : Prop :=
  ∀ Q ∈ Pgrp.parts,
    let H := coordMatrix S v
    let H' := coordMatrix S (replaceCoords Q v v')
    Bnd S 𝒬 J n Cf N₀ γ₄ H z z' (gsel S J z H) (gsel S J z' H) →
    Bnd S 𝒬 J n Cf N₀ γ₄ H' z z' (gsel S J z H') (gsel S J z' H') →
      IsLocalizedWithin (enlargeSites Λ Q (J ^ (1 + γ₄ / 2))) ((n : ℝ) ^ (-100 : ℝ))
        (Cmat S 𝒬 J H z z' - Cmat S 𝒬 J H' z z') ∧
      IsLocalizedWithin (enlargeSites Λ Q (J ^ (1 + γ₄ / 2))) ((n : ℝ) ^ (-100 : ℝ))
        (Amat S 𝒬 J H z z' - Amat S 𝒬 J H' z z')

variable {Λ : Finset (Fin 3 → ℤ)} {S : Matrix Λ Λ ℝ} {𝒢 : Finpartition Λ} {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
  {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {w : Ω → CubeDirection Λ M → ℝ} {t : ℝ≥0}
  {Pgrp : Finpartition Λ} {Cf γ₄ cN c₁₀₀ CR D' Dout μ Cμ : ℝ}

lemma prob_le {n : ℕ} (hn : 1 ≤ (n : ℝ)) (h : cN ≤ c₁₀₀) (h0 : 0 ≤ c₁₀₀) :
    (n : ℝ) ^ (cN - D') + (n : ℝ) ^ (-D') ≤ 2 * (n : ℝ) ^ (c₁₀₀ - D') := by
  have h1 : (n : ℝ) ^ (cN - D') ≤ (n : ℝ) ^ (c₁₀₀ - D') := Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  have h2 : (n : ℝ) ^ (-D') ≤ (n : ℝ) ^ (c₁₀₀ - D') := Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  linarith

variable [IsProbabilityMeasure P]

/-- **The real difference**: it is large only with small probability. -/
lemma real_bad (hw : Measurable w) (hmap : P.map w = coordLaw Λ M t) (h : Env S cf 𝒢 J n γ₄ Cf N₀) (hM : 0 < M)
    (hsums : QD.M9SumsClaim.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) (hbox : IsBox Λ)
    (hc : ∀ x j, cstar ≤ cf x j) (hE : |E| < 2)
    (hRel : RelativeAt P w (energyForm S (tauOf J) 0) Pgrp n (J ^ (1 + γ₄)) (J ^ (1 + γ₄ / 2)) Cμ 7 c₁₀₀ CR D' Dout)
    (hμ : 0 ≤ μ) (hμC : μ ≤ Cμ) (hc3 : 3 ≤ c₁₀₀) (hcN : cN ≤ c₁₀₀) (Ev : Set Ω)
    (hEv : ∀ ω ∈ Ev, ∀ H', (H' = coordMatrix S (w ω) ∨ H' = (coordMatrix S (w ω))ᵀ) →
      Bnd S (cellAverage 𝒢) J n Cf N₀ γ₄ H' E E (gsel S J E H') (gsel S J E H') ∧
      ‖Dreal S (cellAverage 𝒢) J E H'‖ ≤ μ)
    (hPEv : P Evᶜ ≤ ENNReal.ofReal ((n : ℝ) ^ (-D')))
    (hloc : (P.prod P) {ωω | ¬ LocGood S (cellAverage 𝒢) J n Cf N₀ γ₄ Pgrp E E (w ωω.1) (w ωω.2)} ≤
      ENNReal.ofReal ((n : ℝ) ^ (cN - D') + (n : ℝ) ^ (-D'))) :
    P {ω | ω ∈ Ev ∧ ¬ relNorm (energyForm S (tauOf J) 0) (Dreal S (cellAverage 𝒢) J E (coordMatrix S (w ω))) ≤
        ENNReal.ofReal (CR * μ + 2 * (n : ℝ) ^ (-10 : ℝ))} ≤ ENNReal.ofReal ((n : ℝ) ^ (-Dout)) := by
  have hn1 : 1 ≤ (n : ℝ) := le_trans one_le_two h.two
  have hn : 1 ≤ n := by exact_mod_cast hn1
  have hM1 : 1 ≤ M := hM
  have hm := measM_coordMatrix (M := M) S
  have hh : ∀ v : CubeDirection Λ M → ℝ, (coordMatrix S v).IsHermitian := QD.Lib.CoordHerm.coordMatrix_herm S
  refine diff_bound hw hmap hn h.side hRel hμ hμC hc3
    (fun H => Bnd S (cellAverage 𝒢) J n Cf N₀ γ₄ H E E (gsel S J E H) (gsel S J E H))
    (Dreal S (cellAverage 𝒢) J E) (h.toWalk.measurableSet_bnd hM hm hh n Cf N₀ γ₄ E E) ?_
    (fun H hH hG => ?_) (fun H _ hG x y hxy => h.tail_Dreal hM1 hG x y hxy)
    (fun H hH hG => h.transpose_Dreal hM hH hG) Ev (fun ω hω => ?_) hPEv ?_
  · have hC := h.toWalk.meas_Cmat (𝒬 := cellAverage 𝒢) hM hm hh E E
    exact hC.sub fun i j => hC j i
  · obtain ⟨h1, h2, -⟩ := h.toWalk.sums_real hsums hc0 hc1 hbox hc hH hE hG.1
    have h3 : (Cmat S (cellAverage 𝒢) J H E E)ᵀᵀ = Cmat S (cellAverage 𝒢) J H E E := transpose_transpose _
    refine ⟨?_, ?_⟩
    · rw [Dreal, sub_mulVec, h1, h2, sub_self]
    · rw [Dreal, transpose_sub, h3, sub_mulVec, h1, h2, sub_self]
  · obtain ⟨h1, h2⟩ := hEv ω hω _ (Or.inl rfl)
    obtain ⟨h3, h4⟩ := hEv ω hω _ (Or.inr rfl)
    exact ⟨h1, h2, h3, h4⟩
  · refine le_trans (measure_mono ?_) (hloc.trans (ENNReal.ofReal_le_ofReal ?_))
    · intro ωω h' hg
      refine h' fun Q hQ h1 h2 => ?_
      have hC := (hg Q hQ h1 h2).1
      have e : Dreal S (cellAverage 𝒢) J E (coordMatrix S (w ωω.1)) -
          Dreal S (cellAverage 𝒢) J E (coordMatrix S (replaceCoords Q (w ωω.1) (w ωω.2))) =
          (Cmat S (cellAverage 𝒢) J (coordMatrix S (w ωω.1)) E E -
            Cmat S (cellAverage 𝒢) J (coordMatrix S (replaceCoords Q (w ωω.1) (w ωω.2))) E E) -
          (Cmat S (cellAverage 𝒢) J (coordMatrix S (w ωω.1)) E E -
            Cmat S (cellAverage 𝒢) J (coordMatrix S (replaceCoords Q (w ωω.1) (w ωω.2))) E E)ᵀ := by
        rw [Dreal, Dreal, transpose_sub]
        abel
      rw [e]
      refine isLocalizedWithin_mono (isLocalizedWithin_sub hC (QD.Lib.LocalizedTranspose.localized_transpose hC)) ?_
      have h0 : 0 ≤ (n : ℝ) ^ (-100 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
      linarith
    · refine (prob_le hn1 hcN (by linarith)).trans ?_
      exact mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- **The mixed difference**: it is large only with small probability. -/
lemma mix_bad (hw : Measurable w) (hmap : P.map w = coordLaw Λ M t) (h : Env S cf 𝒢 J n γ₄ Cf N₀) (hM : 0 < M)
    (hsums : QD.M9SumsClaim.Stmt) (hts : QD.M1TransfersumsClaim.Stmt) {cstar : ℝ} (hc0 : 0 < cstar)
    (hc1 : cstar ≤ 1 / 12) (hbox : IsBox Λ) (hc : ∀ x j, cstar ≤ cf x j) (hE : |E| < 2) {z₁ z₂ : ℂ} (hz₁ : 0 < z₁.im)
    (hz₂ : 0 < z₂.im) (hm₁ : 0 < (mOf z₁).im) (hm₂ : 0 < (mOf z₂).im)
    (hRel : RelativeAt P w (energyForm S (tauOf J) 0) Pgrp n (J ^ (1 + γ₄)) (J ^ (1 + γ₄ / 2)) Cμ 7 c₁₀₀ CR D' Dout)
    (hμ : 0 ≤ μ) (hμC : μ ≤ Cμ) (hc3 : 3 ≤ c₁₀₀) (hcN : cN ≤ c₁₀₀) (Ev : Set Ω)
    (hEv : ∀ ω ∈ Ev, ∀ H', (H' = coordMatrix S (w ω) ∨ H' = (coordMatrix S (w ω))ᵀ) →
      (Bnd S (cellAverage 𝒢) J n Cf N₀ γ₄ H' E E (gsel S J E H') (gsel S J E H') ∧
        Bnd S (cellAverage 𝒢) J n Cf N₀ γ₄ H' z₁ z₂ (gsel S J z₁ H') (gsel S J z₂ H')) ∧
      ‖Dmix S (cellAverage 𝒢) J E z₁ z₂ H'‖ ≤ μ)
    (hPEv : P Evᶜ ≤ ENNReal.ofReal ((n : ℝ) ^ (-D')))
    (hloc : (P.prod P) {ωω | ¬ LocGood S (cellAverage 𝒢) J n Cf N₀ γ₄ Pgrp E E (w ωω.1) (w ωω.2)} ≤
      ENNReal.ofReal ((n : ℝ) ^ (cN - D') + (n : ℝ) ^ (-D')))
    (hloc' : (P.prod P) {ωω | ¬ LocGood S (cellAverage 𝒢) J n Cf N₀ γ₄ Pgrp z₁ z₂ (w ωω.1) (w ωω.2)} ≤
      ENNReal.ofReal ((n : ℝ) ^ (cN - D') + (n : ℝ) ^ (-D'))) :
    P {ω | ω ∈ Ev ∧ ¬ relNorm (energyForm S (tauOf J) 0)
        (Dmix S (cellAverage 𝒢) J E z₁ z₂ (coordMatrix S (w ω))) ≤
        ENNReal.ofReal (CR * μ + 2 * (n : ℝ) ^ (-10 : ℝ))} ≤ ENNReal.ofReal ((n : ℝ) ^ (-Dout)) := by
  have hn1 : 1 ≤ (n : ℝ) := le_trans one_le_two h.two
  have hn : 1 ≤ n := by exact_mod_cast hn1
  have hM1 : 1 ≤ M := hM
  have hm := measM_coordMatrix (M := M) S
  have hh : ∀ v : CubeDirection Λ M → ℝ, (coordMatrix S v).IsHermitian := QD.Lib.CoordHerm.coordMatrix_herm S
  refine diff_bound hw hmap hn h.side hRel hμ hμC hc3
    (fun H => Bnd S (cellAverage 𝒢) J n Cf N₀ γ₄ H E E (gsel S J E H) (gsel S J E H) ∧
      Bnd S (cellAverage 𝒢) J n Cf N₀ γ₄ H z₁ z₂ (gsel S J z₁ H) (gsel S J z₂ H))
    (Dmix S (cellAverage 𝒢) J E z₁ z₂) ((h.toWalk.measurableSet_bnd hM hm hh n Cf N₀ γ₄ E E).inter
      (h.toWalk.measurableSet_bnd hM hm hh n Cf N₀ γ₄ z₁ z₂)) ?_
    (fun H hH hG => h.zero_Dmix hsums hts hc0 hc1 hbox hc hH hE hz₁ hz₂ hm₁ hm₂ hG.1 hG.2)
    (fun H _ hG x y hxy => h.tail_Dmix hM1 hG.1 hG.2 x y hxy)
    (fun H hH hG => h.transpose_Dmix hM hH hG.1 hG.2) Ev (fun ω hω => ?_) hPEv ?_
  · exact ((h.toWalk.meas_Cmat (𝒬 := cellAverage 𝒢) hM hm hh z₁ z₂).sub
      (h.toWalk.meas_Amat hM hm hh z₁ z₂)).sub (h.toWalk.meas_Cmat hM hm hh E E)
  · obtain ⟨h1, h2⟩ := hEv ω hω _ (Or.inl rfl)
    obtain ⟨h3, h4⟩ := hEv ω hω _ (Or.inr rfl)
    exact ⟨h1, h2, h3, h4⟩
  · have h0 : 0 ≤ (n : ℝ) ^ (-100 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hsub : {ωω : Ω × Ω | ¬ ∀ Q ∈ Pgrp.parts,
        (fun H => Bnd S (cellAverage 𝒢) J n Cf N₀ γ₄ H E E (gsel S J E H) (gsel S J E H) ∧
          Bnd S (cellAverage 𝒢) J n Cf N₀ γ₄ H z₁ z₂ (gsel S J z₁ H) (gsel S J z₂ H)) (coordMatrix S (w ωω.1)) →
        (fun H => Bnd S (cellAverage 𝒢) J n Cf N₀ γ₄ H E E (gsel S J E H) (gsel S J E H) ∧
          Bnd S (cellAverage 𝒢) J n Cf N₀ γ₄ H z₁ z₂ (gsel S J z₁ H) (gsel S J z₂ H))
          (coordMatrix S (replaceCoords Q (w ωω.1) (w ωω.2))) →
        IsLocalizedWithin (enlargeSites Λ Q (J ^ (1 + γ₄ / 2))) (7 * (n : ℝ) ^ (-100 : ℝ))
          (Dmix S (cellAverage 𝒢) J E z₁ z₂ (coordMatrix S (w ωω.1)) -
            Dmix S (cellAverage 𝒢) J E z₁ z₂ (coordMatrix S (replaceCoords Q (w ωω.1) (w ωω.2))))} ⊆
        {ωω | ¬ LocGood S (cellAverage 𝒢) J n Cf N₀ γ₄ Pgrp E E (w ωω.1) (w ωω.2)} ∪
          {ωω | ¬ LocGood S (cellAverage 𝒢) J n Cf N₀ γ₄ Pgrp z₁ z₂ (w ωω.1) (w ωω.2)} := by
      intro ωω h'
      by_contra hcon
      rw [Set.mem_union, not_or, Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_not, not_not] at hcon
      refine h' fun Q hQ h1 h2 => ?_
      have hC0 := (hcon.1 Q hQ h1.1 h2.1).1
      obtain ⟨hC, hA⟩ := hcon.2 Q hQ h1.2 h2.2
      have e : Dmix S (cellAverage 𝒢) J E z₁ z₂ (coordMatrix S (w ωω.1)) -
          Dmix S (cellAverage 𝒢) J E z₁ z₂ (coordMatrix S (replaceCoords Q (w ωω.1) (w ωω.2))) =
          ((Cmat S (cellAverage 𝒢) J (coordMatrix S (w ωω.1)) z₁ z₂ -
              Cmat S (cellAverage 𝒢) J (coordMatrix S (replaceCoords Q (w ωω.1) (w ωω.2))) z₁ z₂) -
            (Amat S (cellAverage 𝒢) J (coordMatrix S (w ωω.1)) z₁ z₂ -
              Amat S (cellAverage 𝒢) J (coordMatrix S (replaceCoords Q (w ωω.1) (w ωω.2))) z₁ z₂)) -
          (Cmat S (cellAverage 𝒢) J (coordMatrix S (w ωω.1)) E E -
            Cmat S (cellAverage 𝒢) J (coordMatrix S (replaceCoords Q (w ωω.1) (w ωω.2))) E E) := by
        rw [Dmix, Dmix]
        abel
      rw [e]
      exact isLocalizedWithin_mono (isLocalizedWithin_sub (isLocalizedWithin_sub hC hA) hC0) (by linarith)
    refine le_trans (measure_mono hsub) (le_trans (measure_union_le _ _) ?_)
    refine le_trans (add_le_add hloc hloc') ?_
    have hp := prob_le (D' := D') hn1 hcN (show 0 ≤ c₁₀₀ by linarith)
    have hnn : 0 ≤ (n : ℝ) ^ (cN - D') + (n : ℝ) ^ (-D') :=
      add_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    rw [← ENNReal.ofReal_add hnn hnn]
    refine ENNReal.ofReal_le_ofReal ?_
    linarith

/-! ### The lemma -/

/-- Repackaging of the single-parameter bounds in the form of Lemma 14.10 for the case of two upper parameters. -/
lemma single_of_bounds {P₁ P₂ P₃ P₄ P₅ Q R C : Prop} (h : P₁ ∧ P₂ ∧ P₃ ∧ P₄ ∧ P₅ ∧ Q) (hQR : Q → R) :
    P₁ ∧ P₂ ∧ P₃ ∧ P₄ ∧ P₅ ∧ (false = true → C) ∧ (false = false → R) :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun hc => Bool.noConfusion hc, fun _ => hQR h.2.2.2.2.2⟩

lemma and_of_bounds {A A' B B' C D : Prop} (h : A ∧ B ∧ C ∧ D) (hA : A → A') (hB : B → B') : A' ∧ B' ∧ C ∧ D :=
  ⟨hA h.1, hB h.2.1, h.2.2.1, h.2.2.2⟩

lemma entrywiseConj_eq_transpose {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (h : H.IsHermitian) : entrywiseConj H = Hᵀ := by
  ext i j
  exact h.apply j i

/-- The event's requirements hold at the input and at its transpose. -/
lemma clauses_of_event [Nonempty Λ] {S : Matrix Λ Λ ℝ} {p : M9.Params} {Cpr Cemp J E a e C ε N : ℝ} {n j : ℕ}
    {𝒢 : Finpartition Λ} {Z : List ℂ} {H H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (h : M9Event S p Cpr Cemp J n j E 𝒢 Z a e C ε N H) (hH' : H' = H ∨ H' = Hᵀ) :
    M9EventClauses S p Cpr Cemp J n j E 𝒢 Z a e C ε N H' := by
  rcases hH' with rfl | rfl
  · exact h.1
  · have h2 := h.2
    rwa [entrywiseConj_eq_transpose h.1.1] at h2

/-- A grid whose cells have at most `3ℓ` sites per side, `6ℓ ≤ J`, has cells of diameter at most `J`. -/
lemma cellAverage_range {ℓ : ℕ} {𝒢 : Finpartition Λ} (h𝒢 : IsGridOfLevel ℓ Λ 𝒢) (hℓ : 0 < ℓ) {J : ℝ}
    (hJ : 6 * (ℓ : ℝ) ≤ J) (x y : Λ) (h : cellAverage 𝒢 x y ≠ 0) : (supDist x.1 y.1 : ℝ) ≤ J := by
  have hy : y.1 ∈ 𝒢.part x.1 := by
    have e : 𝒢.part x.1 = 𝒢.part y.1 := by
      by_contra hc
      exact h (by
        rw [cellAverage]
        exact ite_eq_right hc)
    rw [e]
    exact 𝒢.mem_part y.2
  obtain ⟨-, -, -, hd⟩ := cells_of_grid h𝒢 hℓ _ (𝒢.part_mem.2 x.2)
  have h1 : (supDist x.1 y.1 : ℝ) ≤ 3 * ℓ := by exact_mod_cast hd x.1 (𝒢.mem_part x.2) y.1 hy
  have h2 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
  linarith

/-- **Lemma 14.22.** -/
theorem proof : QD.M1Sums.Stmt → QD.M1Variational.Stmt → QD.M1Walk.Stmt → QD.M9Base.Stmt → QD.M9Full.Stmt →
    QD.M9Locality.Stmt → QD.M9Relative.Stmt → QD.M9Symmetric.Stmt → QD.M1TransfersumsClaim.Stmt → QD.M9EventClaim.Stmt →
    QD.M9MultiplierClaim.Stmt → QD.M9SumsClaim.Stmt → QD.M9WalkClaim.Stmt → QD.M9Realrelative.Stmt := by
  intro _ hvar hwalk _ _ hloc hrel hsym hts hevent hmult hsums _ a b ha hab hb cstar hc0 hc1
  set A : ℝ := max |a| |b| with hAdef
  have hA0 : 0 ≤ A := le_trans (abs_nonneg a) (le_max_left _ _)
  have hA2 : A < 2 := max_lt (abs_lt.2 ⟨ha, hab.trans_lt hb⟩) (abs_lt.2 ⟨ha.trans_le hab, hb⟩)
  have hAmem : ∀ x ∈ Set.Icc a b, |x| ≤ A := fun x hx => abs_le_max_abs_abs hx.1 hx.2
  set Eb : ℝ := (3 + A / 2) / 2 with hEbdef
  set g₀ : ℝ := (1 - A / 2) / 2 with hgdef
  have hg : 0 < g₀ := by rw [hgdef]; linarith
  have hEb0 : 0 ≤ Eb := by rw [hEbdef]; linarith
  have hEb2 : Eb < 2 := by rw [hEbdef]; linarith
  have hEg : 1 + A / 2 + g₀ = Eb := by rw [hEbdef, hgdef]; ring
  obtain ⟨hk, hk4, -, -, -, h4⟩ := kappa_facts hEb0 hEb2
  obtain ⟨Cpr1, Cb1, he⟩ := hevent a b ha hab hb cstar hc0 hc1
  obtain ⟨Cpr2, Cb2, hl⟩ := hloc a b ha hab hb cstar hc0 hc1
  obtain ⟨Cpr3, Cb3, hr⟩ := hrel a b ha hab hb cstar hc0 hc1
  refine ⟨max (max Cpr1 Cpr2) (max Cpr3 0), max (max Cb1 Cb2) (max Cb3 0), fun Cpr Cbulk hCpr hCbulk => ?_⟩
  have hCpr0 : 0 ≤ Cpr := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hCpr
  have hCb0 : 0 ≤ Cbulk := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hCbulk
  obtain ⟨ν1, γ1, hν1, hγ1, he⟩ := he Cpr Cbulk (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hCpr)
    (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hCbulk)
  obtain ⟨ν2, γ2, hν2, hγ2, hl⟩ := hl Cpr Cbulk (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hCpr)
    (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hCbulk)
  obtain ⟨ν3, γ3, hν3, hγ3, hr⟩ := hr Cpr Cbulk (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hCpr)
    (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hCbulk)
  refine ⟨min (min ν1 ν2) (min ν3 1), min (min γ1 γ2) γ3, lt_min (lt_min hν1 hν2) (lt_min hν3 one_pos),
    lt_min (lt_min hγ1 hγ2) hγ3, ?_⟩
  obtain ⟨E1, q1, m1, he⟩ := he
  obtain ⟨E2, q2, m2, hl⟩ := hl
  obtain ⟨E3, q3, m3, hr⟩ := hr
  refine ⟨fun x y z => max (max (E1 x y z) (E2 x y z)) (E3 x y z), fun x => max (max (q1 x) (q2 x)) (q3 x),
    fun x => max (max (m1 x) (m2 x)) (m3 x), ?_⟩
  intro p hp hk1 hk2 hk3 hk4' hν hγ Cemp hCemp hq hqm hm
  have hν' := le_min_iff.1 hν
  have hνa := le_min_iff.1 hν'.1
  have hνb := le_min_iff.1 hν'.2
  have hγ' := le_min_iff.1 hγ
  have hγa := le_min_iff.1 hγ'.1
  have hCa := max_le_iff.1 hCemp
  have hCb := max_le_iff.1 hCa.1
  have hqa := max_le_iff.1 hq
  have hqb := max_le_iff.1 hqa.1
  have hma := max_le_iff.1 hm
  have hmb := max_le_iff.1 hma.1
  obtain ⟨Ne, he⟩ := he p hp hk1 hk2 hk3 hk4' hνa.1 hγa.1 Cemp hCb.1 hqb.1 hqm hmb.1
  have hl := hl p hp hk1 hk2 hk3 hk4' hνa.2 hγa.2 Cemp hCb.2 hqb.2 hqm hmb.2 Eb hEb0 hEb2 1 7 (Cfac Eb) (p.B ^ 3) 100
  have hr := hr p hp hk1 hk2 hk3 hk4' hνb.1 hγ'.2 Cemp hCa.2 hqa.2 hqm hma.2
  obtain ⟨Nl, cN, Jl, hl⟩ := hl
  have hpa := hp
  obtain ⟨hν0, -, -, hb3, hq0, -, -, -, -, -, -, hγ20, hBm, hγ40, hγ4s⟩ := hpa
  have hB2 : 2 ≤ p.B := by
    have h1 : 1000 * p.b₃ < p.B := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hBm
    have h2 : (26000 * 10 ^ 16 : ℝ) < p.b₃ := hb3
    linarith
  have hB0 : 0 ≤ p.B := le_trans two_pos.le hB2
  have hq₀ : 0 ≤ p.q₀ := by
    obtain ⟨k, hk'⟩ := hk1
    have h1 : 0 ≤ max p.qStar p.m := le_trans (by rw [hk']; exact Nat.cast_nonneg _) (le_max_left _ _)
    have h2 : (0 : ℝ) ≤ 10 ^ 13 * (1 + max p.qStar p.m) := mul_nonneg (by positivity) (by linarith)
    linarith
  have hγ30 : 0 < p.γ₃ := by
    unfold M9.Params.γ₃
    have h1 : (0 : ℝ) < 1 / (10 * p.B) := div_pos one_pos (by linarith)
    exact mul_pos (by norm_num) (lt_min hγ20 (lt_min h1 (by norm_num)))
  have hγ31 : p.γ₃ ≤ 1 / 100 := by
    have h1 : min p.γ₂ (min (1 / (10 * p.B)) 0.1) ≤ 0.1 := le_trans (min_le_right _ _) (min_le_right _ _)
    unfold M9.Params.γ₃
    linarith
  have hγ4a : p.γ₄ < p.γ₃ / 100 := lt_of_lt_of_le hγ4s (min_le_left _ _)
  have h2γ : 2 * p.γ₄ ≤ p.γ₃ := by linarith
  set N₀ := max Nl 150 with hN₀
  refine ⟨max Ne N₀, fun N hN => ?_⟩
  obtain ⟨Cev1, he⟩ := he N (le_trans (le_max_left _ _) hN)
  refine ⟨max Cev1 1, fun Cev hCev => ?_⟩
  have hCev0 : 0 ≤ Cev := le_trans zero_le_one (le_trans (le_max_right _ _) hCev)
  set c₁₀₀ := max cN 3 with hc100
  obtain ⟨CR, JR, hr⟩ := hr Cev 4 7 c₁₀₀ (by norm_num)
  obtain ⟨Cs, J2, hCs, hs2⟩ := step2 hsym hmult hwalk hc0 hc1 hEb0 hEb2 2 zero_le_two
  have hCf : 0 ≤ Cfac Eb := by
    have h1 : 0 ≤ 2 / kappa Eb := div_nonneg two_pos.le hk.le
    have h2 : 0 ≤ 64 / (4 - Eb ^ 2) := div_nonneg (by norm_num) h4.le
    unfold Cfac
    linarith
  obtain ⟨Jt, ht⟩ := exists_comparison_tail hγ40 (p.B ^ 3) (Cfac Eb) hCf
  set K : ℝ := |CR| * Cev + 2 with hKdef
  have hK0 : 0 ≤ K := add_nonneg (mul_nonneg (abs_nonneg _) hCev0) two_pos.le
  set Crr : ℝ := 4 * K + Cev + Cs with hCrr
  refine ⟨Crr, 1 / 4, by norm_num, fun ε hε hε4 CG => ?_⟩
  obtain ⟨Dm, he⟩ := he Cev (le_trans (le_max_left _ _) hCev) CG
  refine ⟨max Dm 0, fun D₀ hD₀ Ca Ce => ?_⟩
  obtain ⟨Draw0, he⟩ := he D₀ (le_trans (le_max_left _ _) hD₀)
  obtain ⟨D'0, hr⟩ := hr (D₀ + 5)
  set Draw := max Draw0 D'0 with hDraw
  obtain ⟨M₀e, he⟩ := he Draw (le_max_left _ _) Ca (max Ce 0) (le_max_right _ _) ε hε
  obtain ⟨Jstar, hJstar⟩ := eventually_atTop.1
    (eventually_goodLen (Cev := Cev) hB0 hk hg (max (max Jl JR) (max J2 Jt)))
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.1 (eventually_goodOrbital (A := Eb) hB2 hγ30 hk hg Ca Ce Cbulk Jstar)
  obtain ⟨M₂, hM₂⟩ : ∃ M₂ : ℕ, ∀ M, M₂ ≤ M → Ce < 0 → ∀ j, 2 ≤ j → ∀ Jm J : ℝ,
      Real.exp ((M : ℝ) ^ Numbers.lengthExp) ≤ Jm → Real.exp ((M : ℝ) ^ Numbers.lengthExp) ≤ J →
      errorBoundE M p.B Ce p.γ₃ (j - 1) + Cev * (Jm ^ (-0.1 : ℝ) + J ^ (-0.2 : ℝ)) < 0 := by
    by_cases h : Ce < 0
    · obtain ⟨M₂, hM₂⟩ := eventually_atTop.1 (eventually_supported_neg (γ₃ := p.γ₃) (one_le_two.trans hB2) h hCev0)
      exact ⟨M₂, fun M hM _ => hM₂ M hM⟩
    · exact ⟨0, fun M _ h' => absurd h' h⟩
  refine ⟨5, max M₀e (max M₁ M₂), fun M hM c hc hdeg Ω mΩ P ℱ W hW j hIH Λ _ n E 𝒢 Z hdat => ?_⟩
  have hM' := max_le_iff.1 (le_trans (le_max_right _ _) hM)
  have hG := hM₁ M hM'.1
  have hdat' := hdat
  obtain ⟨⟨a₀, rfl⟩, hn90, hnB, hEI, hgrid, hZlen, η, hη1, hη2, hZ⟩ := hdat
  intro S J Jm s τ 𝒬 aj ej Concl
  have hJx : Real.exp ((M : ℝ) ^ Numbers.lengthExp) ≤ J :=
    QD.Lib.BulkInterval.lengthJ_zero_le (one_le_two.trans hB2) j
  have hJmx : Real.exp ((M : ℝ) ^ Numbers.lengthExp) ≤ Jm :=
    QD.Lib.BulkInterval.lengthJ_zero_le (one_le_two.trans hB2) (j - 1)
  have hJG := hJstar J (hG.length.trans hJx)
  have hJmG := hJstar Jm (hG.length.trans hJmx)
  have hJ10 := hJG.ten
  have hJ1 : 1 ≤ J := le_trans (by norm_num) hJ10
  have hJ0 : 0 < J := lt_of_lt_of_le one_pos hJ1
  have hJm1 : 1 ≤ Jm := le_trans (by norm_num) hJmG.ten
  have hJl : Jl ≤ J := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hJG.above
  have hJR : JR ≤ J := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hJG.above
  have hJ2 : J2 ≤ J := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hJG.above
  have hJt : Jt ≤ J := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hJG.above
  have hn90' : J ^ (90 : ℝ) ≤ n := hn90
  have hpow : ∀ x : ℝ, x ≤ 90 → J ^ x ≤ n := fun x hx => (Real.rpow_le_rpow_of_exponent_le hJ1 hx).trans hn90'
  have hJn : J ≤ n := by
    have h := hpow 1 (by norm_num)
    rwa [Real.rpow_one] at h
  have hn2 : (2 : ℝ) ≤ n := le_trans (by linarith) hJn
  have hn2' : 2 ≤ n := by exact_mod_cast hn2
  have hn1' : 1 ≤ n := le_trans one_le_two hn2'
  have hMJ : (M : ℝ) ≤ J := hG.le_length.trans hJx
  have hlog : Real.log ((n : ℝ) + M) ≤ J ^ ((10 : ℝ) ^ (-16 : ℤ)) := by
    have hMn : (M : ℝ) ≤ n := hMJ.trans hJn
    have h1 : (n : ℝ) + M ≤ 2 * J ^ (p.B ^ 3) := by
      have h := hnB
      change (n : ℝ) ≤ J ^ (p.B ^ 3) at h
      linarith
    have h2 := Real.log_le_log (show (0 : ℝ) < n + M by positivity) h1
    rw [Real.log_mul two_ne_zero (Real.rpow_pos_of_pos hJ0 _).ne', Real.log_rpow hJ0] at h2
    exact h2.trans hJG.logs
  have hJ10g : J ^ (-10 : ℝ) ≤ g₀ / 2 := hJG.near
  have hE1 : |E| ≤ 1 + A / 2 + g₀ / 2 := by
    refine (QD.Lib.BulkInterval.abs_le_of_mem_intervalJ hab hAmem hEI).trans (add_le_add le_rfl ?_)
    exact (QD.Lib.BulkInterval.bulkEnlargement_le hB2 hCb0 j hG.half).trans hG.bulk
  have hEle : |E| ≤ Eb := hE1.trans (by linarith)
  have hE2 : |E| < 2 := hEle.trans_lt hEb2
  have hη0 : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos (lt_of_lt_of_le two_pos hn2) _) hη1
  have hparams : ∀ z ∈ Z, 0 < z.im ∧ z.im ≤ J ^ (-10 : ℝ) ∧ |z.re - E| ≤ J ^ (-10 : ℝ) ∧ |z.re| ≤ Eb := by
    intro z hz
    obtain ⟨him, hre⟩ := hZ z hz
    have hre' : |z.re - E| ≤ J ^ (-10 : ℝ) := hre
    refine ⟨by rw [him]; exact hη0, by rw [him]; exact hη2, hre', ?_⟩
    have h1 := abs_sub_abs_le_abs_sub z.re E
    linarith
  have haj : aj ≤ kappa Eb / 20 := by
    change (if j = 0 then _ else _) ≤ _
    split_ifs
    · exact hG.initial
    · have h1 := hG.errorA (j - 1)
      have h2 := hJmG.fast
      have h3 := hJG.slow
      rw [mul_add]
      linarith
  have hsizes : Sizes (cube a₀ n) M c 𝒢 J E Eb aj ε N N₀ Cpr n p Z :=
    { nonneg := fun x j => hc0.le.trans (hc x j), degree := hdeg, large := hJ1, side := ⟨a₀, rfl⟩, many := hn90'
      orbital := hG.pos, orbital_le := hMJ, energy := hEle, nonneg_A := hEb0, bulk := hEb2, small := hJG.five
      nu := ⟨hν0, hνb.2⟩, order := hq₀, Cpr_nonneg := hCpr0, grid := hgrid, rms_le := haj
      same_small := ⟨hG.same, hG.same'⟩, eps := hε4, tail := le_trans (le_max_right _ _) hN, params := hparams }
  -- a negative `C_𝖾` at a level `j ≥ 2`: the event is empty
  by_cases hvac : Ce < 0 ∧ 2 ≤ j
  · refine (measure_mono (t := (∅ : Set Ω)) ?_).trans (by simp)
    rintro ω ⟨hω, -⟩
    have F := facts_of_event (H := hermitianBM S W s.toNNReal ω) rfl hsizes (clauses_of_event hω (Or.inl rfl))
    have h0 := nonneg_of_event hvar hc0 hc1 hn2' hc (isBox_cube hn1') F (by omega)
    have hej : ej = errorBoundE M p.B Ce p.γ₃ (j - 1) + Cev * (Jm ^ (-0.1 : ℝ) + J ^ (-0.2 : ℝ)) :=
      ite_eq_right (show j ≠ 0 by omega)
    exact absurd h0 (not_le.2 (lt_of_eq_of_lt hej (hM₂ M hM'.2 hvac.1 j hvac.2 Jm J hJmx hJx)))
  have hsign : 0 ≤ Ce ∨ j ≤ 1 := by
    rcases le_or_gt 0 Ce with h | h
    · exact Or.inl h
    · exact Or.inr (by_contra fun h' => hvac ⟨h, by omega⟩)
  have hIH' : InductionHypothesis (Set.Icc a b) Cpr p.ν₀ Cemp p.q₀ p.B p.γ₃ CG Cbulk Ca (max Ce 0) D₀ M c P W j := by
    intro i hi Λ' n' E' 𝒢' Z' hd
    rw [errorBoundE_max_zero (hsign.imp_right fun h => by omega)]
    exact hIH i hi Λ' n' E' 𝒢' Z' hd
  have hev := he M (le_trans (le_max_left _ _) hM) c hc hdeg Ω mΩ P ℱ W hW j hIH' (cube a₀ n) n E 𝒢 Z hdat'
  dsimp only at hev
  rw [errorBoundE_max_zero (hsign.imp_right fun h => by omega)] at hev
  change P {ω | ¬ M9Event S p Cpr Cemp J n j E 𝒢 Z aj ej Cev ε N
    (hermitianBM S W s.toNNReal ω)} ≤ ENNReal.ofReal ((n : ℝ) ^ (-Draw)) at hev
  obtain ⟨hw, hmap⟩ := QD.Lib.CoordLaw.map_coords hW s.toNNReal
  have : IsProbabilityMeasure P := hW.1
  set w : Ω → CubeDirection (cube a₀ n) M → ℝ := fun ω ι => W ι.toLattice s.toNNReal ω with hwdef
  set Ev : Set Ω := {ω | M9Event S p Cpr Cemp J n j E 𝒢 Z aj ej Cev ε N (coordMatrix S (w ω))} with hEvdef
  have hPEv : P Evᶜ ≤ ENNReal.ofReal ((n : ℝ) ^ (-Draw)) := hev
  have hF : ∀ ω ∈ Ev, ∀ H, (H = coordMatrix S (w ω) ∨ H = (coordMatrix S (w ω))ᵀ) →
      Facts S c 𝒢 J E Eb aj ej Cev n j p Cpr N₀ Z H := fun ω hω H hH =>
    facts_of_event rfl hsizes (clauses_of_event hω hH)
  have hBnd : ∀ ω ∈ Ev, ∀ H, (H = coordMatrix S (w ω) ∨ H = (coordMatrix S (w ω))ᵀ) → ∀ z z', IsPair E Z z z' →
      Bnd S 𝒬 J n (Cfac Eb) N₀ p.γ₄ H z z' (gsel S J z H) (gsel S J z' H) := by
    intro ω hω H hH z z' hz
    have F := hF ω hω H hH
    have hmem : ∀ y y', (y = z ∨ y = z') → (y' = z ∨ y' = z') → IsPair E Z y y' := by
      intro y y' hy hy'
      rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine Or.inl ⟨?_, ?_⟩
        · rcases hy with rfl | rfl <;> assumption
        · rcases hy' with rfl | rfl <;> assumption
      · refine Or.inr ⟨?_, ?_⟩
        · rcases hy with rfl | rfl <;> assumption
        · rcases hy' with rfl | rfl <;> assumption
    have hnear : ∀ y, (y = z ∨ y = z') → Near S J E n N₀ p.γ₄ (kappa Eb) H y := by
      intro y hy
      rcases hmem y y hy hy with ⟨h1, -⟩ | ⟨h1, -⟩
      · rw [h1]
        exact F.near
      · exact F.nearZ y h1
    exact F.base.bnd F.near (hnear z (Or.inl rfl)) (hnear z' (Or.inr rfl))
      fun y y' hy hy' => F.pairs y y' (hmem y y' hy hy')
  have hcells : 6 * (ellOf J : ℝ) ≤ J := hJG.cells
  have hℓ : 0 < ellOf J := Nat.ceil_pos.2 (Real.rpow_pos_of_pos hJ0 _)
  have hcard : (cube a₀ n).card = n ^ 3 := by
    rw [← Fintype.card_coe]
    exact QD.Lib.SiteFacts.card_of_isCubeOfSide ⟨a₀, rfl⟩
  have hwalkJ : Walk S c J := ⟨rfl, hsizes.nonneg, hdeg, hJ1⟩
  have hτ : 0 < tauOf J ∧ tauOf J ≤ 1 :=
    ⟨Real.rpow_pos_of_pos hJ0 _, Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num)⟩
  have henv : Env S c 𝒢 J n p.γ₄ (Cfac Eb) N₀ := by
    refine ⟨hwalkJ, ⟨a₀, rfl⟩, hn2, le_max_right _ _, cellAverage_range hgrid hℓ hcells,
      Real.one_le_rpow hJ1 (by linarith), fun T X hT hTr hX hu hV htail x y hxy => ?_⟩
    obtain ⟨-, -, -, hSn, -⟩ := QD.Lib.Walk.walkMatrix_facts (cf := c) (Λ := cube a₀ n) hsizes.nonneg hdeg
    exact ht J hJt (cube a₀ n) n hJn hnB hcard S hSn (fun u v h => by
      exact_mod_cast QD.Lib.Walk.supDist_le_one_of_walkMatrix_ne_zero u v fun h0 => h (by
        rw [cplx, map_apply, show S u v = 0 from h0, Complex.ofReal_zero]))
      (tauOf J) hτ.1.le hτ.2 T X hT hTr hX hu hV htail x y hxy
  obtain ⟨Pg, hPg⟩ := exists_groups (a₀ := a₀) (γ := p.γ₄) hJ10 hn90' hγ40.le (by linarith)
  have hRel : RelativeAt P w (energyForm S (tauOf J) 0) Pg n (J ^ (1 + p.γ₄)) (J ^ (1 + p.γ₄ / 2)) Cev 7 c₁₀₀
      (CR * J ^ (2 * p.γ₄)) Draw (D₀ + 5) := fun Y μ hμ0 hμ hYm hYz hYl =>
    hr Draw (le_max_right _ _) J hJR n M (hpow 80 (by norm_num)) hMJ hlog c hc hdeg Ω mΩ P ℱ W hW (cube a₀ n)
      ⟨a₀, rfl⟩ Pg hPg Y μ hμ0 hμ hYm hYz hYl
  have hl' := hl Draw J hJl n M (hpow 80 (by norm_num)) hMJ hlog c hc hdeg Ω mΩ P ℱ W hW (cube a₀ n) ⟨a₀, rfl⟩ 𝒢
    (fun Q hQ => by
      obtain ⟨-, -, hbox, hd⟩ := cells_of_grid hgrid hℓ Q hQ
      refine ⟨hbox, fun x hx y hy => ?_⟩
      have h1 : (supDist x y : ℝ) ≤ 3 * ellOf J := by exact_mod_cast hd x hx y hy
      have h2 : (0 : ℝ) ≤ ellOf J := Nat.cast_nonneg _
      rw [one_mul]
      linarith) Pg (fun Q hQ => (hPg Q hQ).1)
  have hLoc : ∀ z₁ z₂, IsPair E Z z₁ z₂ → (P.prod P) {ωω | ¬ LocGood S 𝒬 J n (Cfac Eb) N₀ p.γ₄ Pg z₁ z₂
      (w ωω.1) (w ωω.2)} ≤ ENNReal.ofReal ((n : ℝ) ^ (cN - Draw) + (n : ℝ) ^ (-Draw)) := by
    intro z₁ z₂ hz
    have hcond : (z₁ = E ∧ z₂ = E) ∨ (0 < z₁.im ∧ z₁.im = z₂.im ∧ z₁.im ≤ J ^ (-10 : ℝ) ∧
        |z₁.re - E| ≤ J ^ (-10 : ℝ) ∧ |z₂.re - E| ≤ J ^ (-10 : ℝ)) := by
      rcases hz with h | ⟨h1, h2⟩
      · exact Or.inl h
      · refine Or.inr ⟨(hparams z₁ h1).1, ?_, (hparams z₁ h1).2.1, (hparams z₁ h1).2.2.1, (hparams z₂ h2).2.2.1⟩
        rw [(hZ z₁ h1).1, (hZ z₂ h2).1]
    have hnN : (n : ℝ) ^ (-N₀) ≤ (n : ℝ) ^ (-Nl) :=
      Real.rpow_le_rpow_of_exponent_le (le_trans one_le_two hn2) (neg_le_neg (le_max_left _ _))
    have htails : ∀ G : Matrix (cube a₀ n × Fin M) (cube a₀ n × Fin M) ℂ,
        BlockTailsAtMost (J ^ (1 + p.γ₄ / 4)) ((n : ℝ) ^ (-N₀)) G →
        BlockTailsAtMost (J ^ (1 + p.γ₄ / 4)) ((n : ℝ) ^ (-Nl)) G := fun G h => ⟨h.1.trans hnN, h.2.trans hnN⟩
    have key := hl' false E z₁ z₂ hEle hcond (fun h => Bool.noConfusion h) (fun _ => hnB)
    refine le_trans (measure_mono ?_) (key ?_)
    · intro ωω h h'
      refine h fun Q hQ h1 h2 => ?_
      have h3 := h' Q hQ (gsel S J z₁ (coordMatrix S (w ωω.1))) (gsel S J z₂ (coordMatrix S (w ωω.1)))
        (gsel S J z₁ (coordMatrix S (replaceCoords Q (w ωω.1) (w ωω.2))))
        (gsel S J z₂ (coordMatrix S (replaceCoords Q (w ωω.1) (w ωω.2))))
        (and_of_bounds h1 (fun h => single_of_bounds h (htails _)) (fun h => single_of_bounds h (htails _)))
        (and_of_bounds h2 (fun h => single_of_bounds h (htails _)) (fun h => single_of_bounds h (htails _)))
      exact ⟨h3 2, h3 3⟩
    · refine le_trans (measure_mono ?_) hPEv
      intro ω h hω
      have h1 := hBnd ω hω _ (Or.inl rfl) z₁ z₂ hz
      exact h ⟨_, _, and_of_bounds h1 (fun h => single_of_bounds h (htails _)) (fun h => single_of_bounds h (htails _))⟩
  have hEE : IsPair E Z E E := Or.inl ⟨rfl, rfl⟩
  have hbox : IsBox (cube a₀ n) := isBox_cube hn1'
  have hJm4 : (J ^ (-4 : ℝ)) = J ^ (-Numbers.mixedFormExp) := by
    unfold Numbers.mixedFormExp
    norm_num
  have hBadR : P {ω | ω ∈ Ev ∧ ¬ relNorm (energyForm S (tauOf J) 0) (Dreal S 𝒬 J E (coordMatrix S (w ω))) ≤
      ENNReal.ofReal (K * J ^ (-(3 * p.γ₃)))} ≤ ENNReal.ofReal ((n : ℝ) ^ (-(D₀ + 5))) := by
    have hμC : Cev * J ^ (-(4 * p.γ₃)) ≤ Cev :=
      mul_le_of_le_one_right hCev0 (Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by linarith))
    have h := real_bad (w := w) hw hmap henv hG.pos hsums hc0 hc1 hbox hc hE2 hRel
      (mul_nonneg hCev0 (Real.rpow_nonneg hJ0.le _)) hμC (le_max_right _ _) (le_max_left _ _) Ev
      (fun ω hω H hH => ⟨hBnd ω hω H hH E E hEE, (hF ω hω H hH).real⟩) hPEv (hLoc E E hEE)
    refine le_trans (measure_mono ?_) h
    intro ω h'
    refine ⟨h'.1, fun h'' => h'.2 (h''.trans (ENNReal.ofReal_le_ofReal ?_))⟩
    exact difference_size hJ1 hCev0 (by linarith) (by linarith) hn90'
  have hBadM : ∀ z₁ ∈ Z, ∀ z₂ ∈ Z, P {ω | ω ∈ Ev ∧ ¬ relNorm (energyForm S (tauOf J) 0)
      (Dmix S 𝒬 J E z₁ z₂ (coordMatrix S (w ω))) ≤ ENNReal.ofReal (K * J ^ (-4 : ℝ))} ≤
      ENNReal.ofReal ((n : ℝ) ^ (-(D₀ + 5))) := by
    intro z₁ h₁ z₂ h₂
    have hμC : Cev * J ^ (-5 : ℝ) ≤ Cev :=
      mul_le_of_le_one_right hCev0 (Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num))
    have hm : ∀ z ∈ Z, 0 < (mOf z).im := fun z hz => by
      obtain ⟨him, himJ, hd, hre⟩ := hparams z hz
      exact hk.trans_le (mOf_near hEle hre hEb0 hEb2 hJ1 him himJ hd).2.1
    have hpair : IsPair E Z z₁ z₂ := Or.inr ⟨h₁, h₂⟩
    have h := mix_bad (w := w) hw hmap henv hG.pos hsums hts hc0 hc1 hbox hc hE2 (hparams z₁ h₁).1 (hparams z₂ h₂).1
      (hm z₁ h₁) (hm z₂ h₂) hRel (mul_nonneg hCev0 (Real.rpow_nonneg hJ0.le _)) hμC (le_max_right _ _)
      (le_max_left _ _) Ev (fun ω hω H hH => ⟨⟨hBnd ω hω H hH E E hEE, hBnd ω hω H hH z₁ z₂ hpair⟩,
        (hF ω hω H hH).mixed z₁ h₁ z₂ h₂⟩) hPEv (hLoc E E hEE) (hLoc z₁ z₂ hpair)
    refine le_trans (measure_mono ?_) h
    intro ω h'
    refine ⟨h'.1, fun h'' => h'.2 (h''.trans (ENNReal.ofReal_le_ofReal ?_))⟩
    exact difference_size hJ1 hCev0 (by linarith) (by norm_num) hn90'
  set BadR : Set Ω := {ω | ω ∈ Ev ∧ ¬ relNorm (energyForm S (tauOf J) 0) (Dreal S 𝒬 J E (coordMatrix S (w ω))) ≤
    ENNReal.ofReal (K * J ^ (-(3 * p.γ₃)))} with hBadRdef
  set BadM : ℂ × ℂ → Set Ω := fun z => {ω | ω ∈ Ev ∧ ¬ relNorm (energyForm S (tauOf J) 0)
    (Dmix S 𝒬 J E z.1 z.2 (coordMatrix S (w ω))) ≤ ENNReal.ofReal (K * J ^ (-4 : ℝ))} with hBadMdef
  have hsub : {ω | M9Event S p Cpr Cemp J n j E 𝒢 Z aj ej Cev ε N (hermitianBM S W s.toNNReal ω) ∧
      ¬ Concl (hermitianBM S W s.toNNReal ω)} ⊆ BadR ∪ ⋃ z ∈ Z.toFinset ×ˢ Z.toFinset, BadM z := by
    rintro ω ⟨hω, hnC⟩
    by_contra hcon
    refine hnC ?_
    change Concl (coordMatrix S (w ω))
    change ω ∈ Ev at hω
    have hreal : relNorm (energyForm S (tauOf J) 0) (Dreal S 𝒬 J E (coordMatrix S (w ω))) ≤
        ENNReal.ofReal (K * J ^ (-(3 * p.γ₃))) := by
      by_contra h
      exact hcon (Or.inl ⟨hω, h⟩)
    have hmix : ∀ z₁ ∈ Z, ∀ z₂ ∈ Z, relNorm (energyForm S (tauOf J) 0)
        (Dmix S 𝒬 J E z₁ z₂ (coordMatrix S (w ω))) ≤ ENNReal.ofReal (K * J ^ (-4 : ℝ)) := by
      intro z₁ h₁ z₂ h₂
      by_contra h
      refine hcon (Or.inr (Set.mem_biUnion (x := (z₁, z₂)) ?_ ⟨hω, h⟩))
      exact Finset.mem_product.2 ⟨List.mem_toFinset.2 h₁, List.mem_toFinset.2 h₂⟩
    intro g hg
    have F := hF ω hω _ (Or.inl rfl)
    have hsingle := (hBnd ω hω _ (Or.inl rfl) E E hEE).1
    have eg := F.positive g hg
    subst eg
    have hK3 : 0 ≤ K * J ^ (-(3 * p.γ₃)) := mul_nonneg hK0 (Real.rpow_nonneg hJ0.le _)
    have hA := concl_real hvar hc0 hc1 hn1' hc F hK3 hreal
    have h3 : 0 ≤ J ^ (-(3 * p.γ₃)) := Real.rpow_nonneg hJ0.le _
    have h1 : 0 ≤ Jm ^ (-0.1 : ℝ) := Real.rpow_nonneg (le_trans zero_le_one hJm1) _
    have h2 : 0 ≤ J ^ (-0.2 : ℝ) := Real.rpow_nonneg hJ0.le _
    have hL : 0 ≤ Real.log J ^ (-Numbers.gluingIncrementExp) := Real.rpow_nonneg (Real.log_nonneg hJ1) _
    refine ⟨hA.trans (ENNReal.ofReal_le_ofReal ?_), fun hj => ?_, fun gZ hgZ z₁ h₁ z₂ h₂ => ?_⟩
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) h3
    · have hj0 : j ≠ 0 := by omega
      have hej : ej = errorBoundE M p.B Ce p.γ₃ (j - 1) + Cev * (Jm ^ (-0.1 : ℝ) + J ^ (-0.2 : ℝ)) :=
        ite_eq_right hj0
      have es : 1 - timeOf J = tauOf J := sub_sub_cancel 1 _
      have he0 : 0 ≤ ej := nonneg_of_event hvar hc0 hc1 hn2' hc hbox F hj0
      have he1 : ej ≤ 1 := by
        have m1 := hG.errorE (j - 1)
        have m2 := hJmG.fast
        have m3 : Cev * J ^ (-0.2 : ℝ) ≤ Cev * J ^ (-0.1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)) hCev0
        have m4 := hJG.fast
        have m5 : errorBoundE M p.B Ce p.γ₃ (j - 1) ≤ 1 / 2 := by
          exact m1
        rw [hej, mul_add]
        linarith
      obtain ⟨f, hf1, hf2⟩ := exists_cell_rep hgrid hcells
      have hTcell : ∀ x y, f x ≠ f y →
          (realT 𝒬 (timeOf J) E (gsel S J E (coordMatrix S (w ω))) - 1) x y = 0 := by
        intro x y hxy
        have hne : x ≠ y := fun h => hxy (by rw [h])
        have h0 : cellAverage 𝒢 x y = 0 := by
          by_contra h
          exact hxy (hf2 x y h)
        have h0' : 𝒬 x y = 0 := h0
        rw [realT, pairT, transformT, add_sub_cancel_left, Matrix.smul_apply, Matrix.diagonal_mul, h0', mul_zero,
          smul_zero]
      obtain ⟨hC1, hC2, hU1⟩ := hwalkJ.sums_real hsums hc0 hc1 hbox hc
        (QD.Lib.CoordHerm.coordMatrix_herm S (w ω)) hE2 hsingle
      rw [Cmat_real, realC, es] at hC1 hC2
      rw [realU, formU, es] at hU1
      have hsupp := F.supported hj0
      rw [realC, realU, formU, es] at hsupp
      have hB : relNorm (realU S 𝒬 (timeOf J) E (gsel S J E (coordMatrix S (w ω))))
          (realC S 𝒬 (timeOf J) E (gsel S J E (coordMatrix S (w ω)))
              (shiftedResolvent (coordMatrix S (w ω)) S (timeOf J) (E : ℂ) (gsel S J E (coordMatrix S (w ω)))) -
            realU S 𝒬 (timeOf J) E (gsel S J E (coordMatrix S (w ω)))) ≤
          relNorm (realU S 𝒬 (timeOf J) E (gsel S J E (coordMatrix S (w ω))))
            (realC S 𝒬 (timeOf J) E (gsel S J E (coordMatrix S (w ω)))
                (shiftedResolvent (coordMatrix S (w ω)) S (timeOf J) (E : ℂ) (gsel S J E (coordMatrix S (w ω)))) -
              (realC S 𝒬 (timeOf J) E (gsel S J E (coordMatrix S (w ω)))
                (shiftedResolvent (coordMatrix S (w ω)) S (timeOf J) (E : ℂ) (gsel S J E (coordMatrix S (w ω)))))ᵀ) +
          ENNReal.ofReal (ej + Cs * Real.log J ^ (-Numbers.gluingIncrementExp)) := by
        rw [realC, realU, formU, es]
        have hτX : ‖(tauOf J : ℂ) • twoRes (shiftedResolvent (coordMatrix S (w ω)) S (timeOf J) (E : ℂ)
            (gsel S J E (coordMatrix S (w ω)))) (shiftedResolvent (coordMatrix S (w ω)) S (timeOf J) (E : ℂ)
            (gsel S J E (coordMatrix S (w ω))))ᴴ‖ ≤ 2 := F.base.inv_plus.2.trans (by norm_num)
        exact hs2 J hJ2 a₀ n (hpow 10 (by norm_num)) c hc hdeg E hEle _ _ f
          (QD.Lib.RealFactors.realT_im_eq_zero 𝒢 _ _ _) (twoRes_conj_im _) hf1 hTcell
          ((norm_realT_le F).trans (by norm_num)) F.base.unit_plus F.base.inv_plus.1 hτX F.disp hC1 hC2 hU1 ej he0 he1
          hsupp
      refine hB.trans ((add_le_add hA le_rfl).trans ?_)
      have he0' : 0 ≤ ej + Cs * Real.log J ^ (-Numbers.gluingIncrementExp) :=
        add_nonneg he0 (mul_nonneg hCs hL)
      rw [← ENNReal.ofReal_add (mul_nonneg two_pos.le hK3) he0']
      refine ENNReal.ofReal_le_ofReal ?_
      have m1 := mul_le_mul_of_nonneg_right (show Cev ≤ Crr by linarith) (add_nonneg h1 h2)
      have m2 := mul_le_mul_of_nonneg_right (show Cs ≤ Crr by linarith) hL
      have m3 := mul_le_mul_of_nonneg_right (show 2 * K ≤ Crr by linarith) h3
      rw [hej]
      linarith
    · have h := concl_mix F (fun z hz => (hparams z hz).1) h₁ h₂ hgZ (hmix z₁ h₁ z₂ h₂)
      refine ⟨h.1, h.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
      rw [hJm4]
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hJ0.le _)
  have hcardZ : (Z.toFinset ×ˢ Z.toFinset).card ≤ 4 := by
    rw [Finset.card_product]
    exact Nat.mul_le_mul (le_trans (List.toFinset_card_le Z) hZlen) (le_trans (List.toFinset_card_le Z) hZlen)
  have hn0 : (0 : ℝ) ≤ (n : ℝ) ^ (-(D₀ + 5)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hsum : ∑ z ∈ Z.toFinset ×ˢ Z.toFinset, P (BadM z) ≤ 4 * ENNReal.ofReal ((n : ℝ) ^ (-(D₀ + 5))) := by
    refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal ((n : ℝ) ^ (-(D₀ + 5)))) fun z hz => ?_).trans ?_
    · obtain ⟨hz1, hz2⟩ := Finset.mem_product.1 hz
      exact hBadM z.1 (List.mem_toFinset.1 hz1) z.2 (List.mem_toFinset.1 hz2)
    · rw [nsmul_eq_mul]
      exact mul_le_mul_left (by exact_mod_cast hcardZ) _
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add hBadR ((measure_biUnion_finset_le _ _).trans hsum)).trans_eq ?_
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 5), neg_add', ENNReal.ofReal_ofNat]
  ring

end QD.M9Realrelative
