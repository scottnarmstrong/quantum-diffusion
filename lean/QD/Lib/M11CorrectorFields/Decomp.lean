module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Library: decompositions into local fields with a weighted norm (proof of Lemma 16.9)

"For a decomposition `Y = ∑_{k ≥ 0} Y^{(k)}` into fields of input radii at most `2^k R_min`, consider the sum
`∑_{k ≥ 0} 2^k ‖Y^{(k)}‖_st` (16.28)." We use the equivalent weight `∑_n r_n ‖Y_n‖` over decompositions
`Y = ∑_n Y_n` with `Y_n` of input radius `r_n ≥ R_min`, in an abstract Banach space with a family of sets `Loc r` of local
elements (`HasDecomp`). Bounded operators which increase the input radius by at most `R_min` multiply the weight by a constant
(`HasDecomp.map`); a series of elements with decompositions has a decomposition (`HasDecomp.of_hasSum`); an operator whose
norm on `Loc r` is at most `K r/R` has norm at most `K W/R` on an element of weight `W` (`HasDecomp.norm_le`); and a limit `𝒫` of
contractions `𝒫_R` with `‖(𝒫 - 𝒫_R)z‖ ≤ C(r/R)^{3/2}‖z‖` on `Loc r` maps `Loc r` to elements of weight `C' r ‖z‖`
(`hasDecomp_of_approx`: "By (16.25) the expansion converges … This is where we need the power in
(16.25) to exceed one").
-/

@[expose] public section

open Filter Topology

namespace QD.Lib.M11CorrectorFields

variable {H : Type*} [NormedAddCommGroup H]

/-- `y` is the sum of a series of elements `Y_n ∈ Loc r_n`, `r_n ≥ R_min`, with `∑ r_n ‖Y_n‖ ≤ W`. -/
def HasDecomp (Loc : ℝ → Set H) (Rmin : ℝ) (y : H) (W : ℝ) : Prop :=
  ∃ (Y : ℕ → H) (r : ℕ → ℝ), (∀ n, Y n ∈ Loc (r n)) ∧ (∀ n, Rmin ≤ r n) ∧ HasSum Y y ∧
    Summable (fun n => r n * ‖Y n‖) ∧ ∑' n, r n * ‖Y n‖ ≤ W

variable {Loc : ℝ → Set H} {Rmin : ℝ}

lemma HasDecomp.mono {y : H} {W W' : ℝ} (h : HasDecomp Loc Rmin y W) (hW : W ≤ W') : HasDecomp Loc Rmin y W' := by
  obtain ⟨Y, r, h1, h2, h3, h4, h5⟩ := h
  exact ⟨Y, r, h1, h2, h3, h4, h5.trans hW⟩

/-- An element of `Loc r`, `r ≥ R_min`, has a decomposition of weight `r‖y‖`. -/
lemma hasDecomp_single (h0 : ∀ r, (0 : H) ∈ Loc r) {y : H} {r : ℝ} (hy : y ∈ Loc r) (hr : Rmin ≤ r) :
    HasDecomp Loc Rmin y (r * ‖y‖) := by
  refine ⟨fun n => if n = 0 then y else 0, fun _ => r, fun n => ?_, fun _ => hr, ?_, ?_, ?_⟩
  · by_cases hn : n = 0
    · simpa [hn] using hy
    · simpa [hn] using h0 r
  · exact hasSum_ite_eq 0 y
  · refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
    rw [Finset.mem_singleton] at hn
    simp [hn]
  · rw [tsum_eq_single 0 fun n hn => by simp [hn]]
    simp

lemma hasDecomp_zero (h0 : ∀ r, (0 : H) ∈ Loc r) : HasDecomp Loc Rmin (0 : H) 0 := by
  have := hasDecomp_single (Rmin := Rmin) h0 (h0 Rmin) le_rfl
  rwa [norm_zero, mul_zero] at this

section Complete

variable [CompleteSpace H]

/-- **A series of elements with decompositions has a decomposition**, of weight the sum of the weights. -/
lemma HasDecomp.of_hasSum (hR : 0 < Rmin) {Y : ℕ → H} {y : H} (hY : HasSum Y y) {W : ℕ → ℝ}
    (hd : ∀ n, HasDecomp Loc Rmin (Y n) (W n)) (hW : Summable W) : HasDecomp Loc Rmin y (∑' n, W n) := by
  choose Z r hZ hr hZs hws hwle using hd
  set f : ℕ × ℕ → H := fun p => Z p.1 p.2 with hf
  set g : ℕ × ℕ → ℝ := fun p => r p.1 p.2 * ‖Z p.1 p.2‖ with hg
  have hg0 : 0 ≤ g := fun p => mul_nonneg (hR.le.trans (hr _ _)) (norm_nonneg _)
  have hgs : Summable g := by
    refine (summable_prod_of_nonneg hg0).2 ⟨fun n => hws n, ?_⟩
    exact Summable.of_nonneg_of_le (fun n => tsum_nonneg fun m => hg0 (n, m)) (fun n => hwle n) hW
  have hfn : ∀ p, ‖f p‖ ≤ g p / Rmin := fun p => by
    rw [le_div_iff₀ hR]
    have := mul_le_mul_of_nonneg_right (hr p.1 p.2) (norm_nonneg (Z p.1 p.2))
    simp only [f, g]
    linarith
  have hfs : Summable f := Summable.of_norm_bounded (f := f) (g := fun p => g p / Rmin) (hgs.div_const Rmin) hfn
  have hsum : HasSum f y := by
    have h1 := hfs.hasSum.prod_fiberwise fun n => hZs n
    rw [hY.unique h1]
    exact hfs.hasSum
  set e : ℕ ≃ ℕ × ℕ := Nat.pairEquiv.symm
  refine ⟨fun k => f (e k), fun k => r (e k).1 (e k).2, fun k => hZ _ _, fun k => hr _ _, ?_, ?_, ?_⟩
  · exact (e.hasSum_iff (f := f)).2 hsum
  · exact (e.summable_iff (f := g)).2 hgs
  · change ∑' k, g (e k) ≤ _
    rw [e.tsum_eq g, hgs.tsum_prod' fun n => hws n]
    exact Summable.tsum_le_tsum hwle ((summable_prod_of_nonneg hg0).1 hgs).2 hW

/-- The sum of two elements with decompositions. -/
lemma HasDecomp.add (h0 : ∀ r, (0 : H) ∈ Loc r) (hR : 0 < Rmin) {y y' : H} {W W' : ℝ} (h : HasDecomp Loc Rmin y W)
    (h' : HasDecomp Loc Rmin y' W') : HasDecomp Loc Rmin (y + y') (W + W') := by
  set Y : ℕ → H := fun n => (if n = 0 then y else 0) + if n = 1 then y' else 0
  set V : ℕ → ℝ := fun n => (if n = 0 then W else 0) + if n = 1 then W' else 0
  have hY : HasSum Y (y + y') := (hasSum_ite_eq 0 y).add (hasSum_ite_eq 1 y')
  have hV : HasSum V (W + W') := (hasSum_ite_eq 0 W).add (hasSum_ite_eq 1 W')
  have hd : ∀ n, HasDecomp Loc Rmin (Y n) (V n) := fun n => by
    rcases n with _ | _ | n
    · simpa [Y, V] using h
    · simpa [Y, V] using h'
    · simpa [Y, V] using hasDecomp_zero (Rmin := Rmin) h0
  have := HasDecomp.of_hasSum hR hY hd hV.summable
  rwa [hV.tsum_eq] at this

end Complete

variable [NormedSpace ℝ H]

/-- **A bounded operator which doubles at most the input radius multiplies the weight by twice its norm.** -/
lemma HasDecomp.map (T : H →L[ℝ] H) {c : ℝ} (hc : 0 ≤ c) (hT : ∀ z, ‖T z‖ ≤ c * ‖z‖)
    (hloc : ∀ r z, Rmin ≤ r → z ∈ Loc r → T z ∈ Loc (2 * r)) (hR : 0 ≤ Rmin) {y : H} {W : ℝ}
    (h : HasDecomp Loc Rmin y W) : HasDecomp Loc Rmin (T y) (2 * c * W) := by
  obtain ⟨Y, r, hY, hr, hs, hws, hle⟩ := h
  have hb : ∀ n, 2 * r n * ‖T (Y n)‖ ≤ 2 * c * (r n * ‖Y n‖) := fun n => by
    have := mul_le_mul_of_nonneg_left (hT (Y n)) (mul_nonneg zero_le_two (hR.trans (hr n)))
    linarith
  have hs' : Summable fun n => 2 * r n * ‖T (Y n)‖ :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (mul_nonneg zero_le_two (hR.trans (hr n))) (norm_nonneg _)) hb
      (hws.mul_left _)
  refine ⟨fun n => T (Y n), fun n => 2 * r n, fun n => hloc _ _ (hr n) (hY n), fun n => ?_, T.hasSum hs, hs', ?_⟩
  · linarith [hr n, hR]
  · refine (Summable.tsum_le_tsum hb hs' (hws.mul_left _)).trans ?_
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hle (mul_nonneg zero_le_two hc)

/-- **An operator of norm at most `K r` on `Loc r` has norm at most `K W` on an element of weight `W`.** -/
lemma HasDecomp.norm_le (D : H →L[ℝ] H) {K : ℝ} (hK : 0 ≤ K) (hD : ∀ r z, Rmin ≤ r → z ∈ Loc r → ‖D z‖ ≤ K * r * ‖z‖)
    {y : H} {W : ℝ} (h : HasDecomp Loc Rmin y W) : ‖D y‖ ≤ K * W := by
  obtain ⟨Y, r, hY, hr, hs, hws, hle⟩ := h
  have hb : ∀ n, ‖D (Y n)‖ ≤ K * (r n * ‖Y n‖) := fun n => by
    rw [← mul_assoc]
    exact hD _ _ (hr n) (hY n)
  have hs' : Summable fun n => ‖D (Y n)‖ :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hb (hws.mul_left _)
  rw [← (D.hasSum hs).tsum_eq]
  refine (norm_tsum_le_tsum_norm hs').trans ((Summable.tsum_le_tsum hb hs' (hws.mul_left _)).trans ?_)
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hle hK

/-! ### The telescoping expansion of `𝒫` -/

/-- `ρ = 2^{-3/2}`. -/
noncomputable def rho : ℝ := (1 / 2 : ℝ) ^ (3 / 2 : ℝ)

lemma rho_pos : 0 < rho := Real.rpow_pos_of_pos (by norm_num) _

lemma two_rho_lt_one : 2 * rho < 1 := by
  have e : 2 * rho = (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := by
    have h : (1 / 2 : ℝ) ^ (3 / 2 : ℝ) = (1 / 2 : ℝ) ^ (1 : ℝ) * (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add (by norm_num)]
      norm_num
    rw [rho, h, Real.rpow_one]
    ring
  rw [e]
  exact Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)

/-- The constant of the weight of `𝒫 z`. -/
noncomputable def approxConst (C : ℝ) : ℝ :=
  (11 + 19 * C / rho) / (1 - 2 * rho)

lemma approxConst_nonneg {C : ℝ} (hC : 0 ≤ C) : 0 ≤ approxConst C :=
  div_nonneg (by have := rho_pos; positivity) (by linarith [two_rho_lt_one])

lemma rpow_ratio_le {r : ℝ} (hr : 0 < r) {N : ℕ} (hN : r ≤ N) (m : ℕ) :
    (r / ((2 ^ m * N : ℕ) : ℝ)) ^ (3 / 2 : ℝ) ≤ rho ^ m := by
  have hN0 : (0 : ℝ) < N := hr.trans_le hN
  have h1 : r / ((2 ^ m * N : ℕ) : ℝ) ≤ (1 / 2 : ℝ) ^ m := by
    rw [div_le_iff₀ (by push_cast; positivity)]
    push_cast
    rw [show (1 / 2 : ℝ) ^ m * (2 ^ m * N) = N by rw [← mul_assoc, ← mul_pow]; norm_num]
    exact hN
  refine (Real.rpow_le_rpow (by positivity) h1 (by norm_num)).trans_eq ?_
  rw [rho, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
    mul_comm]

/-- **The expansion of `𝒫 z` by the approximations `𝒫_{2^m⌈r⌉}`**: for `z ∈ Loc r`, `𝒫 z` has a decomposition of weight
`K_C r ‖z‖`. -/
lemma hasDecomp_of_approx [CompleteSpace H] (hmono : ∀ r r', r ≤ r' → Loc r ⊆ Loc r')
    (hsub : ∀ r a b, a ∈ Loc r → b ∈ Loc r → a - b ∈ Loc r) (Pinf : H →L[ℝ] H) (Pr : ℕ → H →L[ℝ] H)
    (hcontr : ∀ R z, ‖Pr R z‖ ≤ ‖z‖) (hloc : ∀ (R : ℕ) r z, Rmin ≤ r → z ∈ Loc r → Pr R z ∈ Loc (r + 4 * R + 2))
    {C : ℝ} (hC : 0 ≤ C)
    (herr : ∀ (R : ℕ) r z, Rmin ≤ r → r ≤ R → z ∈ Loc r → ‖Pinf z - Pr R z‖ ≤ C * (r / R) ^ (3 / 2 : ℝ) * ‖z‖)
    (hR1 : 1 ≤ Rmin) {r : ℝ} (hr : Rmin ≤ r) {z : H} (hz : z ∈ Loc r) :
    HasDecomp Loc Rmin (Pinf z) (approxConst C * r * ‖z‖) := by
  have hr1 : 1 ≤ r := hR1.trans hr
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  set N : ℕ := ⌈r⌉₊ with hN
  have hrN : r ≤ N := Nat.le_ceil r
  have hN2 : (N : ℝ) ≤ 2 * r := by linarith [Nat.ceil_lt_add_one hr0.le]
  set Rm : ℕ → ℕ := fun m => 2 ^ m * N with hRm
  have hRm_ge : ∀ m, r ≤ (Rm m : ℝ) := fun m => by
    simp only [hRm]
    push_cast
    have : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
    nlinarith
  have herr' : ∀ m, ‖Pinf z - Pr (Rm m) z‖ ≤ C * rho ^ m * ‖z‖ := fun m =>
    (herr _ r z hr (hRm_ge m) hz).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (rpow_ratio_le hr0 hrN m) hC) (norm_nonneg _))
  set term : ℕ → H := fun n => Nat.casesOn n (Pr N z) fun m => Pr (Rm (m + 1)) z - Pr (Rm m) z with hterm
  set rad : ℕ → ℝ := fun n => r + 4 * (Rm n : ℝ) + 2 with hrad
  have hRm0 : Rm 0 = N := by simp [hRm]
  have hmem : ∀ n, term n ∈ Loc (rad n) := fun n => by
    rcases n with _ | m
    · simpa [hterm, hrad, hRm0] using hloc N r z hr hz
    · refine hsub _ _ _ (hloc _ r z hr hz) (hmono _ _ ?_ (hloc _ r z hr hz))
      have : (Rm m : ℝ) ≤ Rm (m + 1) := by simp only [hRm]; push_cast; rw [pow_succ]; nlinarith [Nat.cast_nonneg (α := ℝ) N, one_le_pow₀ (M₀ := ℝ) (n := m) (by norm_num : (1 : ℝ) ≤ 2)]
      linarith
  have hradge : ∀ n, Rmin ≤ rad n := fun n => by
    simp only [hrad]
    have : (0 : ℝ) ≤ Rm n := Nat.cast_nonneg _
    linarith
  set A : ℝ := (11 + 19 * C / rho) * r * ‖z‖ with hA
  have hbound : ∀ n, rad n * ‖term n‖ ≤ A * (2 * rho) ^ n := fun n => by
    have hρ := rho_pos
    have hz0 := norm_nonneg z
    rcases n with _ | m
    · have h1 : ‖term 0‖ ≤ ‖z‖ := hcontr N z
      have h2 : rad 0 ≤ 11 * r := by simp only [hrad, hRm0]; linarith
      have h3 : rad 0 * ‖term 0‖ ≤ 11 * r * ‖z‖ :=
        mul_le_mul h2 h1 (norm_nonneg _) (by linarith)
      have h4 : 11 * r * ‖z‖ ≤ A := by
        simp only [hA]
        have : 0 ≤ 19 * C / rho * r * ‖z‖ := by positivity
        nlinarith
      simpa using h3.trans h4
    · have h1 : ‖term (m + 1)‖ ≤ 2 * C * rho ^ m * ‖z‖ := by
        have e : term (m + 1) = (Pinf z - Pr (Rm m) z) - (Pinf z - Pr (Rm (m + 1)) z) := by
          simp only [hterm]
          abel
        rw [e]
        refine (norm_sub_le _ _).trans ?_
        have h5 := herr' m
        have h6 := herr' (m + 1)
        have h7 : C * rho ^ (m + 1) * ‖z‖ ≤ C * rho ^ m * ‖z‖ := by
          rw [pow_succ]
          have : rho ≤ 1 := by linarith [two_rho_lt_one]
          have : 0 ≤ C * rho ^ m * ‖z‖ := by positivity
          nlinarith
        linarith
      have h2 : rad (m + 1) ≤ 19 * 2 ^ m * r := by
        simp only [hrad, hRm]
        push_cast
        have hp : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
        rw [pow_succ]
        nlinarith
      have h3 : rad (m + 1) * ‖term (m + 1)‖ ≤ 19 * 2 ^ m * r * (2 * C * rho ^ m * ‖z‖) :=
        mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
      have e : A * (2 * rho) ^ (m + 1) =
          19 * 2 ^ m * r * (2 * C * rho ^ m * ‖z‖) + 22 * rho * (2 * rho) ^ m * r * ‖z‖ := by
        simp only [hA]
        field_simp
        ring
      rw [e]
      have : 0 ≤ 22 * rho * (2 * rho) ^ m * r * ‖z‖ := by positivity
      linarith
  have hgeo : Summable fun n : ℕ => A * (2 * rho) ^ n :=
    (summable_geometric_of_lt_one (by have := rho_pos; positivity) two_rho_lt_one).mul_left A
  have hw0 : ∀ n, 0 ≤ rad n * ‖term n‖ := fun n => mul_nonneg (by linarith [hradge n]) (norm_nonneg _)
  have hws : Summable fun n => rad n * ‖term n‖ := Summable.of_nonneg_of_le hw0 hbound hgeo
  have hnorm : Summable fun n => ‖term n‖ := by
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) hws
    have := hradge n
    nlinarith [norm_nonneg (term n)]
  have hpartial : ∀ M, ∑ n ∈ Finset.range (M + 1), term n = Pr (Rm M) z := by
    intro M
    induction M with
    | zero => simp [hterm, hRm0]
    | succ M ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [hterm]
      abel
  have hlim : Tendsto (fun M => ∑ n ∈ Finset.range M, term n) atTop (𝓝 (Pinf z)) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    simp only [hpartial]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hg : Tendsto (fun M : ℕ => C * rho ^ M * ‖z‖) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one rho_pos.le (by linarith [two_rho_lt_one, rho_pos])).const_mul C
      simpa using this.mul_const ‖z‖
    refine squeeze_zero (fun _ => norm_nonneg _) (fun M => ?_) hg
    rw [norm_sub_rev]
    exact herr' M
  have hsum : HasSum term (Pinf z) := (hasSum_iff_tendsto_nat_of_summable_norm hnorm).2 hlim
  refine ⟨term, rad, hmem, hradge, hsum, hws, ?_⟩
  refine (Summable.tsum_le_tsum hbound hws hgeo).trans (le_of_eq ?_)
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by have := rho_pos; positivity) two_rho_lt_one, approxConst, hA]
  field_simp

end QD.Lib.M11CorrectorFields
