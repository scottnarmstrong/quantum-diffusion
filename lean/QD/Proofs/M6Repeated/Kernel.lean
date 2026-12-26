module

public import QD.Defs.M6.Profiles
public import QD.Lib.Walk

/-!
# Lemma 10.6: the kernel of `Ξ⁻¹ = (1 - wS)⁻¹` preserves the profile bound (§10.2, proof of Lemma 10.6)

`f(u,y) ≤ (1 + |u - x|)^{q+1} f(x,y)` for the squared profile with `C_pr q h ≥ 1`. For a symmetric stochastic `S` of range one
with holding probabilities at least `1/2`, `T = 2S - 1` is stochastic of range one and `1 - wS = (1 - w/2)(1 - rT)` with
`r = w/(2 - w)`, `|r| ≤ 1/(1+δ)` when `|w| ≤ 1` and `Re w ≤ 1 - δ`. Iterating `Ξ⁻¹ = c + rTΞ⁻¹` `K` times with
`|r|^K (1+K)^p ≤ 1/2` bounds `∑_u |Ξ⁻¹_{xu}| f(u,y)` by a constant times `f(x,y)`.
-/

@[expose] public section

open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

namespace QD.M6Repeated

variable {Λ : Finset (Fin 3 → ℤ)}

/-- The squared profile at a displaced site: `f(u,y) ≤ (1 + |x - u|)^{q+1} f(x,y)` when `C_pr q h ≥ 1`. -/
lemma sqProfile_ratio {Cpr q h : ℝ} (hL : 1 ≤ Cpr * q * h) (hq : 0 ≤ q) (x u y : Fin 3 → ℤ) :
    M6.sqProfile Cpr q h u y ≤ (1 + (supDist x u : ℝ)) ^ (q + 1) * M6.sqProfile Cpr q h x y := by
  set L := Cpr * q * h with hLdef
  have hL0 : 0 < L := by linarith
  have htri : (supDist x y : ℝ) ≤ supDist x u + supDist u y := by
    exact_mod_cast QD.Lib.Walk.supDist_triangle x u y
  have hxu : (0 : ℝ) ≤ supDist x u := Nat.cast_nonneg _
  have huy : (0 : ℝ) ≤ supDist u y := Nat.cast_nonneg _
  have hxy : (0 : ℝ) ≤ supDist x y := Nat.cast_nonneg _
  set e : ℝ := 1 + supDist x u with he
  have he0 : 0 < e := by linarith
  have h1 : 1 + (supDist x y : ℝ) ≤ e * (1 + supDist u y) := by
    have e1 : e * (1 + supDist u y) = 1 + supDist x u + supDist u y + (supDist x u : ℝ) * supDist u y := by
      rw [he]
      ring
    have := mul_nonneg hxu huy
    linarith
  have hdiv : (supDist x u : ℝ) / L ≤ supDist x u := div_le_self hxu hL
  have hdy : 0 ≤ (supDist u y : ℝ) / L := div_nonneg huy hL0.le
  have h2 : 1 + (supDist x y : ℝ) / L ≤ e * (1 + supDist u y / L) := by
    have e1 : e * (1 + supDist u y / L) = 1 + supDist x u + supDist u y / L + (supDist x u : ℝ) * (supDist u y / L) := by
      rw [he]
      ring
    have h3 : (supDist x y : ℝ) / L ≤ supDist x u / L + supDist u y / L := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right htri hL0.le
    have := mul_nonneg hxu hdy
    linarith
  have ha0 : 0 < 1 + (supDist u y : ℝ) / L := by linarith
  have hb0 : 0 < 1 + (supDist x y : ℝ) / L := by linarith [div_nonneg hxy hL0.le]
  have hfirst : (1 + (supDist u y : ℝ))⁻¹ ≤ e * (1 + (supDist x y : ℝ))⁻¹ := by
    have e1 : (1 + (supDist u y : ℝ))⁻¹ = e * (e * (1 + supDist u y))⁻¹ := by
      field_simp
    rw [e1]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by linarith) h1) he0.le
  have hsecond : (1 + (supDist u y : ℝ) / L) ^ (-q) ≤ e ^ q * (1 + (supDist x y : ℝ) / L) ^ (-q) := by
    have h3 : (e * (1 + (supDist u y : ℝ) / L)) ^ (-q) ≤ (1 + (supDist x y : ℝ) / L) ^ (-q) :=
      Real.rpow_le_rpow_of_nonpos hb0 h2 (by linarith)
    rw [Real.mul_rpow he0.le ha0.le] at h3
    have h4 : (1 + (supDist u y : ℝ) / L) ^ (-q) = e ^ q * (e ^ (-q) * (1 + (supDist u y : ℝ) / L) ^ (-q)) := by
      rw [← mul_assoc, ← Real.rpow_add he0, add_neg_cancel, Real.rpow_zero, one_mul]
    rw [h4]
    exact mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg he0.le _)
  unfold M6.sqProfile
  rw [Real.rpow_add_one he0.ne']
  have h5 := mul_le_mul hfirst hsecond (Real.rpow_nonneg ha0.le _)
    (mul_nonneg he0.le (inv_nonneg.2 (by linarith)))
  refine h5.trans_eq ?_
  ring

/-- The facts of a stochastic matrix of range one, inherited by its powers. -/
lemma pow_facts {T : Matrix Λ Λ ℝ} (hT0 : ∀ x y, 0 ≤ T x y) (hT1 : ∀ x, ∑ y, T x y ≤ 1)
    (hTr : ∀ x y, T x y ≠ 0 → supDist x.1 y.1 ≤ 1) (k : ℕ) :
    (∀ x y, 0 ≤ (T ^ k) x y) ∧ (∀ x, ∑ y, (T ^ k) x y ≤ 1) ∧ ∀ x y, (T ^ k) x y ≠ 0 → supDist x.1 y.1 ≤ k := by
  induction k with
  | zero =>
    refine ⟨fun x y => ?_, fun x => ?_, fun x y h => ?_⟩
    · rw [pow_zero, Matrix.one_apply]
      split_ifs <;> norm_num
    · simp [Matrix.one_apply]
    · rw [pow_zero, Matrix.one_apply] at h
      split_ifs at h with hxy
      · rw [hxy, QD.Lib.Walk.supDist_self]
      · exact absurd rfl h
  | succ k ih =>
    obtain ⟨h0, h1, hr⟩ := ih
    refine ⟨fun x y => ?_, fun x => ?_, fun x y h => ?_⟩
    · rw [pow_succ', Matrix.mul_apply]
      exact Finset.sum_nonneg fun v _ => mul_nonneg (hT0 x v) (h0 v y)
    · simp_rw [pow_succ', Matrix.mul_apply]
      rw [Finset.sum_comm]
      calc ∑ v, ∑ y, T x v * (T ^ k) v y = ∑ v, T x v * ∑ y, (T ^ k) v y := by
            simp_rw [Finset.mul_sum]
        _ ≤ ∑ v, T x v * 1 := Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h1 v) (hT0 x v)
        _ ≤ 1 := by simpa using hT1 x
    · rw [pow_succ', Matrix.mul_apply] at h
      obtain ⟨v, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      have h2 := hTr x v (left_ne_zero_of_mul hv)
      have h3 := hr v y (right_ne_zero_of_mul hv)
      have h4 := QD.Lib.Walk.supDist_triangle x.1 v.1 y.1
      omega

/-- A power of a stochastic matrix of range one acting on a function with polynomial ratios. -/
lemma pow_conv_le {T : Matrix Λ Λ ℝ} (hT0 : ∀ x y, 0 ≤ T x y) (hT1 : ∀ x, ∑ y, T x y ≤ 1)
    (hTr : ∀ x y, T x y ≠ 0 → supDist x.1 y.1 ≤ 1) {p : ℝ} (hp : 0 ≤ p) {g : Λ → ℝ} (hg0 : ∀ u, 0 ≤ g u)
    (hg : ∀ x u, g u ≤ (1 + (supDist x.1 u.1 : ℝ)) ^ p * g x) (k : ℕ) (x : Λ) :
    ∑ u, (T ^ k) x u * g u ≤ (1 + (k : ℝ)) ^ p * g x := by
  obtain ⟨h0, h1, hr⟩ := pow_facts hT0 hT1 hTr k
  have hk : 0 ≤ (1 + (k : ℝ)) ^ p * g x := mul_nonneg (Real.rpow_nonneg (by positivity) _) (hg0 x)
  calc ∑ u, (T ^ k) x u * g u ≤ ∑ u, (T ^ k) x u * ((1 + (k : ℝ)) ^ p * g x) := by
        refine Finset.sum_le_sum fun u _ => ?_
        by_cases hu : (T ^ k) x u = 0
        · rw [hu, zero_mul, zero_mul]
        refine mul_le_mul_of_nonneg_left ((hg x u).trans (mul_le_mul_of_nonneg_right ?_ (hg0 x))) (h0 x u)
        have hd : (supDist x.1 u.1 : ℝ) ≤ k := by exact_mod_cast hr x u hu
        exact Real.rpow_le_rpow (by positivity) (by linarith) hp
    _ = (∑ u, (T ^ k) x u) * ((1 + (k : ℝ)) ^ p * g x) := by rw [Finset.sum_mul]
    _ ≤ 1 * ((1 + (k : ℝ)) ^ p * g x) := mul_le_mul_of_nonneg_right (h1 x) hk
    _ = (1 + (k : ℝ)) ^ p * g x := one_mul _

lemma cplx_pow (T : Matrix Λ Λ ℝ) (k : ℕ) : cplx T ^ k = cplx (T ^ k) := by
  induction k with
  | zero =>
    ext x y
    simp only [cplx, pow_zero, Matrix.map_apply, Matrix.one_apply]
    split_ifs <;> simp
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    exact (Matrix.map_mul (f := Complex.ofRealHom)).symm

/-- The iterated identity `A = c ∑_{k<K} r^k T^k + r^K T^K A` from `A = c + r T A`. -/
lemma iterate_eq {A Tc : Matrix Λ Λ ℂ} {c r : ℂ} (hA : A = c • (1 : Matrix Λ Λ ℂ) + r • (Tc * A)) (K : ℕ) :
    A = ∑ k ∈ Finset.range K, (c * r ^ k) • Tc ^ k + r ^ K • (Tc ^ K * A) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have e : Tc ^ K * A = c • Tc ^ K + r • (Tc ^ (K + 1) * A) := by
      conv_lhs => rw [hA]
      rw [mul_add, mul_smul_comm, mul_one, mul_smul_comm, ← mul_assoc, ← pow_succ]
    rw [Finset.sum_range_succ, add_assoc]
    conv_lhs => rw [ih, e]
    rw [smul_add, smul_smul, smul_smul, ← pow_succ, mul_comm (r ^ K) c]

/-- **The convolution bound for `A = c + rTA`.** -/
lemma inv_conv_le {T : Matrix Λ Λ ℝ} (hT0 : ∀ x y, 0 ≤ T x y) (hT1 : ∀ x, ∑ y, T x y ≤ 1)
    (hTr : ∀ x y, T x y ≠ 0 → supDist x.1 y.1 ≤ 1) {p : ℝ} (hp : 0 ≤ p) {g : Λ → ℝ} (hg0 : ∀ u, 0 < g u)
    (hg : ∀ x u, g u ≤ (1 + (supDist x.1 u.1 : ℝ)) ^ p * g x) {A : Matrix Λ Λ ℂ} {c r : ℂ} {ρ : ℝ}
    (hr : ‖r‖ ≤ ρ) (hA : A = c • (1 : Matrix Λ Λ ℂ) + r • (cplx T * A)) {K : ℕ}
    (hK : ρ ^ K * (1 + (K : ℝ)) ^ p ≤ 1 / 2) (x : Λ) :
    ∑ u, ‖A x u‖ * g u ≤ 2 * ‖c‖ * (∑ k ∈ Finset.range K, ρ ^ k * (1 + (k : ℝ)) ^ p) * g x := by
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans hr
  set Sg : ℝ := ∑ k ∈ Finset.range K, ρ ^ k * (1 + (k : ℝ)) ^ p with hSg
  have hSg0 : 0 ≤ Sg := Finset.sum_nonneg fun k _ => mul_nonneg (pow_nonneg hρ _) (Real.rpow_nonneg (by positivity) _)
  set B : Λ → ℝ := fun v => ∑ u, ‖A v u‖ * g u with hB
  -- the entrywise iterated bound
  have hentry : ∀ v u, ‖A v u‖ ≤ ∑ k ∈ Finset.range K, ‖c‖ * ρ ^ k * (T ^ k) v u +
      ρ ^ K * ∑ w, (T ^ K) v w * ‖A w u‖ := by
    intro v u
    have e := congrFun (congrFun (iterate_eq hA K) v) u
    rw [e, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply]
    refine (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)) ?_)
    · rw [Matrix.smul_apply, cplx_pow, smul_eq_mul, norm_mul, norm_mul, norm_pow]
      have h0 := (pow_facts hT0 hT1 hTr k).1 v u
      have : ‖(cplx (T ^ k)) v u‖ = (T ^ k) v u := by
        simp [cplx, abs_of_nonneg h0]
      rw [this]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hr k)
        (norm_nonneg _)) h0
    · rw [smul_eq_mul, norm_mul, norm_pow]
      refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hr K) ((norm_sum_le _ _).trans (le_of_eq ?_))
        (norm_nonneg _) (pow_nonneg hρ _)
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [cplx_pow, norm_mul]
      have h0 := (pow_facts hT0 hT1 hTr K).1 v w
      simp [cplx, abs_of_nonneg h0]
  -- the bound for `B` in terms of the worst ratio
  have hstep : ∀ v (β : ℝ), (∀ w, B w ≤ β * g w) → 0 ≤ β → B v ≤ ‖c‖ * Sg * g v + β / 2 * g v := by
    intro v β hβ hβ0
    have h1 : B v ≤ ∑ u, (∑ k ∈ Finset.range K, ‖c‖ * ρ ^ k * (T ^ k) v u +
        ρ ^ K * ∑ w, (T ^ K) v w * ‖A w u‖) * g u :=
      Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_right (hentry v u) (hg0 u).le
    have h2 : ∑ u, (∑ k ∈ Finset.range K, ‖c‖ * ρ ^ k * (T ^ k) v u +
        ρ ^ K * ∑ w, (T ^ K) v w * ‖A w u‖) * g u =
        ∑ k ∈ Finset.range K, ‖c‖ * ρ ^ k * ∑ u, (T ^ k) v u * g u + ρ ^ K * ∑ w, (T ^ K) v w * B w := by
      simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul, hB, Finset.mul_sum]
      congr 1
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun u _ => ?_
        ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun u _ => ?_
        ring
    have h3 : ∑ k ∈ Finset.range K, ‖c‖ * ρ ^ k * ∑ u, (T ^ k) v u * g u ≤ ‖c‖ * Sg * g v := by
      rw [hSg, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ => ?_
      have := pow_conv_le hT0 hT1 hTr hp (fun u => (hg0 u).le) hg k v
      have h4 := mul_le_mul_of_nonneg_left this (mul_nonneg (norm_nonneg c) (pow_nonneg hρ k))
      refine h4.trans_eq ?_
      ring
    have h4 : ρ ^ K * ∑ w, (T ^ K) v w * B w ≤ β / 2 * g v := by
      have h5 : ∑ w, (T ^ K) v w * B w ≤ β * ((1 + (K : ℝ)) ^ p * g v) := by
        calc ∑ w, (T ^ K) v w * B w ≤ ∑ w, β * ((T ^ K) v w * g w) := Finset.sum_le_sum fun w _ => by
              have := mul_le_mul_of_nonneg_left (hβ w) ((pow_facts hT0 hT1 hTr K).1 v w)
              linarith
          _ = β * ∑ w, (T ^ K) v w * g w := by rw [Finset.mul_sum]
          _ ≤ β * ((1 + (K : ℝ)) ^ p * g v) :=
            mul_le_mul_of_nonneg_left (pow_conv_le hT0 hT1 hTr hp (fun u => (hg0 u).le) hg K v) hβ0
      have h6 := mul_le_mul_of_nonneg_left h5 (pow_nonneg hρ K)
      refine h6.trans ?_
      have h7 : ρ ^ K * (β * ((1 + (K : ℝ)) ^ p * g v)) = β * g v * (ρ ^ K * (1 + (K : ℝ)) ^ p) := by ring
      rw [h7]
      have h8 := mul_le_mul_of_nonneg_left hK (mul_nonneg hβ0 (hg0 v).le)
      linarith
    linarith [h1.trans_eq h2]
  -- the worst ratio
  obtain ⟨x₀, -, hx₀⟩ := Finset.exists_max_image Finset.univ (fun v => B v / g v) ⟨x, Finset.mem_univ x⟩
  set β := B x₀ / g x₀ with hβ
  have hβall : ∀ w, B w ≤ β * g w := fun w => by
    have := hx₀ w (Finset.mem_univ w)
    rwa [div_le_iff₀ (hg0 w)] at this
  have hB0 : ∀ v, 0 ≤ B v := fun v => Finset.sum_nonneg fun u _ => mul_nonneg (norm_nonneg _) (hg0 u).le
  have hβ0 : 0 ≤ β := div_nonneg (hB0 x₀) (hg0 x₀).le
  have hβle : β ≤ 2 * ‖c‖ * Sg := by
    have h1 := hstep x₀ β hβall hβ0
    have h2 : B x₀ = β * g x₀ := by rw [hβ, div_mul_cancel₀ _ (hg0 x₀).ne']
    rw [h2] at h1
    have h3 : β ≤ ‖c‖ * Sg + β / 2 := le_of_mul_le_mul_right (by linarith) (hg0 x₀)
    linarith
  exact (hβall x).trans (mul_le_mul_of_nonneg_right hβle (hg0 x).le)

/-- A length `K` of the expansion with `ρ^K (1+K)^p ≤ 1/2`, for `ρ = 1/(1+δ)`. -/
lemma exists_cut {δ p : ℝ} (hδ : 0 < δ) : ∃ K : ℕ, (1 / (1 + δ)) ^ K * (1 + (K : ℝ)) ^ p ≤ 1 / 2 := by
  set b := Real.log (1 + δ) with hb
  have hb0 : 0 < b := Real.log_pos (by linarith)
  have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p b hb0).comp
    (Filter.tendsto_atTop_add_const_left Filter.atTop 1 (tendsto_natCast_atTop_atTop (R := ℝ)))
  have h2 := h1.const_mul (Real.exp b)
  rw [mul_zero] at h2
  obtain ⟨K, hK⟩ := (h2.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))).exists
  refine ⟨K, le_of_lt (lt_of_eq_of_lt ?_ hK)⟩
  have hρ : 1 / (1 + δ) = Real.exp (-b) := by
    rw [Real.exp_neg, hb, Real.exp_log (by linarith), one_div]
  have e : Real.exp b * Real.exp (-b * (1 + (K : ℝ))) = Real.exp (-b) ^ K := by
    rw [← Real.exp_add, ← Real.exp_nat_mul]
    congr 1
    ring
  simp only [Function.comp_apply]
  rw [hρ, ← e]
  ring

/-- The walk facts used for `Ξ`: symmetric, nonnegative, stochastic, holding at least `1/2`, range one. -/
structure WalkFacts (S : Matrix Λ Λ ℝ) : Prop where
  symm : ∀ x y, S x y = S y x
  nonneg : ∀ x y, 0 ≤ S x y
  row : ∀ x, ∑ y, S x y = 1
  diag : ∀ x, 1 / 2 ≤ S x x
  range : ∀ x y, S x y ≠ 0 → supDist x.1 y.1 ≤ 1

/-- The walk acting on a function with polynomial ratios: `∑_u S(x,u) f(u,y) ≤ 2^p f(x,y)`. -/
lemma walk_left_le {S : Matrix Λ Λ ℝ} (hS : WalkFacts S) {p : ℝ} (hp : 0 ≤ p) {f : Λ → Λ → ℝ}
    (hf0 : ∀ x y, 0 < f x y) (hfr : ∀ x u y, f u y ≤ (1 + (supDist x.1 u.1 : ℝ)) ^ p * f x y) (x y : Λ) :
    ∑ u, S x u * f u y ≤ 2 ^ p * f x y := by
  calc ∑ u, S x u * f u y ≤ ∑ u, S x u * (2 ^ p * f x y) := Finset.sum_le_sum fun u _ => by
        by_cases hu : S x u = 0
        · rw [hu, zero_mul, zero_mul]
        refine mul_le_mul_of_nonneg_left ((hfr x u y).trans (mul_le_mul_of_nonneg_right ?_ (hf0 x y).le))
          (hS.nonneg x u)
        have hd : (supDist x.1 u.1 : ℝ) ≤ 1 := by exact_mod_cast hS.range x u hu
        exact Real.rpow_le_rpow (by positivity) (show 1 + (supDist x.1 u.1 : ℝ) ≤ 2 by linarith) hp
    _ = 2 ^ p * f x y := by rw [← Finset.sum_mul, hS.row, one_mul]

/-- `T = 2S - 1`. -/
noncomputable def lazyPart (S : Matrix Λ Λ ℝ) : Matrix Λ Λ ℝ :=
  (2 : ℝ) • S - 1

lemma WalkFacts.lazy {S : Matrix Λ Λ ℝ} (hS : WalkFacts S) :
    (∀ x y, lazyPart S x y = lazyPart S y x) ∧ (∀ x y, 0 ≤ lazyPart S x y) ∧ (∀ x, ∑ y, lazyPart S x y = 1) ∧
      ∀ x y, lazyPart S x y ≠ 0 → supDist x.1 y.1 ≤ 1 := by
  refine ⟨fun x y => ?_, fun x y => ?_, fun x => ?_, fun x y h => ?_⟩
  · simp only [lazyPart, Matrix.sub_apply, Matrix.smul_apply, hS.symm x y, Matrix.one_apply, eq_comm]
  · simp only [lazyPart, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    split_ifs with hxy
    · have := hS.diag x
      rw [← hxy]
      linarith
    · have := hS.nonneg x y
      linarith
  · simp only [lazyPart, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hS.row, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    norm_num
  · by_cases hxy : x = y
    · rw [hxy, QD.Lib.Walk.supDist_self]
      exact zero_le_one
    refine hS.range x y fun h0 => h ?_
    simp [lazyPart, h0, hxy]

/-- `Ξ = 1 - wS` is invertible and its inverse solves `A = c + r T A` with `c = 2/(2-w)`, `r = w/(2-w)`. -/
lemma xi_inv_eq {S : Matrix Λ Λ ℝ} (hS : WalkFacts S) {w : ℂ} {δ : ℝ} (hδ : 0 < δ) (hw : ‖w‖ ≤ 1)
    (hwre : w.re ≤ 1 - δ) :
    IsUnit (1 - w • cplx S) ∧ ‖w / (2 - w)‖ ≤ 1 / (1 + δ) ∧ ‖2 / (2 - w)‖ ≤ 2 ∧
      (1 - w • cplx S)⁻¹ = (2 / (2 - w)) • (1 : Matrix Λ Λ ℂ) +
        (w / (2 - w)) • (cplx (lazyPart S) * (1 - w • cplx S)⁻¹) := by
  obtain ⟨hTs, hT0, hT1, -⟩ := hS.lazy
  have hre : 1 + δ ≤ (2 - w).re := by
    rw [Complex.sub_re]
    norm_num
    linarith
  have hnorm : 1 + δ ≤ ‖2 - w‖ := hre.trans (Complex.re_le_norm _)
  have hne : (2 - w) ≠ 0 := fun h => by
    rw [h, norm_zero] at hnorm
    linarith
  have hn0 : 0 < ‖2 - w‖ := norm_pos_iff.2 hne
  have hr : ‖w / (2 - w)‖ ≤ 1 / (1 + δ) := by
    rw [norm_div]
    exact div_le_div₀ zero_le_one hw (by linarith) hnorm
  have hc : ‖2 / (2 - w)‖ ≤ 2 := by
    rw [norm_div, div_le_iff₀ hn0]
    have : ‖(2 : ℂ)‖ = 2 := by simp
    rw [this]
    linarith
  have hTn : ‖cplx (lazyPart S)‖ ≤ 1 :=
    QD.Lib.Walk.norm_cplx_le_one_of_symm_stochastic _ hTs hT0 hT1
  have hrT : ‖(w / (2 - w)) • cplx (lazyPart S)‖ ≤ ‖w / (2 - w)‖ :=
    (norm_smul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hTn)
  have hr1 : ‖w / (2 - w)‖ < ‖(1 : ℂ)‖ := by
    rw [norm_one]
    refine lt_of_le_of_lt hr ?_
    rw [div_lt_one (by linarith)]
    linarith
  have hU := (QD.Lib.Walk.isUnit_and_norm_inv_le hrT hr1).1
  rw [one_smul] at hU
  have hSdec : cplx S = (2⁻¹ : ℂ) • (1 + cplx (lazyPart S)) := by
    ext x y
    simp only [cplx, lazyPart, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.one_apply, smul_eq_mul]
    split_ifs <;> push_cast <;> ring
  have hfac : 1 - w • cplx S = ((2 - w) / 2) • (1 - (w / (2 - w)) • cplx (lazyPart S)) := by
    rw [hSdec, smul_sub, smul_smul, smul_smul, smul_add]
    have e1 : (2 - w) / 2 * (w / (2 - w)) = w * 2⁻¹ := by field_simp
    rw [e1]
    have e2 : (2 - w) / 2 = 1 - w * 2⁻¹ := by ring
    rw [e2, sub_smul, one_smul]
    abel
  have hhalf : (2 - w) / 2 ≠ 0 := div_ne_zero hne two_ne_zero
  have hXi : IsUnit (1 - w • cplx S) := by
    rw [hfac, ← smul_one_mul]
    refine IsUnit.mul ((Matrix.isUnit_iff_isUnit_det _).2 ?_) hU
    rw [Matrix.det_smul, Matrix.det_one, mul_one]
    exact (isUnit_iff_ne_zero.2 hhalf).pow _
  refine ⟨hXi, hr, hc, ?_⟩
  set A := (1 - w • cplx S)⁻¹ with hA
  have hmul : (1 - w • cplx S) * A = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hXi)
  rw [hfac, smul_mul_assoc, sub_mul, one_mul, smul_mul_assoc] at hmul
  have h2 := congrArg (fun B => (2 / (2 - w)) • B) hmul
  simp only [smul_smul] at h2
  have e3 : 2 / (2 - w) * ((2 - w) / 2) = 1 := by field_simp
  rw [e3, one_smul] at h2
  rw [← h2]
  abel

/-- **The kernel bounds of `Ξ = 1 - wS`**: `|Ξ| f ≤ (1 + 2^p) f`, `f|Ξ| ≤ (1 + 2^p) f`, and the same for `Ξ⁻¹` with a constant
depending only on `δ` and `p`, for a symmetric positive `f` with polynomial ratios of order `p`. -/
theorem xi_kernel {δ p : ℝ} (hδ : 0 < δ) (hp : 0 ≤ p) : ∃ β : ℝ, 0 < β ∧
    ∀ (Λ : Finset (Fin 3 → ℤ)) (S : Matrix Λ Λ ℝ), WalkFacts S → ∀ w : ℂ, ‖w‖ ≤ 1 → w.re ≤ 1 - δ →
    ∀ f : Λ → Λ → ℝ, (∀ x y, 0 < f x y) → (∀ x y, f x y = f y x) →
      (∀ x u y, f u y ≤ (1 + (supDist x.1 u.1 : ℝ)) ^ p * f x y) →
      IsUnit (1 - w • cplx S) ∧ ∀ x y : Λ,
        ∑ u, ‖(1 - w • cplx S) x u‖ * f u y ≤ (1 + 2 ^ p) * f x y ∧
        ∑ u, f x u * ‖(1 - w • cplx S) u y‖ ≤ (1 + 2 ^ p) * f x y ∧
        ∑ u, ‖(1 - w • cplx S)⁻¹ x u‖ * f u y ≤ β * f x y ∧
        ∑ u, f x u * ‖(1 - w • cplx S)⁻¹ u y‖ ≤ β * f x y := by
  obtain ⟨K, hK⟩ := exists_cut (p := p) hδ
  set ρ : ℝ := 1 / (1 + δ) with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  set β : ℝ := 2 * 2 * (∑ k ∈ Finset.range K, ρ ^ k * (1 + (k : ℝ)) ^ p) + 1 with hβ
  have hsum0 : 0 ≤ ∑ k ∈ Finset.range K, ρ ^ k * (1 + (k : ℝ)) ^ p :=
    Finset.sum_nonneg fun k _ => mul_nonneg (pow_nonneg hρ0 _) (Real.rpow_nonneg (by positivity) _)
  refine ⟨β, by positivity, fun Λ S hS w hw hwre f hf0 hfs hfr => ?_⟩
  obtain ⟨hU, hr, hc, hAeq⟩ := xi_inv_eq hS hδ hw hwre
  obtain ⟨hTs, hT0, hT1, hTr⟩ := hS.lazy
  have hT1' : ∀ x, ∑ y, lazyPart S x y ≤ 1 := fun x => (hT1 x).le
  set A := (1 - w • cplx S)⁻¹ with hA
  -- the left bound for `Ξ⁻¹`
  have hleft : ∀ x y, ∑ u, ‖A x u‖ * f u y ≤ β * f x y := by
    intro x y
    have h1 := inv_conv_le hT0 hT1' hTr hp (g := fun u => f u y) (fun u => hf0 u y) (fun x u => hfr x u y) hr hAeq hK x
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (hf0 x y).le)
    have := mul_le_mul_of_nonneg_right hc hsum0
    linarith
  -- `Ξ` and its inverse are symmetric
  have hXs : (1 - w • cplx S)ᵀ = 1 - w • cplx S := by
    ext x y
    simp [cplx, hS.symm x y, Matrix.one_apply, eq_comm]
  have hAs : ∀ x y, A x y = A y x := by
    intro x y
    have := congrFun (congrFun (Matrix.transpose_nonsing_inv (1 - w • cplx S)) y) x
    rw [hXs, Matrix.transpose_apply] at this
    exact this
  -- the entries of `Ξ`
  have hXi : ∀ x u, ‖(1 - w • cplx S) x u‖ ≤ (1 : Matrix Λ Λ ℝ) x u + S x u := by
    intro x u
    rw [Matrix.sub_apply, Matrix.smul_apply]
    refine (norm_sub_le _ _).trans (add_le_add (le_of_eq ?_) ?_)
    · rw [Matrix.one_apply, Matrix.one_apply]
      split_ifs <;> simp
    · rw [smul_eq_mul, norm_mul]
      have : ‖cplx S x u‖ = S x u := by simp [cplx, abs_of_nonneg (hS.nonneg x u)]
      rw [this]
      exact mul_le_of_le_one_left (hS.nonneg x u) hw
  have hXleft : ∀ x y, ∑ u, ‖(1 - w • cplx S) x u‖ * f u y ≤ (1 + 2 ^ p) * f x y := by
    intro x y
    have h1 := walk_left_le hS hp hf0 hfr x y
    calc ∑ u, ‖(1 - w • cplx S) x u‖ * f u y ≤ ∑ u, ((1 : Matrix Λ Λ ℝ) x u + S x u) * f u y :=
          Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_right (hXi x u) (hf0 u y).le
      _ = f x y + ∑ u, S x u * f u y := by
          simp only [add_mul, Finset.sum_add_distrib, Matrix.one_apply, ite_mul, one_mul, zero_mul,
            Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      _ ≤ (1 + 2 ^ p) * f x y := by linarith
  have hXsym : ∀ x u, (1 - w • cplx S) x u = (1 - w • cplx S) u x := fun x u => by
    have := congrFun (congrFun hXs u) x
    rw [Matrix.transpose_apply] at this
    exact this
  refine ⟨hU, fun x y => ⟨hXleft x y, ?_, hleft x y, ?_⟩⟩
  · calc ∑ u, f x u * ‖(1 - w • cplx S) u y‖ = ∑ u, ‖(1 - w • cplx S) y u‖ * f u x :=
          Finset.sum_congr rfl fun u _ => by rw [hfs x u, hXsym u y, mul_comm]
      _ ≤ (1 + 2 ^ p) * f y x := hXleft y x
      _ = (1 + 2 ^ p) * f x y := by rw [hfs]
  · calc ∑ u, f x u * ‖A u y‖ = ∑ u, ‖A y u‖ * f u x :=
          Finset.sum_congr rfl fun u _ => by rw [hfs x u, hAs u y, mul_comm]
      _ ≤ β * f y x := hleft y x
      _ = β * f x y := by rw [hfs]

end QD.M6Repeated
