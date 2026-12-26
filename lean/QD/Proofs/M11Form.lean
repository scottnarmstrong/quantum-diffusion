module

public import QD.Statements.M11.M11Form
public import QD.Statements.M1.M1Ward
public import QD.Proofs.M11Form.Good
public import QD.Proofs.M11Form.Blocks
public import QD.Lib.BulkInterval
public import QD.Lib.RpowEventually
public import QD.Lib.PositiveUnique

/-!
# Lemma 16.5 (The sliding averages) 

`QD.M11Form.proof` from Lemma 5.16, Lemma 5.13, Lemma 5.11, Lemma 5.5 and Lemma 6.4 (Lemma 5.2 is not
used: the Ward identity of the positive branch is `QD.Lib.Smooth.ward_pair`).

* Step 1 (proof of Lemma 16.5): `QD.Proofs.M11Form.Average`;
* Steps 2-3: `Forms`, `Relative`, `Input` ((16.11));
* Step 4: `Calculus` (commutators of order 200), `Kernel`, `Remainder`, `Blocks`;
* `Good`: all bounds for one good input; here the order of the constants.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate ENNReal

open QD.Lib.Smooth Filter

namespace QD.M11Form

/-- The thresholds on `M`: `J = J_j` is large and the errors are small. -/
lemma eventually_thresholds (Jmin K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 1 ≤ (M : ℝ) ∧ Jmin ≤ Real.exp ((M : ℝ) ^ Numbers.lengthExp) ∧
      K * (M : ℝ) ^ (-(0.41 : ℝ)) ≤ ε := by
  have h9 : (0 : ℝ) < Numbers.lengthExp := by norm_num [Numbers.lengthExp]
  have h1 : ∀ᶠ x : ℝ in atTop, Jmin ≤ Real.exp (x ^ Numbers.lengthExp) :=
    (Real.tendsto_exp_atTop.comp (tendsto_rpow_atTop h9)).eventually_ge_atTop Jmin
  have h2 : ∀ᶠ x : ℝ in atTop, K * x ^ (-(0.41 : ℝ)) < ε :=
    QD.Lib.RpowEventually.eventually_const_mul_rpow_lt K (by norm_num) hε
  have h := tendsto_natCast_atTop_atTop.eventually (((eventually_ge_atTop (1 : ℝ)).and h1).and h2)
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 h
  exact ⟨M₀, fun M hM => ⟨(hM₀ M hM).1.1, (hM₀ M hM).1.2, (hM₀ M hM).2.le⟩⟩

/-- The sizes of a datum: `3ℓ_J ≤ J`, `ℓ_J + 1 ≤ n`, `2J ≤ n`. -/
lemma side_facts {J : ℝ} {n : ℕ} (hJ : 100 ≤ J) (hn : J ^ Numbers.minSideExp ≤ n) :
    ellOf J + 1 ≤ n ∧ 2 * J ≤ n ∧ 1 ≤ n := by
  have h1 : 1 ≤ J := by linarith
  have h2 : J ^ (2 : ℝ) ≤ J ^ Numbers.minSideExp :=
    Real.rpow_le_rpow_of_exponent_le h1 (by norm_num [Numbers.minSideExp])
  rw [Real.rpow_two] at h2
  have h3 : 2 * J ≤ (n : ℝ) := by
    have : 2 * J ≤ J ^ 2 := by
      rw [_root_.sq]
      exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  obtain ⟨-, h4⟩ := ellOf_facts hJ
  have h5 : ((ellOf J + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
    push_cast
    linarith
  refine ⟨by exact_mod_cast h5, h3, ?_⟩
  have h6 : ((1 : ℕ) : ℝ) ≤ (n : ℝ) := by
    push_cast
    linarith
  exact_mod_cast h6

/-- `I_j` stays in the bulk `[-(3/2 + A₀/4), 3/2 + A₀/4]` for large `J₀`. -/
lemma energy_le {M : ℕ} {B Cbulk lo hi E : ℝ} {j : ℕ} (hB : 2 ≤ B) (hC : 0 ≤ Cbulk) (hlohi : lo ≤ hi)
    (hE : E ∈ intervalJ (Set.Icc lo hi) M B Cbulk j) (hA0 : max |lo| |hi| < 2)
    (hJ : max 100 (8 * Cbulk / (2 - max |lo| |hi|)) ≤ Real.exp ((M : ℝ) ^ Numbers.lengthExp)) :
    |E| ≤ 3 / 2 + max |lo| |hi| / 4 := by
  set A0 := max |lo| |hi| with hA
  set J0 := Real.exp ((M : ℝ) ^ Numbers.lengthExp) with hJ0
  have h100 : 100 ≤ J0 := (le_max_left _ _).trans hJ
  have h2 : 0 < 2 - A0 := by linarith
  have h3 : 8 * Cbulk ≤ J0 * (2 - A0) := (div_le_iff₀ h2).1 ((le_max_right _ _).trans hJ)
  have hr : J0 ^ (-2 : ℝ) = (J0 ^ 2)⁻¹ := by
    rw [Real.rpow_neg (Real.exp_pos _).le, Real.rpow_two]
  have h4 : J0 ≤ J0 ^ 2 := by
    rw [_root_.sq]
    exact le_mul_of_one_le_left (by linarith) (by linarith)
  have hr2 : J0 ^ (-2 : ℝ) ≤ 1 / 2 := by
    rw [hr, one_div]
    exact inv_anti₀ two_pos (by linarith)
  have hb := QD.Lib.BulkInterval.bulkEnlargement_le hB hC j hr2
  have h5 : Cbulk * (2 * J0 ^ (-2 : ℝ)) ≤ (2 - A0) / 4 := by
    rw [hr, ← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have h6 : J0 * (2 - A0) ≤ J0 ^ 2 * (2 - A0) := mul_le_mul_of_nonneg_right h4 h2.le
    linarith
  have hx : ∀ x ∈ Set.Icc lo hi, |x| ≤ A0 := fun x hx =>
    abs_le_max_abs_abs hx.1 hx.2
  refine (QD.Lib.BulkInterval.abs_le_of_mem_intervalJ hlohi hx hE).trans ?_
  linarith

lemma two_le_B {p : M9.Params} (hp : p.Admissible) : 2 ≤ p.B := by
  obtain ⟨-, -, -, hb3, -, -, -, -, -, -, -, -, hBmax, -⟩ := hp
  have h1 : 1000 * p.b₃ < p.B := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hBmax
  have h2 : (1 : ℝ) ≤ p.b₃ := le_trans (by norm_num) hb3.le
  linarith

lemma isBox_cube {n : ℕ} (hn : 1 ≤ n) (c : Fin 3 → ℤ) : IsBox (cube c n) := by
  refine ⟨fun i => c i + 1, fun i => c i + n, fun i => ?_, rfl⟩
  have : (1 : ℤ) ≤ n := by exact_mod_cast hn
  change c i + 1 ≤ c i + n
  omega

/-- The two bounds of a block give `C min{M^{-0.40}, (1+|k|)^{-200}}`. -/
lemma block_min {x C K m r : ℝ} (hC : 0 ≤ C) (hKC : K ≤ C) (hr : 0 ≤ r) (h1 : x ≤ C * m)
    (h2 : x ≤ K * ((1 + r) ^ 200)⁻¹) : x ≤ C * min m ((1 + r) ^ (-(200 : ℝ))) := by
  have h0 : 0 ≤ 1 + r := add_nonneg zero_le_one hr
  have hw : (1 + r) ^ (-(200 : ℝ)) = ((1 + r) ^ 200)⁻¹ := by
    rw [Real.rpow_neg h0, ← Real.rpow_natCast, Nat.cast_ofNat]
  rw [mul_min_of_nonneg _ _ hC, hw]
  exact le_min h1 (h2.trans (mul_le_mul_of_nonneg_right hKC (inv_nonneg.2 (pow_nonneg h0 _))))

/-- `QD.M11Form.Stmt` (Lemma 16.5) from its inputs. -/
theorem proof : QD.M1Average.Stmt → QD.M1Recover.Stmt → QD.M1Variational.Stmt → QD.M1Walk.Stmt → QD.M1Ward.Stmt →
    QD.M2Interp.Stmt → QD.M11Form.Stmt := by
  intro hAv hMR hMV hMW _ hMI cstar hc0 hc12 lo hi hlo hlohi hhi
  have hA0 : max |lo| |hi| < 2 := max_lt (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ⟨by linarith, by linarith⟩)
  have hA00 : 0 ≤ max |lo| |hi| := (abs_nonneg lo).trans (le_max_left _ _)
  have hA2 : 3 / 2 + max |lo| |hi| / 4 < 2 := by linarith
  have hA' : 0 ≤ 3 / 2 + max |lo| |hi| / 4 := by linarith
  obtain ⟨hv0, -, -⟩ := QD.Lib.RealFactors.msc_im_lower (E := 0) (by rwa [abs_zero]) hA2
  obtain ⟨δ₀, Ca, Cr, b, hδ₀, hδ₀14, hCa, hCr, hgb⟩ := good_bounds hAv hMR hMV hMW hMI hc0 hc12 hA' hA2
  obtain ⟨Cs, hCs, hblock⟩ := block_bound hMI
  generalize hv : √(4 - (3 / 2 + max |lo| |hi| / 4) ^ 2) / 2 = v₀ at hv0 hgb
  refine ⟨0, 0, fun Cpr Cbulk _ hCbulk => ⟨1, 1, one_pos, one_pos, fun _ _ _ => 0, fun _ => 0, fun _ => 0,
    fun p hp _ _ _ _ _ _ Cemp _ _ _ _ => ⟨0, fun CG hCG => ?_⟩⟩⟩
  obtain ⟨M₀, hM₀⟩ := eventually_thresholds (max 100 (8 * Cbulk / (2 - max |lo| |hi|))) (1 + 1 / v₀) hδ₀
  have hK1 : 0 ≤ 1 + 1 / v₀ := by positivity
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = max (Cs * b * 5 ^ 200) ((16 * Ca + 18) * 3 ^ 200) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := hK ▸ le_trans (mul_nonneg (by linarith) (pow_nonneg (by norm_num) _)) (le_max_right _ _)
  have hC1 : 0 ≤ (16 * Ca + 18) * (1 + 1 / v₀) := mul_nonneg (by linarith) hK1
  have hC2 : 0 ≤ (1 + 8 * Ca) * (4 * CG) := mul_nonneg (by linarith) (mul_nonneg (by norm_num) hCG)
  have hC4 : 0 ≤ 9 / v₀ ^ 2 := by positivity
  have hC5 : 0 ≤ Cr * (1 + 1 / v₀) := mul_nonneg hCr.le hK1
  obtain ⟨C, hC⟩ : ∃ C : ℝ,
      C = (16 * Ca + 18) * (1 + 1 / v₀) + (1 + 8 * Ca) * (4 * CG) + K + 9 / v₀ ^ 2 + Cr * (1 + 1 / v₀) := ⟨_, rfl⟩
  refine ⟨C, M₀, fun M hM cf hcf hdeg j n Λ E 𝒢 hdat a e ha0 ha he0 he H' hgood => ?_⟩
  intro J S τ s vs g hbr G 𝒬 υ T ϖ 𝒞 𝓡 Xp Kp F
  obtain ⟨hM1, hJmin, hsmall⟩ := hM₀ M hM
  have hB : 2 ≤ p.B := two_le_B hp
  have hJmin' : max 100 (8 * Cbulk / (2 - max |lo| |hi|)) ≤ J :=
    hJmin.trans (QD.Lib.BulkInterval.lengthJ_zero_le (le_trans one_le_two hB) j)
  have hJ : 100 ≤ J := (le_max_left _ _).trans hJmin'
  have hJ0 : 0 < J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  obtain ⟨⟨c, hΛ⟩, hnJ, -, hEI, hgrid, -, -⟩ := hdat
  have hE : |E| ≤ 3 / 2 + max |lo| |hi| / 4 := energy_le hB hCbulk hlohi hEI hA0 hJmin
  obtain ⟨hℓn, h2Jn, hn1⟩ := side_facts (J := J) (n := n) hJ hnJ
  replace hgrid : IsGridOfLevel (ellOf J) Λ 𝒢 := hgrid
  subst hΛ
  have hcf0 : ∀ x i, 0 ≤ cf x i := fun x i => hc0.le.trans (hcf x i)
  -- the input
  obtain ⟨hH, -, g₁, hbr₁, hReg, -⟩ := hgood
  have hMpos : 0 < M := by
    have : (0 : ℝ) < M := lt_of_lt_of_le one_pos hM1
    exact_mod_cast this
  have hs0 : 0 ≤ s := sub_nonneg.2 (Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num))
  have hg : g = g₁ := QD.Lib.PositiveUnique.positiveBranch_unique hMpos hH hcf0 hdeg hs0 hbr hbr₁
  subst hg
  -- the errors
  have hMr : (0 : ℝ) < M := lt_of_lt_of_le one_pos hM1
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = (1 + 1 / v₀) * (M : ℝ) ^ (-(0.41 : ℝ)) := ⟨_, rfl⟩
  have hM45 : (M : ℝ) ^ (-(0.45 : ℝ)) ≤ (M : ℝ) ^ (-(0.41 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
  have hδ0 : 0 < δ := hδ ▸ mul_pos (by positivity) (Real.rpow_pos_of_pos hMr _)
  have hδδ : δ ≤ δ₀ := hδ ▸ hsmall
  have hed : e + a / v₀ ≤ δ := by
    have h1 : a / v₀ ≤ (M : ℝ) ^ (-(0.41 : ℝ)) / v₀ := div_le_div_of_nonneg_right (ha.trans hM45) hv0.le
    refine (add_le_add he h1).trans_eq ?_
    rw [hδ]
    ring
  have hδ40 : δ ≤ (1 + 1 / v₀) * (M : ℝ) ^ (-(0.40 : ℝ)) :=
    hδ ▸ mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)) hK1
  have hbox : IsBox (cube c n) := isBox_cube hn1 c
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hgb c n hbox hn1 cf hcf hdeg M hMpos H' hH J E hJ hℓn h2Jn
    hE g 𝒢 hbr hgrid _ _ _ _ _ CG a e δ hCG ha0 he0 hReg (hv ▸ hed) hδ0 hδδ
  have h7' : (⨆ x : cube c n, ∑ y, (𝒬 y x).re * |υ y - 1| ^ 2) + ‖slidingTransform (cellAverage 𝒢) υ - 1‖ ^ 2 ≤
      9 * (a / v₀) ^ 2 := hv ▸ h7
  -- the four displayed bounds
  have hM40p : 0 ≤ (M : ℝ) ^ (-(0.40 : ℝ)) := Real.rpow_nonneg hMr.le _
  have hC0 : 0 ≤ C := by linarith
  have hfirst : (16 * Ca + 18) * δ ≤ C * (M : ℝ) ^ (-(0.40 : ℝ)) := by
    refine (mul_le_mul_of_nonneg_left hδ40 (by linarith)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hM40p
  refine ⟨h1, h2, h3.trans (ENNReal.ofReal_le_ofReal hfirst), ?_, ?_, ?_, ?_, h9, h10⟩
  · refine h4.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← mul_assoc 4, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hJ0.le _)
  · intro π _ hlen hcons hconv _ Q m k hm hmk
    have hρ' : ‖𝓡‖ ≤ 16 * Ca + 18 :=
      h5.trans (mul_le_of_le_one_right (by linarith) (hδδ.trans (hδ₀14.trans (by norm_num))))
    have hb1 := hblock (cube c n) J (16 * Ca + 18) b hJ0 hJ1 𝓡 hρ' h6 π hlen hcons hconv m k hm hmk
    rw [← hK] at hb1
    refine block_min hC0 (by linarith) (norm_nonneg _) ((norm_block_le 𝓡 (Q m) (Q (m + k))).trans (h5.trans hfirst)) hb1
  · refine h7'.trans ?_
    have hd : (a / v₀) ^ 2 ≤ ((M : ℝ) ^ (-(0.45 : ℝ))) ^ 2 / v₀ ^ 2 := by
      rw [div_pow]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ ha0 ha 2) (sq_nonneg _)
    have hp2 : ((M : ℝ) ^ (-(0.45 : ℝ))) ^ 2 = (M : ℝ) ^ (-(0.90 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hMr.le]
      norm_num
    rw [hp2] at hd
    have h9C : 9 / v₀ ^ 2 ≤ C := by linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h9C (Real.rpow_nonneg hMr.le _))
    have e9 : 9 / v₀ ^ 2 * (M : ℝ) ^ (-(0.90 : ℝ)) = 9 * ((M : ℝ) ^ (-(0.90 : ℝ)) / v₀ ^ 2) := by ring
    linarith
  · refine h8.trans ((mul_le_mul_of_nonneg_left hδ40 hCr.le).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hM40p

end QD.M11Form
