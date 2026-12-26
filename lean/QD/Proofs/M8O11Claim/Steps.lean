module

public import QD.Proofs.M8O11Claim.Column
public import QD.Statements.M4.Ward
public import QD.Lib.Walk
public import QD.Lib.UpperUniqueHermitian
public import QD.Lib.M8Shared

/-!
# The steps of `M8O11Claim`

The column bounds from the clauses of the stopping rule and (8.15), their persistence under an inserted correction
and under left limits, and the interpolation which gives (8.11) (§13.5).
-/

@[expose] public section

open scoped Matrix ComplexOrder ComplexConjugate Matrix.Norms.L2Operator
open Filter Topology

namespace QD.M8O11Claim
open QD.Lib.M8TailShared (sum_testU_single)

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The column bounds at one time-side, with the constants `K` (order zero) and `A` (the pure displacements of order `q`). -/
def Bnd (w : Λ → ℝ) (γ : ℕ → ℝ) (q : ℕ) (K A V : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (y : Λ) : Prop :=
  ∀ B ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)),
    colMass w B y ≤ K * V ∧ ∀ i : Fin 3, colMass w (orbDisplaceNorm γ (Pi.single i q) B) y ≤ A * V

lemma multiIndexAbs_single (i : Fin 3) (q : ℕ) : multiIndexAbs (Pi.single i q) = q := by
  simp [multiIndexAbs, Finset.sum_pi_single']

lemma displacementMonomial_single (i : Fin 3) (q : ℕ) (d : Fin 3 → ℤ) :
    displacementMonomial (Pi.single i q) d = d i ^ q := by
  rw [displacementMonomial, Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp), Pi.single_eq_same]

lemma eq_radius (L : ℝ) : M3.lengthR L (1 / 10 ^ 16) = M8.radius L := by
  unfold M3.lengthR M8.radius
  congr 1
  norm_num

/-- The bounds on `Im g_{s₀}` and on the weight, from (8.3). -/
lemma basic_weight {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M) {R : ℝ}
    (hR : 0 ≤ R)
    {G₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₀ : Λ → ℂ} (hg : ∀ x, g₀ x = siteTrace G₀ x)
    (h : ∀ x, Matrix.PosSemidef (matImPart (block G₀ x x) - ((R⁻¹ : ℝ) : ℂ) • 1) ∧
      Matrix.PosSemidef (((R : ℝ) : ℂ) • 1 - matImPart (block G₀ x x))) :
    (∀ x, R⁻¹ ≤ (g₀ x).im) ∧ (∀ x, 0 ≤ M4.weightField (walkMatrix c Λ) g₀ x) ∧
      (∀ x, M4.weightField (walkMatrix c Λ) g₀ x ≤ R) := by
  have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hU : ∀ x (b : Fin M), R⁻¹ ≤ M4.testU G₀ x (Pi.single b 1) ∧ M4.testU G₀ x (Pi.single b 1) ≤ R := by
    intro x b
    have h1 : star (Pi.single b (1 : ℂ) : Fin M → ℂ) ⬝ᵥ Pi.single b 1 = 1 := by
      rw [← Pi.single_star, star_one, single_one_dotProduct, Pi.single_eq_same]
    have h2 := (h x).1.re_dotProduct_nonneg (Pi.single b 1)
    have h3 := (h x).2.re_dotProduct_nonneg (Pi.single b 1)
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, h1] at h2 h3
    simp only [map_sub, smul_eq_mul, mul_one, RCLike.re_to_complex, Complex.ofReal_re] at h2 h3
    unfold M4.testU
    exact ⟨by linarith, by linarith⟩
  have him : ∀ x, R⁻¹ ≤ (g₀ x).im ∧ (g₀ x).im ≤ R := by
    intro x
    have e := sum_testU_single hM G₀ x
    rw [← hg x] at e
    have h1 := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => (hU x b).1
    have h2 := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => (hU x b).2
    rw [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1 h2
    exact ⟨le_of_mul_le_mul_left h1 hMr, le_of_mul_le_mul_left h2 hMr⟩
  have hS := QD.Lib.Walk.walkMatrix_nonneg (Λ := Λ) hc hdeg
  refine ⟨fun x => (him x).1, fun x => ?_, fun x => ?_⟩
  · exact Finset.sum_nonneg fun y _ => mul_nonneg (hS x y) ((inv_nonneg.2 hR).trans (him y).1)
  · unfold M4.weightField Matrix.mulVec dotProduct
    refine (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (him y).2 (hS x y)).trans_eq ?_
    rw [← Finset.sum_mul, QD.Lib.Walk.walkMatrix_row_sum, one_mul]

/-- **The correction** preserves the column bounds, with the constants `2K + 1`, `2A + 1`. -/
lemma bnd_add {w : Λ → ℝ} {R : ℝ} (hM : 0 < M) (hR : 0 ≤ R) (hw : ∀ x, 0 ≤ w x) (hwR : ∀ x, w x ≤ R) {γ : ℕ → ℝ}
    {q : ℕ} {K A V δ : ℝ} {G D : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {y : Λ} (h : Bnd w γ q K A V G y)
    (hD : ‖D * siteProj M y‖ ≤ δ ∧ ‖siteProj M y * D‖ ≤ δ)
    (hDk : ∀ i : Fin 3, ‖orbDisplaceNorm γ (Pi.single i q) D * siteProj M y‖ ≤ δ ∧
      ‖siteProj M y * orbDisplaceNorm γ (Pi.single i q) D‖ ≤ δ)
    (hsmall : 2 * R * δ ^ 2 ≤ V) : Bnd w γ q (2 * K + 1) (2 * A + 1) V (G + D) y := by
  have hstar : ∀ E : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, ‖Eᴴ * siteProj M y‖ = ‖siteProj M y * E‖ := by
    intro E
    rw [← Matrix.l2_opNorm_conjTranspose (siteProj M y * E), Matrix.conjTranspose_mul,
      QD.Lib.M8Shared.conjTranspose_siteProj]
  have key : ∀ (X E : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (c : ℝ), colMass w X y ≤ c * V →
      (∀ p r, ‖E p r‖ = ‖E p r‖) → colMass w E y ≤ R * δ ^ 2 → colMass w (X + E) y ≤ (2 * c + 1) * V := by
    intro X E c hX _ hE
    refine (colMass_add_le hw X E y).trans ?_
    linarith
  have hb : ∀ E : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, ‖E * siteProj M y‖ ≤ δ → colMass w E y ≤ R * δ ^ 2 :=
    fun E hE => (colMass_le_norm hM hR hwR E y).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hE 2) hR)
  intro B hB
  rcases hB with rfl | hB
  · obtain ⟨h1, h2⟩ := h G (Set.mem_insert _ _)
    refine ⟨key _ _ _ h1 (fun _ _ => rfl) (hb _ hD.1), fun i => ?_⟩
    rw [QD.Lib.orbDisplaceNorm_add]
    exact key _ _ _ (h2 i) (fun _ _ => rfl) (hb _ (hDk i).1)
  · rw [Set.mem_singleton_iff] at hB
    obtain ⟨h1, h2⟩ := h Gᴴ (Set.mem_insert_of_mem _ rfl)
    rw [hB, Matrix.conjTranspose_add]
    refine ⟨key _ _ _ h1 (fun _ _ => rfl) (hb _ ((hstar D).le.trans hD.2)), fun i => ?_⟩
    rw [QD.Lib.orbDisplaceNorm_add]
    refine key _ _ _ (h2 i) (fun _ _ => rfl) ?_
    rw [colMass_congr w (norm_orbDisplaceNorm_conjTranspose γ (Pi.single i q) D) y]
    exact hb _ ((hstar _).le.trans (hDk i).2)

lemma continuous_colMass (w : Λ → ℝ) (y : Λ) :
    Continuous fun B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ => colMass w B y := by
  unfold colMass
  simp only [re_twoRes_self]
  refine continuous_finsetSum _ fun x _ => continuous_const.mul (continuous_const.mul
    (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => ?_))
  exact (continuous_id.matrix_elem _ _).norm.pow 2

/-- The column bounds pass to limits. -/
lemma bnd_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {w : Λ → ℝ} {γn : ι → ℕ → ℝ} {γ : ℕ → ℝ} {q : ℕ} {K A V : ℝ}
    {Vn : ι → ℝ} {Gn : ι → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {y : Λ}
    (hγ : Tendsto (fun n => γn n q) l (𝓝 (γ q))) (hγ0 : γ q ≠ 0) (hV : Tendsto Vn l (𝓝 V)) (hG : Tendsto Gn l (𝓝 G))
    (h : ∀ᶠ n in l, Bnd w (γn n) q K A (Vn n) (Gn n) y) : Bnd w γ q K A V G y := by
  have key : ∀ (Bn : ι → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ),
      Tendsto Bn l (𝓝 B) → (∀ᶠ n in l, colMass w (Bn n) y ≤ K * Vn n ∧
        ∀ i : Fin 3, colMass w (orbDisplaceNorm (γn n) (Pi.single i q) (Bn n)) y ≤ A * Vn n) →
      colMass w B y ≤ K * V ∧ ∀ i : Fin 3, colMass w (orbDisplaceNorm γ (Pi.single i q) B) y ≤ A * V := by
    intro Bn B hB hev
    refine ⟨le_of_tendsto_of_tendsto (((continuous_colMass w y).tendsto B).comp hB) (hV.const_mul K)
      (hev.mono fun n hn => hn.1), fun i => ?_⟩
    refine le_of_tendsto_of_tendsto (f := fun n => colMass w (orbDisplaceNorm (γn n) (Pi.single i q) (Bn n)) y) ?_
      (hV.const_mul A) (hev.mono fun n hn => hn.2 i)
    simp only [colMass_displace, multiIndexAbs_single]
    unfold colMass
    refine tendsto_finsetSum _ fun x _ => Tendsto.mul (tendsto_const_nhds.mul
      ((tendsto_const_nhds.div hγ hγ0).pow 2)) ?_
    have hc : Continuous fun Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ => (twoRes Z Zᴴ x y).re := by
      simp only [re_twoRes_self]
      exact continuous_const.mul (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
        (continuous_id.matrix_elem _ _).norm.pow 2)
    exact (hc.tendsto B).comp hB
  intro B hB
  rcases hB with rfl | hB
  · exact key Gn B hG (h.mono fun n hn => hn _ (Set.mem_insert _ _))
  · rw [Set.mem_singleton_iff] at hB
    rw [hB]
    exact key (fun n => (Gn n)ᴴ) Gᴴ ((continuous_id.matrix_conjTranspose.tendsto G).comp hG)
      (h.mono fun n hn => hn _ (Set.mem_insert_of_mem _ rfl))

/-! ### The interpolation -/

lemma jumpDenominators_eq {L ht : ℝ} (hL : 0 ≤ L) {q a : ℕ} (ha : a ≤ q) :
    M3.jumpDenominators L ht q a = (ht * L ^ (2 * (10 : ℝ) ^ (-8 : ℤ))) ^ a := by
  have h0 : a - q = 0 := Nat.sub_eq_zero_of_le ha
  have h1 : ¬ q < a := not_lt.2 ha
  have e : (2 / 10 ^ 8 : ℝ) = 2 * (10 : ℝ) ^ (-8 : ℤ) := by norm_num
  simp only [M3.jumpDenominators, h0, h1, ite_false, pow_zero, mul_one, Nat.cast_zero, mul_zero, add_zero, e]
  rw [mul_pow, Real.rpow_mul_natCast hL]

lemma re_twoRes_swap (B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) :
    (twoRes B Bᴴ y x).re = (twoRes Bᴴ Bᴴᴴ x y).re := by
  rw [re_twoRes_self, re_twoRes_self, Finset.sum_comm]
  simp only [Matrix.conjTranspose_apply, norm_star]

/-- **(8.11) from the column bounds and the far bound.** -/
lemma o11_of_bnd {w : Λ → ℝ} (hw : ∀ x, 0 ≤ w x) {L ht K A V ε θ : ℝ} (hL : 1 ≤ L) (hht : 0 < ht) {q : ℕ}
    (hV : 0 ≤ V) (hK : 0 ≤ K) (hA : 0 ≤ A) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hsm : L ^ (-(2 * (10 : ℝ) ^ (-8 : ℤ))) * K + 3 * (Real.sqrt ε + ε ^ (1 / (2 * (q : ℝ))) * A) ≤ θ / 2)
    {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {y : Λ} (h : Bnd w (M3.jumpDenominators L ht q) q K A V G y)
    (hfar : ∀ B ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)),
      ∑ x ∈ Finset.univ.filter (fun x : Λ => ht * L ^ ((10 : ℝ) ^ (-8 : ℤ)) < (supDist x.1 y.1 : ℝ)),
        w x * (twoRes B Bᴴ x y).re ≤ ε * V) :
    ∀ B ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)),
      ∀ k : Fin 3 → ℕ, 0 < multiIndexAbs k → multiIndexAbs k < q →
        ∑ x, w x * ((displacementMonomial k (x.1 - y.1) : ℝ) ^ 2 / M3.jumpDenominators L ht q (multiIndexAbs k) ^ 2) *
          (twoRes B Bᴴ x y + twoRes B Bᴴ y x).re ≤ θ * V := by
  have hL0 : 0 < L := by linarith
  set e : ℝ := (10 : ℝ) ^ (-8 : ℤ) with he
  have he0 : 0 < e := by positivity
  set β : ℝ := ht * L ^ (2 * e) with hβ
  have hβ0 : 0 < β := mul_pos hht (Real.rpow_pos_of_pos hL0 _)
  set r : ℝ := ht * L ^ e with hr
  have hr0 : 0 ≤ r := (mul_pos hht (Real.rpow_pos_of_pos hL0 _)).le
  intro B hB k hk0 hkq
  set a := multiIndexAbs k with ha
  have hstar : Bᴴ ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) := by
    rcases hB with rfl | hB
    · exact Set.mem_insert_of_mem _ rfl
    · rw [Set.mem_singleton_iff] at hB
      rw [hB, Matrix.conjTranspose_conjTranspose]
      exact Set.mem_insert _ _
  set lam : ℝ := (Real.sqrt ε)⁻¹ with hlam
  have hs0 : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε0
  have hlam0 : 0 < lam := inv_pos.2 hs0
  have half : ∀ B' ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)),
      colMass (fun x => w x * ((displacementMonomial k (x.1 - y.1) : ℝ) ^ 2 / (β ^ a) ^ 2)) B' y ≤ θ / 2 * V := by
    intro B' hB'
    have hB0 : ∀ i : Fin 3, ∑ x, w x * (((x.1 i - y.1 i : ℤ) : ℝ) ^ q / β ^ q) ^ 2 * (twoRes B' B'ᴴ x y).re
        ≤ A * V := by
      intro i
      refine le_of_eq_of_le ?_ ((h B' hB').2 i)
      rw [colMass_displace, multiIndexAbs_single, jumpDenominators_eq hL0.le le_rfl, ← he, ← hβ]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [displacementMonomial_single, Int.cast_pow, Pi.sub_apply]
    refine (colMass_multiplier_le (r := r) (lam := lam) hw B' y hβ0 hlam0 hr0 (q := q) hk0 hkq.le (h B' hB').1
      (hfar B' hB') hB0).trans ?_
    have h1 : (r / β) ^ (2 * a) ≤ L ^ (-(2 * e)) := by
      have e1 : r / β = L ^ (-e) := by
        rw [hr, hβ, mul_div_mul_left _ _ hht.ne', ← Real.rpow_sub hL0]
        congr 1
        ring
      have e2 : L ^ (-(2 * e)) = (L ^ (-e)) ^ 2 := by
        rw [← Real.rpow_mul_natCast hL0.le]
        congr 1
        push_cast
        ring
      rw [e1, e2]
      refine pow_le_pow_of_le_one (Real.rpow_nonneg hL0.le _) ?_ (by omega)
      exact Real.rpow_le_one_of_one_le_of_nonpos hL (by linarith)
    have h2 : lam * (ε * V) = Real.sqrt ε * V := by
      rw [← mul_assoc, hlam, inv_mul_eq_div, Real.div_sqrt]
    have h3 : lam ^ (-(((q : ℝ) - a) / a)) ≤ ε ^ (1 / (2 * (q : ℝ))) := by
      have haR : (0 : ℝ) < a := Nat.cast_pos.2 hk0
      have hqR : (0 : ℝ) < q := Nat.cast_pos.2 (by omega)
      have haq : (a : ℝ) + 1 ≤ q := by exact_mod_cast hkq
      rw [hlam, Real.inv_rpow hs0.le, ← Real.rpow_neg hs0.le, neg_neg, Real.sqrt_eq_rpow, ← Real.rpow_mul hε0.le]
      refine Real.rpow_le_rpow_of_exponent_ge hε0 hε1 ?_
      rw [div_mul_div_comm, one_mul, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have h4 : (q : ℝ) * 1 ≤ q * ((q : ℝ) - a) := mul_le_mul_of_nonneg_left (by linarith) hqR.le
      nlinarith only [h4, haq]
    have h4 : (r / β) ^ (2 * a) * (K * V) ≤ L ^ (-(2 * e)) * (K * V) :=
      mul_le_mul_of_nonneg_right h1 (mul_nonneg hK hV)
    have h5 : lam ^ (-(((q : ℝ) - a) / a)) * (A * V) ≤ ε ^ (1 / (2 * (q : ℝ))) * (A * V) :=
      mul_le_mul_of_nonneg_right h3 (mul_nonneg hA hV)
    have h6 := mul_le_mul_of_nonneg_right hsm hV
    rw [h2]
    linarith
  have h1 := half B hB
  have h2 := half Bᴴ hstar
  have e1 : ∑ x, w x * ((displacementMonomial k (x.1 - y.1) : ℝ) ^ 2 / M3.jumpDenominators L ht q a ^ 2) *
      (twoRes B Bᴴ x y + twoRes B Bᴴ y x).re
      = colMass (fun x => w x * ((displacementMonomial k (x.1 - y.1) : ℝ) ^ 2 / (β ^ a) ^ 2)) B y
        + colMass (fun x => w x * ((displacementMonomial k (x.1 - y.1) : ℝ) ^ 2 / (β ^ a) ^ 2)) Bᴴ y := by
    unfold colMass
    rw [← Finset.sum_add_distrib, jumpDenominators_eq hL0.le hkq.le, ← he, ← hβ]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.add_re, re_twoRes_swap B x y, mul_add]
  rw [e1]
  linarith

/-! ### The largeness of the initial length -/

/-- The small quantity `R² ℓ_in^{-2·10⁻⁸}`. -/
noncomputable def smallness (L : ℝ) : ℝ :=
  M8.radius L ^ 2 * L ^ (-(2 * (10 : ℝ) ^ (-8 : ℤ)))

lemma eventually_small {q : ℕ} (hq : 0 < q) {θ : ℝ} (hθ : 0 < θ) : ∀ᶠ L : ℝ in atTop,
    28 ≤ L ∧ 0 < smallness L ∧ smallness L ≤ 1 / 2 ∧
      5 * smallness L + 3 * (Real.sqrt (smallness L) + smallness L ^ (1 / (2 * (q : ℝ))) * 3) ≤ θ / 2 := by
  have h0 : Tendsto smallness atTop (𝓝 0) := by
    have hexp : (0 : ℝ) < 2 * (10 : ℝ) ^ (-8 : ℤ) - 2 * (10 : ℝ) ^ (-16 : ℤ) := by norm_num
    refine (tendsto_rpow_neg_atTop hexp).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with L hL
    rw [smallness, M8.radius, ← Real.rpow_mul_natCast hL.le, ← Real.rpow_add hL]
    congr 1
    push_cast
    ring
  have hq' : (0 : ℝ) < 1 / (2 * (q : ℝ)) := by
    have : (0 : ℝ) < q := Nat.cast_pos.2 hq
    positivity
  have h1 : Tendsto (fun L => 5 * smallness L + 3 * (Real.sqrt (smallness L) + smallness L ^ (1 / (2 * (q : ℝ))) * 3))
      atTop (𝓝 (5 * 0 + 3 * (Real.sqrt 0 + 0 ^ (1 / (2 * (q : ℝ))) * 3))) := by
    refine (h0.const_mul 5).add ((((Real.continuous_sqrt.tendsto 0).comp h0).add ?_).const_mul 3)
    exact (((Real.continuousAt_rpow_const 0 _ (Or.inr hq'.le)).tendsto).comp h0).mul_const 3
  rw [Real.sqrt_zero, Real.zero_rpow hq'.ne'] at h1
  simp only [mul_zero, zero_mul, add_zero] at h1
  filter_upwards [eventually_ge_atTop 28, h0.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2),
    h1.eventually_le_const (half_pos hθ)] with L hL h2 h3
  have hL0 : 0 < L := by linarith
  exact ⟨hL, mul_pos (pow_pos (Real.rpow_pos_of_pos hL0 _) 2) (Real.rpow_pos_of_pos hL0 _), h2, h3⟩

end QD.M8O11Claim
