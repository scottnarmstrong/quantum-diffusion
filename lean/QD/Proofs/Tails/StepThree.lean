module

public import QD.Proofs.Tails.StepThreeDet
public import QD.Proofs.Tails.StepThreeNum
public import QD.Proofs.Tails.StepOneDet
public import QD.Lib.TailsBasics

/-!
# Proposition 20.1, Step 3: the increments

On the event `Ω_e` of Step 2, (Lemma 20.5) at order `m₂` and Markov's
inequality bound the probability that a matrix element of `Υ_q(t') - Υ_q(t)` exceeds `r^{-ν_t/3}/(2M)` at one point of a mesh
of spacing `r^{-8}` in `(E, δ, t, t', q)`; the union bound runs over the mesh, the pairs of the list, the sites and the
orbitals. Between mesh points the matrix elements move by `O(r^{-4})`, given the spatial tails beyond `r²` of Step 1.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff ENNReal InnerProductSpace Matrix.Norms.L2Operator

namespace QD.Tails

variable {M : ℕ} {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} {A : Hil M →ₗ.[ℂ] Hil M}

/-- The parameters `(E, δ, t, t', q)` of an increment. -/
abbrev Par : Type := ℝ × ℝ × ℝ × ℝ × R3

/-- The coordinates of a parameter. -/
noncomputable def coords7 (p : Par) : Fin 7 → ℝ :=
  ![p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.ofLp 0, p.2.2.2.2.ofLp 1, p.2.2.2.2.ofLp 2]

/-- The admissible parameters of the increments of a pair of profiles at scale `r`. -/
def incSet (margin : ℝ) (χ₁ χ₂ : ℝ → ℝ) (Lb T νt r : ℝ) : Set Par :=
  {p | IsAdmissibleCenter margin χ₁ p.1 p.2.1 ∧ IsAdmissibleCenter margin χ₂ p.1 p.2.1 ∧ r ^ (-2 : ℝ) ≤ p.2.1 ∧
    p.2.1 ≤ 1 ∧ |p.2.2.1| ≤ T ∧ |p.2.2.2.1| ≤ T ∧ |p.2.2.1 - p.2.2.2.1| ≤ r ^ (-νt) ∧
    ‖p.2.2.2.2‖ ≤ r ^ (νt / 20) ∧ |p.1| ≤ 2 + Lb}

/-- The matrix element of the increment `Υ_q(t') - Υ_q(t)` at the parameter `p = (E, δ, t, t', q)`. -/
noncomputable def incEntry (Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M) (χ₁ χ₂ : ℝ → ℝ) (r : ℝ) (x₀ y₀ : Site) (o o' : Fin M)
    (p : Par) : ℂ :=
  ⟪basisVec x₀ o, (upsilonOp Φ χ₁ χ₂ p.1 p.2.1 r p.2.2.2.2 p.2.2.2.1 -
    upsilonOp Φ χ₁ χ₂ p.1 p.2.1 r p.2.2.2.2 p.2.2.1) (basisVec y₀ o')⟫_ℂ

lemma incEntry_eq (Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M) (χ₁ χ₂ : ℝ → ℝ) (r : ℝ) (x₀ y₀ : Site) (o o' : Fin M)
    (p : Par) : incEntry Φ χ₁ χ₂ r x₀ y₀ o o' p =
      ⟪basisVec x₀ o, upsilonOp Φ χ₁ χ₂ p.1 p.2.1 r p.2.2.2.2 p.2.2.2.1 (basisVec y₀ o')⟫_ℂ -
        ⟪basisVec x₀ o, upsilonOp Φ χ₁ χ₂ p.1 p.2.1 r p.2.2.2.2 p.2.2.1 (basisVec y₀ o')⟫_ℂ := by
  rw [incEntry, sub_apply, inner_sub_right]

lemma rpow_neg_two_eq {r : ℝ} (hr : 0 < r) : r ^ (-2 : ℝ) = (r ^ 2)⁻¹ := by
  rw [Real.rpow_neg hr.le]
  norm_cast

lemma coords7_bound {margin Lb T νt r : ℝ} {χ₁ χ₂ : ℝ → ℝ} (hr : 1 ≤ r) (hν : νt ≤ 20) {p : Par}
    (hp : p ∈ incSet margin χ₁ χ₂ Lb T νt r) (hLb : 0 ≤ Lb) (hT : 0 ≤ T) (i : Fin 7) :
    |coords7 p i| ≤ 2 + Lb + T + r := by
  obtain ⟨-, -, hδ, hδ1, ht, ht', -, hq, hE⟩ := hp
  have hr0 : 0 < r := by linarith
  have hδ0 : 0 ≤ p.2.1 := le_trans (by positivity) hδ
  have hqr : ‖p.2.2.2.2‖ ≤ r := by
    refine hq.trans ?_
    calc r ^ (νt / 20) ≤ r ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hr (by linarith)
      _ = r := Real.rpow_one r
  have hqi : ∀ j : Fin 3, |p.2.2.2.2.ofLp j| ≤ 2 + Lb + T + r := fun j => by
    have := PiLp.norm_apply_le p.2.2.2.2 j
    rw [Real.norm_eq_abs] at this
    linarith
  fin_cases i
  · change |p.1| ≤ _
    linarith
  · change |p.2.1| ≤ _
    rw [abs_of_nonneg hδ0]
    linarith
  · change |p.2.2.1| ≤ _
    linarith
  · change |p.2.2.2.1| ≤ _
    linarith
  · exact hqi 0
  · exact hqi 1
  · exact hqi 2

lemma coords7_close {h : ℝ} (hh : 0 < h) {p p' : Par} (e : meshIdx h (coords7 p) = meshIdx h (coords7 p')) :
    |p.1 - p'.1| ≤ h ∧ |p.2.1 - p'.2.1| ≤ h ∧ |p.2.2.1 - p'.2.2.1| ≤ h ∧ |p.2.2.2.1 - p'.2.2.2.1| ≤ h ∧
      ‖p.2.2.2.2 - p'.2.2.2.2‖ ≤ 2 * h := by
  refine ⟨(abs_sub_lt_of_meshIdx_eq hh e 0).le, (abs_sub_lt_of_meshIdx_eq hh e 1).le,
    (abs_sub_lt_of_meshIdx_eq hh e 2).le, (abs_sub_lt_of_meshIdx_eq hh e 3).le, norm_R3_le fun j => ?_⟩
  rw [WithLp.ofLp_sub, Pi.sub_apply]
  fin_cases j
  · exact (abs_sub_lt_of_meshIdx_eq hh e 4).le
  · exact (abs_sub_lt_of_meshIdx_eq hh e 5).le
  · exact (abs_sub_lt_of_meshIdx_eq hh e 6).le

/-- **Interpolation of one matrix element of `Υ_q(t)`** between two parameters at distance `r^{-8}`. -/
lemma entry_close (hAlg : UnboundedSpectral.BorelCalculusAlgebra.Stmt) (hΦ : UnboundedSpectral.IsBorelCalculus A Φ)
    {χ₁ χ₂ : ℝ → ℝ} {Lb K₀ K₁ margin C₀ r : ℝ} (h₁ : ContDiff ℝ ∞ χ₁ ∧ tsupport χ₁ ⊆ Set.Icc (-Lb) Lb)
    (h₂ : ContDiff ℝ ∞ χ₂ ∧ tsupport χ₂ ⊆ Set.Icc (-Lb) Lb) (hK₀₁ : ∀ θ, |χ₁ θ| ≤ K₀) (hK₀₂ : ∀ θ, |χ₂ θ| ≤ K₀)
    (hK₁₁ : ∀ θ, |iteratedDeriv 1 χ₁ θ| ≤ K₁) (hK₁₂ : ∀ θ, |iteratedDeriv 1 χ₂ θ| ≤ K₁) (hK₁0 : 0 ≤ K₁)
    (hLb : 0 ≤ Lb) (hm : 0 ≤ margin) (hC₀ : 0 ≤ C₀) (hr : 1 ≤ r) {E δ s E' δ' s' : ℝ} {q q' : R3}
    (hδ : (r ^ 2)⁻¹ ≤ δ) (hδ' : (r ^ 2)⁻¹ ≤ δ') (hadm₁ : IsAdmissibleCenter margin χ₁ E' δ')
    (hadm₂ : IsAdmissibleCenter margin χ₂ E' δ') (hE : |E - E'| ≤ (r ^ 8)⁻¹) (hδh : |δ - δ'| ≤ (r ^ 8)⁻¹)
    (hs : |s - s'| ≤ (r ^ 8)⁻¹) (hq : ‖q - q'‖ ≤ 2 * (r ^ 8)⁻¹) (x₀ y₀ : Site) (hy₀ : Site.norm y₀ ≤ C₀ * r)
    (htail : ∑' x, (if r ^ 2 < Site.norm (x - y₀) then hsNorm (siteBlock M (colOp Φ χ₂ E δ r s) x y₀) ^ 2 else 0) ≤
      (r ^ 12)⁻¹) (o o' : Fin M) :
    ‖⟪basisVec x₀ o, upsilonOp Φ χ₁ χ₂ E δ r q s (basisVec y₀ o')⟫_ℂ -
        ⟪basisVec x₀ o, upsilonOp Φ χ₁ χ₂ E' δ' r q' s' (basisVec y₀ o')⟫_ℂ‖ ≤
      (2 * K₀ ^ 2 * (C₀ + 1) + 2 * K₀ + K₀ ^ 2 + 2 * K₀ * (K₁ * (Lb + 1) + 2 * K₀)) * (r ^ 4)⁻¹ := by
  have hr0 : 0 < r := by linarith
  have hq' := entry_q_le hAlg hΦ χ₁ χ₂ (norm_colOp_le hAlg hΦ h₁.1.continuous hK₀₁ E δ r s)
    (norm_colOp_le hAlg hΦ h₂.1.continuous hK₀₂ E δ r s) hr hδ hq (by positivity) hC₀ x₀ y₀ hy₀ htail o o'
  have hop := entry_op_le hAlg hΦ χ₁ χ₂ q' (norm_colOp_le hAlg hΦ h₁.1.continuous hK₀₁ E δ r s)
    (norm_colOp_le hAlg hΦ h₂.1.continuous hK₀₂ E δ r s) (norm_colOp_le hAlg hΦ h₁.1.continuous hK₀₁ E' δ' r s')
    (norm_colOp_sub_mesh hAlg hΦ h₁.1 hK₀₁ hK₁₁ h₁.2 hK₁0 hLb hm hr0 hδ hδ' hadm₁ hE hδh hs)
    (norm_colOp_sub_mesh hAlg hΦ h₂.1 hK₀₂ hK₁₂ h₂.2 hK₁0 hLb hm hr0 hδ hδ' hadm₂ hE hδh hs) hr0 hδ hδ' hδh x₀ y₀ o o'
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add hq' hop).trans ?_)
  exact interp3_numeric hr hC₀

/-- **Step 3** (proof of Proposition 20.1). -/
theorem step_three (hAlg : UnboundedSpectral.BorelCalculusAlgebra.Stmt) (hM : 0 < M) {L : List (ℝ → ℝ)} {Lb : ℝ}
    (hLb : 0 ≤ Lb) (hL : ∀ χ ∈ L, ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ Set.Icc (-Lb) Lb) {K₀ K₁ : ℝ}
    (hK₀ : ∀ χ ∈ L, ∀ θ, |χ θ| ≤ K₀) (hK₁ : ∀ χ ∈ L, ∀ θ, |iteratedDeriv 1 χ θ| ≤ K₁) (hK₀0 : 0 ≤ K₀)
    (hK₁0 : 0 ≤ K₁) {margin T C₀ νt D : ℝ} (hm : 0 < margin) (hT : 0 ≤ T) (hC₀ : 0 ≤ C₀) (hν0 : 0 < νt)
    (hν1 : νt < 1) {m₂ : ℕ} (hm₂D : D + 70 ≤ νt * m₂ / 5) {Cc K𝒦 : ℝ} (hCc : 0 ≤ Cc) (hK𝒦 : 0 ≤ K𝒦) :
    ∃ C₃ r₃ : ℝ, ∀ r, r₃ ≤ r → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Φf : Ω → (ℝ → ℂ) → Hil M →L[ℂ] Hil M) (Ωe : Set Ω), MeasurableSet Ωe →
      (∀ χ₁ ∈ L, ∀ χ₂ ∈ L, ∀ E δ : ℝ, IsAdmissibleCenter margin χ₁ E δ → IsAdmissibleCenter margin χ₂ E δ →
        r ^ (-2 : ℝ) ≤ δ → δ ≤ 1 → ∀ x₀ ∈ siteBox (C₀ * r), ∀ y₀ ∈ siteBox (C₀ * r), ∀ (o o' : Fin M) (q : R3)
        (t t' : ℝ),
        IntegrableOn (fun w => ‖⟪basisVec x₀ o, (upsilonOp (Φf w) χ₁ χ₂ E δ r q t' -
          upsilonOp (Φf w) χ₁ χ₂ E δ r q t) (basisVec y₀ o')⟫_ℂ‖ ^ (2 * m₂)) Ωe P ∧
        ∫ w in Ωe, ‖⟪basisVec x₀ o, (upsilonOp (Φf w) χ₁ χ₂ E δ r q t' -
          upsilonOp (Φf w) χ₁ χ₂ E δ r q t) (basisVec y₀ o')⟫_ℂ‖ ^ (2 * m₂) ∂P ≤
          Cc * (K𝒦 * r ^ (νt / 100)) ^ (2 * m₂) * ‖q‖ ^ (2 * m₂) * |t' - t| ^ m₂ *
            √(max |r ^ 2 * (t' - t)| δ⁻¹)) →
      ∃ B : Set Ω, P B ≤ ENNReal.ofReal (C₃ * r ^ (-D)) ∧ ∀ w ∈ Ωe, w ∉ B → ∀ A : Hil M →ₗ.[ℂ] Hil M,
        UnboundedSpectral.IsBorelCalculus A (Φf w) →
        (∀ χ ∈ L, ∀ E δ : ℝ, IsAdmissibleCenter margin χ E δ → r ^ (-2 : ℝ) ≤ δ → δ ≤ 1 → ∀ y₀ : Site,
          Site.norm y₀ ≤ C₀ * r → ∀ t : ℝ, |t| ≤ T →
          ∑' x, (if r ^ 2 < Site.norm (x - y₀) then hsNorm (siteBlock M (colOp (Φf w) χ E δ r t) x y₀) ^ 2
            else 0) ≤ (r ^ 12)⁻¹) →
        ∀ χ₁ ∈ L, ∀ χ₂ ∈ L, ∀ E δ : ℝ, IsAdmissibleCenter margin χ₁ E δ → IsAdmissibleCenter margin χ₂ E δ →
          r ^ (-2 : ℝ) ≤ δ → δ ≤ 1 → ∀ x₀ y₀ : Site, Site.norm x₀ ≤ C₀ * r → Site.norm y₀ ≤ C₀ * r →
          ∀ t t' : ℝ, |t| ≤ T → |t'| ≤ T → |t - t'| ≤ r ^ (-νt) → ∀ q : R3, ‖q‖ ≤ r ^ (νt / 20) →
            matOpNorm (siteBlock M (upsilonOp (Φf w) χ₁ χ₂ E δ r q t' - upsilonOp (Φf w) χ₁ χ₂ E δ r q t) x₀ y₀) ≤
              r ^ (-(νt / 3)) := by
  classical
  set Llip : ℝ := K₁ * (Lb + 1) + 2 * K₀ with hLlip
  set Cst : ℝ := 2 * K₀ ^ 2 * (C₀ + 1) + 2 * K₀ + K₀ ^ 2 + 2 * K₀ * Llip with hCst
  have hCst0 : 0 ≤ Cst := by positivity
  set β₀ : ℝ := Cc * K𝒦 ^ (2 * m₂) * (2 * M) ^ (2 * m₂) with hβ₀
  have hβ₀0 : 0 ≤ β₀ := by positivity
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.2 hM
  refine ⟨L.length ^ 2 * (2 * C₀ + 3) ^ 6 * M ^ 2 * (8 + 2 * Lb + 2 * T) ^ 7 * β₀, max 1 (4 * M * Cst), ?_⟩
  intro r hr Ω _ P _ Φf Ωe hΩe hchar
  have hr1 : 1 ≤ r := (le_max_left _ _).trans hr
  have hr0 : 0 < r := by linarith
  have hrC : 4 * M * Cst ≤ r := (le_max_right _ _).trans hr
  set h : ℝ := (r ^ 8)⁻¹ with hh
  have hh0 : 0 < h := by positivity
  set thr : ℝ := r ^ (-(νt / 3)) / (2 * M) with hthr
  have hthr0 : 0 < thr := by positivity
  set a : ℝ := thr ^ (2 * m₂) with ha
  have ha0 : 0 < a := by positivity
  set β : ℝ := β₀ * r ^ (1 - νt * m₂ / 5) with hβ
  set J := meshBox 7 h (2 + Lb + T + r) with hJ
  set I := L.toFinset ×ˢ L.toFinset ×ˢ siteBox (C₀ * r) ×ˢ siteBox (C₀ * r) ×ˢ
    (Finset.univ : Finset (Fin M)) ×ˢ (Finset.univ : Finset (Fin M)) with hI
  have key : ∀ idx : (ℝ → ℝ) × (ℝ → ℝ) × Site × Site × Fin M × Fin M, ∃ (rep : Par → Par) (Bs : Set Ω),
      P Bs ≤ (J.card : ℝ≥0∞) * ENNReal.ofReal β ∧
      (idx ∈ I → ∀ p ∈ incSet margin idx.1 idx.2.1 Lb T νt r, rep p ∈ incSet margin idx.1 idx.2.1 Lb T νt r ∧
        meshIdx h (coords7 (rep p)) = meshIdx h (coords7 p) ∧
        Ωe ∩ {w | a ≤ ‖incEntry (Φf w) idx.1 idx.2.1 r idx.2.2.1 idx.2.2.2.1 idx.2.2.2.2.1 idx.2.2.2.2.2 (rep p)‖ ^
          (2 * m₂)} ⊆ Bs) := by
    rintro ⟨χ₁, χ₂, x₀, y₀, o, o'⟩
    by_cases hidx : (χ₁, χ₂, x₀, y₀, o, o') ∈ I
    · simp only [hI, Finset.mem_product, List.mem_toFinset, Finset.mem_univ, and_true] at hidx
      obtain ⟨hχ₁, hχ₂, hx₀, hy₀⟩ := hidx
      have hbad : ∀ p ∈ incSet margin χ₁ χ₂ Lb T νt r,
          P (Ωe ∩ {w | a ≤ ‖incEntry (Φf w) χ₁ χ₂ r x₀ y₀ o o' p‖ ^ (2 * m₂)}) ≤ ENNReal.ofReal β := by
        rintro ⟨E, δ, t, t', q⟩ ⟨hadm₁, hadm₂, hδ, hδ1, -, -, htt, hq, -⟩
        obtain ⟨hint, hbd⟩ := hchar χ₁ hχ₁ χ₂ hχ₂ E δ hadm₁ hadm₂ hδ hδ1 x₀ hx₀ y₀ hy₀ o o' q t t'
        refine (markov_on hΩe (fun w => by positivity) hint ha0).trans (ENNReal.ofReal_le_ofReal ?_)
        refine (div_le_div_of_nonneg_right hbd ha0.le).trans ?_
        rw [ha, hthr]
        rw [rpow_neg_two_eq hr0] at hδ
        have hts : |t' - t| ≤ r ^ (-νt) := by rw [abs_sub_comm]; exact htt
        exact inc_numeric hr1 hν0 hCc hK𝒦 hM0 (norm_nonneg q) hq hts hδ
      obtain ⟨rep, Bs, hPB, hrep⟩ := mesh_union P (incSet margin χ₁ χ₂ Lb T νt r) (fun p => meshIdx h (coords7 p)) J
        (fun p hp => meshIdx_mem hh0 (coords7_bound hr1 (by linarith) hp hLb hT)) _ hbad
      exact ⟨rep, Bs, hPB, fun _ => hrep⟩
    · exact ⟨id, ∅, by simp, fun h' => absurd h' hidx⟩
  choose rep Bs hBs using key
  refine ⟨⋃ idx ∈ I, Bs idx, ?_, ?_⟩
  · -- the probability of the union
    refine (measure_biUnion_finset_le I Bs).trans ?_
    refine (Finset.sum_le_sum fun idx _ => (hBs idx).1).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hIc : (I.card : ℝ) = (L.toFinset.card : ℝ) ^ 2 * ((siteBox (C₀ * r)).card : ℝ) ^ 2 * (M : ℝ) ^ 2 := by
      rw [hI]
      simp only [Finset.card_product, Finset.card_univ, Fintype.card_fin]
      push_cast
      ring
    have hL' : (L.toFinset.card : ℝ) ≤ L.length := by exact_mod_cast List.toFinset_card_le L
    have hS : ((siteBox (C₀ * r)).card : ℝ) ≤ (2 * C₀ + 3) ^ 3 * r ^ 3 := by
      refine (card_siteBox_le (by positivity)).trans ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by nlinarith) 3
    have hJc := card_mesh7_le hr1 hLb hT
    have hpow : r ^ (69 : ℕ) * r ^ (1 - νt * m₂ / 5) ≤ r ^ (-D) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hr0]
      exact Real.rpow_le_rpow_of_exponent_le hr1 (by push_cast; linarith)
    have hβ0 : 0 ≤ β := by positivity
    rw [hIc]
    calc (L.toFinset.card : ℝ) ^ 2 * ((siteBox (C₀ * r)).card : ℝ) ^ 2 * (M : ℝ) ^ 2 * ((J.card : ℝ) * β)
        ≤ (L.length : ℝ) ^ 2 * ((2 * C₀ + 3) ^ 3 * r ^ 3) ^ 2 * (M : ℝ) ^ 2 *
            ((8 + 2 * Lb + 2 * T) ^ 7 * r ^ 63 * β) := by gcongr
      _ = L.length ^ 2 * (2 * C₀ + 3) ^ 6 * M ^ 2 * (8 + 2 * Lb + 2 * T) ^ 7 * β₀ *
            (r ^ (69 : ℕ) * r ^ (1 - νt * m₂ / 5)) := by rw [hβ]; ring
      _ ≤ L.length ^ 2 * (2 * C₀ + 3) ^ 6 * M ^ 2 * (8 + 2 * Lb + 2 * T) ^ 7 * β₀ * r ^ (-D) := by gcongr
  · -- the increments outside the union
    intro w hwΩ hwB A hΦ htail χ₁ hχ₁ χ₂ hχ₂ E δ hadm₁ hadm₂ hδ hδ1 x₀ y₀ hx₀ hy₀ t t' ht ht' htt q hq
    have hδr : (r ^ 2)⁻¹ ≤ δ := by rwa [rpow_neg_two_eq hr0] at hδ
    have hδ0 : 0 < δ := lt_of_lt_of_le (by positivity) hδr
    have hthr2 : 0 ≤ r ^ (-(νt / 3)) / M := by positivity
    rw [matOpNorm, ← Matrix.cstar_norm_def]
    refine (QD.Lib.TailsBasics.norm_le_card_mul hthr2 fun o o' => ?_).trans (le_of_eq ?_)
    swap
    · rw [Fintype.card_fin]
      field_simp
    change ‖incEntry (Φf w) χ₁ χ₂ r x₀ y₀ o o' (E, δ, t, t', q)‖ ≤ _
    by_cases hz : (∀ θ, χ₁ θ = 0) ∨ ∀ θ, χ₂ θ = 0
    · rw [incEntry_eq, entry_zero hAlg hΦ hz, entry_zero hAlg hΦ hz, sub_zero, norm_zero]
      exact hthr2
    push Not at hz
    obtain ⟨⟨θ₁, hθ₁⟩, -⟩ := hz
    have hE := abs_le_of_adm (hL χ₁ hχ₁).2 hθ₁ hadm₁ hm.le hδ0.le hδ1
    set p : Par := (E, δ, t, t', q) with hp
    have hpS : p ∈ incSet margin χ₁ χ₂ Lb T νt r := ⟨hadm₁, hadm₂, hδ, hδ1, ht, ht', htt, hq, hE⟩
    set idx : (ℝ → ℝ) × (ℝ → ℝ) × Site × Site × Fin M × Fin M := (χ₁, χ₂, x₀, y₀, o, o') with hidxd
    have hidx : idx ∈ I := by
      simp only [hI, hidxd, Finset.mem_product, List.mem_toFinset, Finset.mem_univ, and_true]
      exact ⟨hχ₁, hχ₂, mem_siteBox hx₀, mem_siteBox hy₀⟩
    obtain ⟨hrepS, hrepI, hrepB⟩ := (hBs idx).2 hidx p hpS
    have hwj : w ∉ Bs idx := fun h' => hwB (Set.mem_biUnion hidx h')
    have hlt : ‖incEntry (Φf w) χ₁ χ₂ r x₀ y₀ o o' (rep idx p)‖ < thr := by
      by_contra hcon
      push Not at hcon
      exact hwj (hrepB ⟨hwΩ, pow_le_pow_left₀ hthr0.le hcon _⟩)
    obtain ⟨hadm₁', hadm₂', hδ', -, -, -, -, -, -⟩ := hrepS
    have hδ'r : (r ^ 2)⁻¹ ≤ (rep idx p).2.1 := by rwa [rpow_neg_two_eq hr0] at hδ'
    obtain ⟨hcE, hcδ, hct, hct', hcq⟩ := coords7_close hh0 hrepI.symm
    have hy₀' := hy₀
    have hclose : ∀ s s' : ℝ, |s| ≤ T → |s - s'| ≤ h →
        ‖⟪basisVec x₀ o, upsilonOp (Φf w) χ₁ χ₂ E δ r q s (basisVec y₀ o')⟫_ℂ -
          ⟪basisVec x₀ o, upsilonOp (Φf w) χ₁ χ₂ (rep idx p).1 (rep idx p).2.1 r (rep idx p).2.2.2.2 s'
            (basisVec y₀ o')⟫_ℂ‖ ≤ Cst * (r ^ 4)⁻¹ := fun s s' hs hss' =>
      entry_close hAlg hΦ (hL χ₁ hχ₁) (hL χ₂ hχ₂) (hK₀ χ₁ hχ₁) (hK₀ χ₂ hχ₂) (hK₁ χ₁ hχ₁) (hK₁ χ₂ hχ₂) hK₁0 hLb hm.le
        hC₀ hr1 hδr hδ'r hadm₁' hadm₂' hcE hcδ hss' hcq x₀ y₀ hy₀
        (htail χ₂ hχ₂ E δ hadm₂ hδ hδ1 y₀ hy₀ s hs) o o'
    have hdiff : ‖incEntry (Φf w) χ₁ χ₂ r x₀ y₀ o o' p - incEntry (Φf w) χ₁ χ₂ r x₀ y₀ o o' (rep idx p)‖ ≤
        2 * Cst * (r ^ 4)⁻¹ := by
      rw [incEntry_eq, incEntry_eq, sub_sub_sub_comm]
      refine (norm_sub_le _ _).trans ?_
      have h1 := hclose t' (rep idx p).2.2.2.1 ht' hct'
      have h2 := hclose t (rep idx p).2.2.1 ht hct
      linarith
    have hsmall : 2 * Cst * (r ^ 4)⁻¹ ≤ thr := by
      have h1 : r ^ (-(1 : ℝ)) ≤ r ^ (-(νt / 3)) := Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)
      rw [Real.rpow_neg_one] at h1
      have h3 : 4 * M * Cst ≤ r ^ 3 := hrC.trans (le_self_pow₀ hr1 (by norm_num))
      have e : 2 * Cst * (r ^ 4)⁻¹ = 4 * M * Cst * (r⁻¹ / (2 * M)) * (r ^ 3)⁻¹ := by
        field_simp
        ring
      rw [e, hthr]
      calc 4 * M * Cst * (r⁻¹ / (2 * M)) * (r ^ 3)⁻¹ ≤ r ^ 3 * (r ^ (-(νt / 3)) / (2 * M)) * (r ^ 3)⁻¹ := by
            gcongr
        _ = r ^ (-(νt / 3)) / (2 * M) := by field_simp
    have htri := norm_le_norm_add_norm_sub' (incEntry (Φf w) χ₁ χ₂ r x₀ y₀ o o' p)
      (incEntry (Φf w) χ₁ χ₂ r x₀ y₀ o o' (rep idx p))
    have e2 : thr + thr = r ^ (-(νt / 3)) / M := by
      rw [hthr]
      field_simp
      ring
    linarith

end QD.Tails
