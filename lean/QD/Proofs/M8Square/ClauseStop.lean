module

public import QD.Proofs.M8Square.StopFirst
public import QD.Lib.ClauseSetOpen

/-!
# Lemma 13.10: the first failure of the clauses of the stop on a stretch is a stopping time

§13.2, proof of Lemma 13.10 (G1'). The clauses (i)-(iii) of the stopping rule are strict inequalities of quantities
continuous along the path (`QD.Lib.ClauseSetOpen.isOpen_body`, with the upper solution continuous in the input,
`exists_continuous_upper`), so along a path continuous on `[a, b]` they hold on a relatively open set of times
(`clauses_open`); "they hold on `[a, t]`" is an event of `ℱ_t` for an adapted path (`measurableSet_forall_stopClauses`). Hence
their first failure `firstFail a b C` is a stopping time (`isStoppingTime_clauses`, from `isStoppingTime_firstFail`).
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal

namespace QD.M8Square

open QD.Lib.ClauseSetOpen QD.Lib.BranchRegularity

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- At one parameter, along a path continuous on `[a, b]`, the times of `[a, b]` at which the clauses hold are open. -/
lemma isOpen_clauses_param (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    (𝒬 : Matrix Λ Λ ℂ) (E μ : ℝ) {ℓ ℓin : ℝ} (hℓ : 0 < ℓ) (hL : 0 < ℓin) (qpol qstar qmax : ℕ) {a b : ℝ} (ha : 0 ≤ a)
    (hb : b < 1) {H : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hHc : ContinuousOn H (Icc a b))
    (hHH : ∀ u, (H u).IsHermitian) (G₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g0 : Λ → ℂ) (j : ℕ) :
    IsOpen (Set.ofPred fun x : Icc a b => ∃ g, IsUpperSolution (H x) (walkMatrix c Λ) x (M8.param E ℓ j) g ∧
      Body (walkMatrix c Λ) 𝒬 ℓin μ qpol qstar qmax (M8.param E ℓ j) x g
        (shiftedResolvent (H x) (walkMatrix c Λ) x (M8.param E ℓ j) g) G₀ g0) := by
  have hz : 0 < (M8.param E ℓ j).im := by
    simp only [M8.param, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, zero_mul, one_mul, zero_add, M8.eta]
    exact mul_pos (pow_pos two_pos j) (Real.rpow_pos_of_pos hℓ _)
  have hHx : Continuous fun x : Icc a b => H x := continuousOn_iff_continuous_domRestrict.1 hHc
  obtain ⟨g, hgc, hg, huniq⟩ := exists_continuous_upper hstab hc0 hc1 hbox hc hdeg hM hz hHx continuous_subtype_val
    (fun x => hHH x) (fun x => ha.trans x.2.1) fun x => x.2.2.trans hb.le
  have hGc : Continuous fun x : Icc a b => shiftedResolvent (H x) (walkMatrix c Λ) x (M8.param E ℓ j) (g x) :=
    continuous_iff_continuousAt.2 fun x => (continuousAt_shiftedResolvent (hg x).2.1.1).comp
      (f := fun x : Icc a b => (H x, (x : ℝ), g x)) (hHx.prodMk (continuous_subtype_val.prodMk hgc)).continuousAt
  have e : (Set.ofPred fun x : Icc a b => ∃ g, IsUpperSolution (H x) (walkMatrix c Λ) x (M8.param E ℓ j) g ∧
      Body (walkMatrix c Λ) 𝒬 ℓin μ qpol qstar qmax (M8.param E ℓ j) x g
        (shiftedResolvent (H x) (walkMatrix c Λ) x (M8.param E ℓ j) g) G₀ g0) =
      Set.ofPred fun x : Icc a b => Body (walkMatrix c Λ) 𝒬 ℓin μ qpol qstar qmax (M8.param E ℓ j) x (g x)
        (shiftedResolvent (H x) (walkMatrix c Λ) x (M8.param E ℓ j) (g x)) G₀ g0 := by
    ext x
    refine ⟨fun ⟨g', hg', hb'⟩ => ?_, fun h => ⟨g x, hg x, h⟩⟩
    rw [huniq x g' hg'] at hb'
    exact hb'
  rw [e]
  exact isOpen_body (fun x j => hc0.le.trans (hc x j)) hdeg 𝒬 hL μ qpol qstar qmax hz continuous_subtype_val
    (fun x => ha.trans x.2.1) (fun x => x.2.2.trans_lt hb) hgc hGc continuous_const continuous_const

/-- **Along a path continuous on `[a, b]`, the clauses hold on a relatively open set of times.** -/
theorem clauses_open (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    (𝒬 : Matrix Λ Λ ℂ) (E μ : ℝ) {ℓ ℓin : ℝ} (hℓ : 0 < ℓ) (hL : 0 < ℓin) (qpol qstar qmax : ℕ) {a b : ℝ≥0}
    (hb : (b : ℝ) < 1) (H₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g₀ : ℕ → Λ → ℂ) {H : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hHc : ContinuousOn H (Icc (a : ℝ) b)) (hHH : ∀ u, (H u).IsHermitian) :
    ∃ U : Set ℝ≥0, IsOpen U ∧ ∀ u ∈ Icc a b,
      (M8.StopClausesAt (walkMatrix c Λ) 𝒬 E ℓ ℓin μ qpol qstar H₀ g₀ u (H u) qmax ↔ u ∈ U) := by
  set V : Set (Icc (a : ℝ) b) := ⋂ j ∈ Iic (M8.jFin ℓ ℓin), {x | ∃ g,
    IsUpperSolution (H x) (walkMatrix c Λ) x (M8.param E ℓ j) g ∧
      Body (walkMatrix c Λ) 𝒬 ℓin μ qpol qstar qmax (M8.param E ℓ j) x g
        (shiftedResolvent (H x) (walkMatrix c Λ) x (M8.param E ℓ j) g)
        (shiftedResolvent H₀ (walkMatrix c Λ) (M8.startTime ℓin) (M8.param E ℓ j) (g₀ j)) (g₀ j)} with hV
  have hVo : IsOpen V := (finite_Iic _).isOpen_biInter fun j _ =>
    isOpen_clauses_param hstab hc0 hc1 hbox hc hdeg hM 𝒬 E μ hℓ hL qpol qstar qmax a.2 hb hHc hHH _ _ j
  obtain ⟨U', hU'o, hU'⟩ := isOpen_induced_iff.1 hVo
  refine ⟨NNReal.toReal ⁻¹' U', hU'o.preimage NNReal.continuous_coe, fun u hu => ?_⟩
  have hu' : (u : ℝ) ∈ Icc (a : ℝ) b := ⟨NNReal.coe_le_coe.2 hu.1, NNReal.coe_le_coe.2 hu.2⟩
  have h1 : (⟨u, hu'⟩ : Icc (a : ℝ) b) ∈ V ↔ (u : ℝ) ∈ U' := by rw [← hU']; rfl
  rw [mem_preimage, ← h1, hV]
  simp only [mem_iInter, mem_Iic, mem_ofPred_eq]
  rfl

variable {Ω : Type} {mΩ : MeasurableSpace Ω}

/-- **The first failure of the clauses on a stretch is a stopping time**, for an adapted input continuous on `[a, b]`. -/
theorem isStoppingTime_clauses (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    (𝒬 : Matrix Λ Λ ℂ) (E μ : ℝ) {ℓ ℓin : ℝ} (hℓ : 0 < ℓ) (hL : 0 < ℓin) (qpol qstar qmax : ℕ) {ℱ : Filtration ℝ≥0 mΩ}
    {a b : ℝ≥0} (hab : a ≤ b) (hb : (b : ℝ) < 1) {H₀ : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₀ : Ω → ℕ → Λ → ℂ}
    {H : ℝ → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH₀m : Measurable[ℱ a] H₀)
    (hg₀m : ∀ j, Measurable[ℱ a] fun ω => g₀ ω j)
    (hHm : ∀ (t : ℝ≥0) (u : ℝ), (a : ℝ) ≤ u → u ≤ t → Measurable[ℱ t] (H u))
    (hHc : ∀ ω, ContinuousOn (fun u => H u ω) (Icc (a : ℝ) b)) (hHH : ∀ u ω, (H u ω).IsHermitian) :
    IsStoppingTime ℱ fun ω => (firstFail a b (fun u ω =>
      M8.StopClausesAt (walkMatrix c Λ) 𝒬 E ℓ ℓin μ qpol qstar (H₀ ω) (g₀ ω) u (H u ω) qmax) ω : WithTop ℝ≥0) := by
  refine isStoppingTime_firstFail hab (fun ω => clauses_open hstab hc0 hc1 hbox hc hdeg hM 𝒬 E μ hℓ hL qpol qstar qmax hb
    (H₀ ω) (g₀ ω) (hHc ω) fun u => hHH u ω) fun t hat htb => ?_
  have e : {ω | ∀ u ∈ Icc a t, M8.StopClausesAt (walkMatrix c Λ) 𝒬 E ℓ ℓin μ qpol qstar (H₀ ω) (g₀ ω) u (H u ω) qmax} =
      {ω | ∀ u ∈ Icc (a : ℝ) t, M8.StopClausesAt (walkMatrix c Λ) 𝒬 E ℓ ℓin μ qpol qstar (H₀ ω) (g₀ ω) u (H u ω) qmax} := by
    ext ω
    refine ⟨fun h u hu => ?_, fun h u hu => h u ⟨NNReal.coe_le_coe.2 hu.1, NNReal.coe_le_coe.2 hu.2⟩⟩
    have hu0 : 0 ≤ u := a.2.trans hu.1
    have := h u.toNNReal ⟨Real.le_toNNReal_iff_coe_le hu0 |>.2 hu.1, Real.toNNReal_le_iff_le_coe.2 hu.2⟩
    rwa [Real.coe_toNNReal _ hu0] at this
  rw [e]
  let _ : MeasurableSpace Ω := ℱ t
  exact measurableSet_forall_stopClauses hstab hc0 hc1 hbox hc hdeg hM 𝒬 E μ hℓ hL qpol qstar qmax a.2
    ((NNReal.coe_lt_coe.2 htb).trans hb) ((hH₀m.mono (ℱ.mono hat) le_rfl))
    (fun j => (hg₀m j).mono (ℱ.mono hat) le_rfl) (fun u hu => hHm t u hu.1 hu.2)
    (fun ω => (hHc ω).mono (Icc_subset_Icc le_rfl (NNReal.coe_le_coe.2 htb.le))) hHH

end QD.M8Square
