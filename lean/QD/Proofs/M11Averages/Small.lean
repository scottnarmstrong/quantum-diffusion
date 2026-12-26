module

public import QD.Proofs.M11Averages.Cells

/-!
# Lemma 16.10: (16.31) for the four residuals (proof of Lemma 16.10)

Outside the union of the failure events of `Cells` for `Y_0, Y_1, Y_2, Y_3`, on every cell
`∑_i ‖Y_i‖_{2,Q} ≤ ∑_i ‖Y_i‖_st + 4J^{-c_av} ≤ CJ^{-c_st} + 4J^{-c_av} ≤ (|C| + 4)J^{-c_av}` by (16.27).
-/

@[expose] public section

open MeasureTheory

namespace QD.M11Averages

open QD.Lib.HomogStat

variable {M : ℕ} {cstar : ℝ} {P : Measure (Input M)} [IsProbabilityMeasure P] {Rdep : ℕ} {J b : ℝ}

/-- **(16.31) for the four residuals**, with the count of cells left. -/
theorem small_of (hInd : IndepHyp P Rdep) (hsh : ∀ z, MeasurePreserving (inputShift z) P P)
    (hC3 : ∀ᵐ ω ∂P, ω ∈ C3Set cstar) (hJ : 18 ≤ J) (hJR : (Rdep : ℝ) + 4 ≤ J)
    {Y₀ : Input M → ℝ} {Y : Fin 3 → Input M → Option (Fin 3) → ℝ}
    (hrad0 : HasInputRadius (J ^ (123 : ℝ)) Y₀) (hrad : ∀ i, HasInputRadius (J ^ (123 : ℝ)) (Y i))
    (hm0 : SMeas cstar Y₀) (hm : ∀ i, FMeas cstar (Y i)) (hL20 : MemLp Y₀ 2 P)
    (hL2 : ∀ i c, MemLp (fun ω => Y i ω c) 2 P) (hb0 : 0 < b)
    (hbY0 : ∀ ω ∈ C3Set cstar, ∀ Q, IsBoxWithSidesAtLeast (J ^ (125 : ℝ)) Q →
      boxRms Q (fun x (_ : Unit) => Y₀ (inputShift x ω)) ≤ b)
    (hbY : ∀ ω ∈ C3Set cstar, ∀ Q, IsBoxWithSidesAtLeast (J ^ (125 : ℝ)) Q → ∀ i,
      boxRms Q (fun x => Y i (inputShift x ω)) ≤ b)
    {Cc cst C cav : ℝ} (hst : stNorm P (fun ω (_ : Unit) => Y₀ ω) + ∑ i, stNorm P (Y i) ≤ Cc * J ^ (-cst))
    (hcav : cav ≤ cst) (hC : |Cc| + 4 ≤ C)
    {Λ : Finset Site} (Pt : Finpartition Λ) (hPt : ∀ Q ∈ Pt.parts, IsBoxWithSidesAtLeast (J ^ (150 : ℝ)) Q) :
    P {ω | ¬ ∀ Q ∈ Pt.parts, boxRms Q (fun x (_ : Unit) => Y₀ (inputShift x ω)) +
        ∑ i : Fin 3, boxRms Q (fun x => Y i (inputShift x ω)) ≤ C * J ^ (-cav)} ≤
      Pt.parts.card * ENNReal.ofReal (32 * Real.exp (-(1 / (2048 * b ^ 4) * J ^ (75 - 4 * cav)))) := by
  set x := J ^ (-cav) with hx
  set e := ENNReal.ofReal (8 * Real.exp (-(1 / (2048 * b ^ 4) * J ^ (75 - 4 * cav)))) with he
  have hJ0 : 0 < J := by linarith
  have hx0 : 0 < x := Real.rpow_pos_of_pos hJ0 _
  set Z : Input M → Unit → ℝ := fun ω _ => Y₀ ω with hZ
  have hradZ : HasInputRadius (J ^ (123 : ℝ)) Z := fun ω ω' h => congrArg (fun y (_ : Unit) => y) (hrad0 ω ω' h)
  set G₀ := {ω | ∃ Q ∈ Pt.parts, ¬ boxRms Q (fun x => Z (inputShift x ω)) ≤ stNorm P Z + x} with hG₀
  set G : Fin 3 → Set (Input M) :=
    fun i => {ω | ∃ Q ∈ Pt.parts, ¬ boxRms Q (fun x => Y i (inputShift x ω)) ≤ stNorm P (Y i) + x} with hG
  have h₀ : P G₀ ≤ Pt.parts.card * e :=
    field_cells hInd hsh hC3 hJ hJR hradZ (fun _ => hm0) (fun _ => hL20) hb0 hbY0 Pt hPt
  have hi : ∀ i, P (G i) ≤ Pt.parts.card * e := fun i =>
    field_cells hInd hsh hC3 hJ hJR (hrad i) (hm i) (hL2 i) hb0 (fun ω hω Q hQ => hbY ω hω Q hQ i) Pt hPt
  have hsub : {ω | ¬ ∀ Q ∈ Pt.parts, boxRms Q (fun x (_ : Unit) => Y₀ (inputShift x ω)) +
      ∑ i : Fin 3, boxRms Q (fun x => Y i (inputShift x ω)) ≤ C * x} ⊆ G₀ ∪ (G 0 ∪ (G 1 ∪ G 2)) := by
    intro ω hω
    by_contra hc
    simp only [Set.mem_union, not_or, hG₀, hG, Set.mem_ofPred_eq, not_exists, not_and, not_not] at hc
    obtain ⟨c0, c1, c2, c3⟩ := hc
    apply hω
    intro Q hQ
    have hcst : Cc * J ^ (-cst) ≤ |Cc| * x := by
      have h1 : J ^ (-cst) ≤ x := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have h2 : 0 ≤ J ^ (-cst) := (Real.rpow_pos_of_pos hJ0 _).le
      calc Cc * J ^ (-cst) ≤ |Cc| * J ^ (-cst) := mul_le_mul_of_nonneg_right (le_abs_self _) h2
        _ ≤ |Cc| * x := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    have hCx : (|Cc| + 4) * x ≤ C * x := mul_le_mul_of_nonneg_right hC hx0.le
    rw [Fin.sum_univ_three] at hst ⊢
    have d0 := c0 Q hQ
    have d1 := c1 Q hQ
    have d2 := c2 Q hQ
    have d3 := c3 Q hQ
    nlinarith
  calc P {ω | ¬ ∀ Q ∈ Pt.parts, boxRms Q (fun x (_ : Unit) => Y₀ (inputShift x ω)) +
        ∑ i : Fin 3, boxRms Q (fun x => Y i (inputShift x ω)) ≤ C * x}
      ≤ P (G₀ ∪ (G 0 ∪ (G 1 ∪ G 2))) := measure_mono hsub
    _ ≤ P G₀ + (P (G 0) + (P (G 1) + P (G 2))) :=
        (measure_union_le _ _).trans (add_le_add le_rfl ((measure_union_le _ _).trans
          (add_le_add le_rfl (measure_union_le _ _))))
    _ ≤ Pt.parts.card * e + (Pt.parts.card * e + (Pt.parts.card * e + Pt.parts.card * e)) :=
        add_le_add h₀ (add_le_add (hi 0) (add_le_add (hi 1) (hi 2)))
    _ = Pt.parts.card * ENNReal.ofReal (32 * Real.exp (-(1 / (2048 * b ^ 4) * J ^ (75 - 4 * cav)))) := by
        have e32 : ENNReal.ofReal (32 * Real.exp (-(1 / (2048 * b ^ 4) * J ^ (75 - 4 * cav)))) = 4 * e := by
          rw [he, ← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]
          ring_nf
        rw [e32]
        ring

end QD.M11Averages
