module

public import QD.Proofs.PHomresp.AvgCells

/-!
# Proposition 16.3: the corrector fields on the cells

For a partition `Pt` of the cube into boxes with sides between `m = ⌈J^{150}⌉` and `2m - 1` (`exists_cells`), and a sample on which
(16.30) holds on all boxes with sides at least `J^{125}` and (16.31) on the cells, `cell_bounds` gives every bound on
the cells used by the residual (`residual_le`) and the mass average (`avg_mass_le`): the diameters, the translated potentials
(`C R_c`), the corrector fields (`C`) on the cells and on their enlargements, the potentials `Σ`, `Σ₀` (`C R_c`), and the
residuals `Y`, `Y₀` (`C J^{-c_av}`).
-/

@[expose] public section

namespace QD.PHomresp

open QD.Lib.ResponseWeight

variable {M : ℕ}

/-- The cells: boxes with sides between `m` and `2m - 1`. -/
def IsCellPartition {Λ : Finset Site} (m : ℕ) (Pt : Finpartition Λ) : Prop :=
  ∀ Q ∈ Pt.parts, ∃ lo hi : Site, lo ≤ hi ∧ Q = box lo hi ∧ ∀ i, (m : ℤ) ≤ boxSide lo hi i ∧ boxSide lo hi i + 1 ≤ 2 * m

/-- **The bounds on the cells.** -/
theorem cell_bounds {Λ : Finset Site} {J r C Rc δ : ℝ} (hJ : 1 ≤ J) (hRc : 0 < Rc) (Pt : Finpartition Λ)
    (hPt : IsCellPartition ⌈J ^ (150 : ℝ)⌉₊ Pt)
    (hgeo : 3 * (2 * (⌈J ^ (150 : ℝ)⌉₊ : ℝ) + 20 * (⌈J ^ (101 : ℝ)⌉₊ : ℝ)) ≤ r)
    (ω : Input M) (v w : Fin 3 → Input M → ℝ)
    (Sig : Fin 3 → Input M → Fin 3 → Fin 3 → ℝ) (Sig₀ : Input M → Fin 3 → ℝ) (Y : Fin 3 → Input M → Option (Fin 3) → ℝ)
    (Y₀ : Input M → ℝ)
    (hAvg : ∀ Q : Finset Site, IsBoxWithSidesAtLeast (J ^ (125 : ℝ)) Q →
      (∑ i : Fin 3, (boxRms Q (fun x => ptOf v w i (inputShift x ω)) +
          Rc⁻¹ * boxRms Q (fun x (_ : Unit) => v i (inputShift x ω)))) +
        (boxRms Q (fun x (_ : Unit) => Y₀ (inputShift x ω)) + Rc⁻¹ * boxRms Q (fun x => Sig₀ (inputShift x ω))) +
        (∑ i : Fin 3, (boxRms Q (fun x => Y i (inputShift x ω)) +
          Rc⁻¹ * boxRms Q (fun x (kl : Fin 3 × Fin 3) => Sig i (inputShift x ω) kl.1 kl.2))) ≤ C)
    (hsmall : ∀ Q ∈ Pt.parts,
      boxRms Q (fun x (_ : Unit) => Y₀ (inputShift x ω)) + ∑ i : Fin 3, boxRms Q (fun x => Y i (inputShift x ω)) ≤ δ) :
    (∀ Q ∈ Pt.parts, ∀ x ∈ Q, ∀ y ∈ Q, Site.norm (x - y) ≤ r) ∧
    (∀ i j, ∀ Q ∈ Pt.parts, boxRms Q (fun x (_ : Unit) => atS (v i) ω (x + coordVec j)) ≤ C * Rc) ∧
    (∀ i, ∀ Q ∈ Pt.parts, boxRms Q (liftField (ptOf v w i) ω) ≤ C) ∧
    (∀ i k l, ∀ Q ∈ Pt.parts, boxRms Q (fun x (_ : Unit) => sigLat Sig ω i x k l) ≤ C * Rc) ∧
    (∀ i, ∀ Q ∈ Pt.parts, boxRms Q (fun x => Y i (inputShift x ω)) ≤ δ) ∧
    (∀ Q ∈ Pt.parts, ∃ qlo qhi : Site, Q = box qlo qhi ∧ IsBoxWithSidesAtLeast (J ^ (150 : ℝ)) (box qlo qhi) ∧
      (∀ y ∈ boxPlus J qlo qhi, ∀ z ∈ boxPlus J qlo qhi, Site.norm (y - z) ≤ r) ∧
      ∀ i, boxRms (boxPlus J qlo qhi) (liftField (ptOf v w i) ω) ≤ C) ∧
    (∀ i, ∀ Q ∈ Pt.parts, boxRms Q (fun x (_ : Unit) => atS (v i) ω x) ≤ C * Rc + J * C) ∧
    (∀ i, ∀ Q ∈ Pt.parts, boxRms Q (fun x (_ : Unit) => J * atS (w i) ω x) ≤ C * Rc + J * C) ∧
    (∀ k, ∀ Q ∈ Pt.parts, boxRms Q (fun x (_ : Unit) => Sig₀ (inputShift x ω) k) ≤ C * Rc) ∧
    (∀ Q ∈ Pt.parts, boxRms Q (fun x (_ : Unit) => Y₀ (inputShift x ω)) ≤ δ) := by
  set m := ⌈J ^ (150 : ℝ)⌉₊ with hm
  have hJ150 : J ^ (150 : ℝ) ≤ (m : ℝ) := Nat.le_ceil _
  have hJ125 : J ^ (125 : ℝ) ≤ J ^ (150 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ (by norm_num)
  have hm1 : (1 : ℝ) ≤ J ^ (150 : ℝ) := Real.one_le_rpow hJ (by norm_num)
  have hL0 : (0 : ℝ) ≤ (⌈J ^ (101 : ℝ)⌉₊ : ℝ) := Nat.cast_nonneg _
  -- the cells as boxes
  have hcell : ∀ Q ∈ Pt.parts, ∃ lo hi : Site, lo ≤ hi ∧ Q = box lo hi ∧ (∀ i, J ^ (150 : ℝ) ≤ (boxSide lo hi i : ℝ)) ∧
      ∀ i, (boxSide lo hi i : ℝ) ≤ 2 * m := fun Q hQ => by
    obtain ⟨lo, hi, hle, rfl, hs⟩ := hPt Q hQ
    refine ⟨lo, hi, hle, rfl, fun i => hJ150.trans (by exact_mod_cast (hs i).1), fun i => ?_⟩
    have := (hs i).2
    have : boxSide lo hi i ≤ 2 * (m : ℤ) := by omega
    exact_mod_cast this
  have hbig : ∀ Q ∈ Pt.parts, IsBoxWithSidesAtLeast (J ^ (125 : ℝ)) Q := fun Q hQ => by
    obtain ⟨lo, hi, hle, rfl, hs, -⟩ := hcell Q hQ
    exact ⟨lo, hi, hle, rfl, fun i => hJ125.trans (hs i)⟩
  have hT : ∀ Q ∈ Pt.parts, _ := fun Q hQ => avg_terms hRc ω v w Sig Sig₀ Y Y₀ (hAvg Q (hbig Q hQ))
  have hY : ∀ i, ∀ Q ∈ Pt.parts, boxRms Q (fun x => Y i (inputShift x ω)) ≤ δ := fun i Q hQ => by
    have h := hsmall Q hQ
    have h1 : boxRms Q (fun x => Y i (inputShift x ω)) ≤ ∑ i : Fin 3, boxRms Q (fun x => Y i (inputShift x ω)) :=
      Finset.single_le_sum (f := fun i => boxRms Q (fun x => Y i (inputShift x ω))) (fun j _ => boxRms_nonneg _ _)
        (Finset.mem_univ i)
    have := boxRms_nonneg Q (fun x (_ : Unit) => Y₀ (inputShift x ω))
    linarith
  have hCRc : ∀ i, ∀ Q ∈ Pt.parts, 0 ≤ C := fun i Q hQ => (boxRms_nonneg _ _).trans ((hT Q hQ).1 i)
  refine ⟨fun Q hQ x hx y hy => ?_, fun i j Q hQ => ?_, fun i Q hQ => (hT Q hQ).1 i, fun i k l Q hQ => (hT Q hQ).2.2.2.1 i k l,
    hY, fun Q hQ => ?_, fun i Q hQ => ?_, fun i Q hQ => ?_, fun k Q hQ => (hT Q hQ).2.2.1 k, fun Q hQ => ?_⟩
  · obtain ⟨lo, hi, hle, rfl, -, hs⟩ := hcell Q hQ
    refine (norm_sub_le_of_box hs hx hy).trans ?_
    linarith
  · obtain ⟨lo, hi, hle, rfl, hs, -⟩ := hcell Q hQ
    have e := boxRms_shift lo hi (coordVec j) (fun x (_ : Unit) => v i (inputShift x ω))
    change boxRms (box lo hi) (fun x (_ : Unit) => v i (inputShift (x + coordVec j) ω)) ≤ C * Rc
    rw [e]
    have hb : IsBoxWithSidesAtLeast (J ^ (125 : ℝ)) (box (lo + coordVec j) (hi + coordVec j)) :=
      isBox_shift (coordVec j) hle fun i => hJ125.trans (hs i)
    exact (avg_terms hRc ω v w Sig Sig₀ Y Y₀ (hAvg _ hb)).2.1 i
  · obtain ⟨lo, hi, hle, rfl, hs, hs2⟩ := hcell Q hQ
    refine ⟨lo, hi, rfl, ⟨lo, hi, hle, rfl, hs⟩, fun y hy z hz => ?_, fun i => ?_⟩
    · have hs' : ∀ i, (boxSide (fun i => lo i - 10 * (⌈J ^ (101 : ℝ)⌉₊ : ℤ)) (fun i => hi i + 10 * (⌈J ^ (101 : ℝ)⌉₊ : ℤ)) i : ℝ) ≤
          2 * m + 20 * (⌈J ^ (101 : ℝ)⌉₊ : ℝ) := fun i => by
        have := hs2 i
        simp only [boxSide] at this ⊢
        push_cast at this ⊢
        linarith
      refine (norm_sub_le_of_box hs' hy hz).trans ?_
      linarith
    · have hb : IsBoxWithSidesAtLeast (J ^ (125 : ℝ)) (boxPlus J lo hi) :=
        isBox_boxPlus J hle fun i => hJ125.trans (hs i)
      exact (avg_terms hRc ω v w Sig Sig₀ Y Y₀ (hAvg _ hb)).1 i
  · have h1 := (hT Q hQ).2.1 i
    have hJC : 0 ≤ J * C := mul_nonneg (by linarith) (hCRc i Q hQ)
    exact h1.trans (by linarith)
  · have h1 := (hT Q hQ).2.2.2.2 i
    have e := boxRms_smul Q (fun x (_ : Unit) => w i (inputShift x ω)) J
    change boxRms Q (fun x (_ : Unit) => J * w i (inputShift x ω)) ≤ C * Rc + J * C
    rw [e, abs_of_nonneg (by linarith)]
    have hCR : 0 ≤ C * Rc := mul_nonneg (hCRc i Q hQ) hRc.le
    have := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ J)
    linarith
  · have h := hsmall Q hQ
    have : 0 ≤ ∑ i : Fin 3, boxRms Q (fun x => Y i (inputShift x ω)) := Finset.sum_nonneg fun j _ => boxRms_nonneg _ _
    linarith

end QD.PHomresp
