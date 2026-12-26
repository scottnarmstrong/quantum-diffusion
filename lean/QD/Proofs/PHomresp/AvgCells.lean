module

public import QD.Proofs.PHomresp.CommBound
public import QD.Proofs.PHomresp.CellGrid

/-!
# Proposition 16.3: (16.30) on the cells and their neighbours (proof of Proposition 16.3)

(16.30) bounds, on every box with sides at least `J^{125}`, the root mean squares of `p^{(i)}`, `Y`, `Y₀` by `C` and those of
`v^{(i)}`, `Σ`, `Σ₀` by `C R_c`. `avg_terms` splits the sum into the single bounds used by the residual; `boxRms_shift` and
`isBox_shift` move them to the translated cells, `isBox_boxPlus` to the enlarged cells of the commutator.
-/

@[expose] public section

namespace QD.PHomresp

open QD.Lib.ResponseWeight

variable {M : ℕ}

lemma boxRms_smul {κ : Type*} [Fintype κ] (Q : Finset Site) (Y : Site → κ → ℝ) (c : ℝ) :
    boxRms Q (fun x k => c * Y x k) = |c| * boxRms Q Y := by
  unfold boxRms
  simp only [mul_pow, ← Finset.mul_sum]
  rw [mul_left_comm, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

lemma box_shift (lo hi e : Site) : box (lo + e) (hi + e) = (box lo hi).map (addRightEmbedding e) := by
  ext x
  simp only [box, Finset.mem_Icc, Finset.mem_map, addRightEmbedding_apply, Pi.le_def]
  constructor
  · intro h
    refine ⟨x - e, ⟨fun i => ?_, fun i => ?_⟩, by simp⟩
    · have := h.1 i
      simp only [Pi.add_apply, Pi.sub_apply] at this ⊢
      linarith
    · have := h.2 i
      simp only [Pi.add_apply, Pi.sub_apply] at this ⊢
      linarith
  · rintro ⟨y, hy, rfl⟩
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have := hy.1 i
      simp only [Pi.add_apply]
      linarith
    · have := hy.2 i
      simp only [Pi.add_apply]
      linarith

lemma boxRms_shift {κ : Type*} [Fintype κ] (lo hi e : Site) (Y : Site → κ → ℝ) :
    boxRms (box lo hi) (fun x => Y (x + e)) = boxRms (box (lo + e) (hi + e)) Y := by
  unfold boxRms
  rw [box_shift, Finset.card_map, Finset.sum_map]
  rfl

lemma isBox_shift {L : ℝ} {lo hi : Site} (e : Site) (h : lo ≤ hi) (hs : ∀ i, L ≤ (boxSide lo hi i : ℝ)) :
    IsBoxWithSidesAtLeast L (box (lo + e) (hi + e)) := by
  refine ⟨lo + e, hi + e, fun i => ?_, rfl, fun i => ?_⟩
  · have := h i
    simp only [Pi.add_apply]
    linarith
  · have := hs i
    simp only [boxSide, Pi.add_apply] at this ⊢
    have e2 : hi i + e i - (lo i + e i) + 1 = hi i - lo i + 1 := by ring
    rw [e2]
    exact this

lemma isBox_boxPlus {L : ℝ} (J : ℝ) {lo hi : Site} (h : lo ≤ hi) (hs : ∀ i, L ≤ (boxSide lo hi i : ℝ)) :
    IsBoxWithSidesAtLeast L (boxPlus J lo hi) := by
  refine ⟨_, _, fun i => ?_, rfl, fun i => ?_⟩
  · have := h i
    simp only
    linarith
  · have := hs i
    simp only [boxSide] at this ⊢
    push_cast at this ⊢
    have h0 : (0 : ℝ) ≤ ((⌈J ^ (101 : ℝ)⌉₊ : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith

/-- **The single bounds of (16.30).** -/
lemma avg_terms {Q : Finset Site} {C Rc : ℝ} (hRc : 0 < Rc) (ω : Input M) (v w : Fin 3 → Input M → ℝ)
    (Sig : Fin 3 → Input M → Fin 3 → Fin 3 → ℝ) (Sig₀ : Input M → Fin 3 → ℝ) (Y : Fin 3 → Input M → Option (Fin 3) → ℝ)
    (Y₀ : Input M → ℝ)
    (h : (∑ i : Fin 3, (boxRms Q (fun x => ptOf v w i (inputShift x ω)) +
          Rc⁻¹ * boxRms Q (fun x (_ : Unit) => v i (inputShift x ω)))) +
        (boxRms Q (fun x (_ : Unit) => Y₀ (inputShift x ω)) + Rc⁻¹ * boxRms Q (fun x => Sig₀ (inputShift x ω))) +
        (∑ i : Fin 3, (boxRms Q (fun x => Y i (inputShift x ω)) +
          Rc⁻¹ * boxRms Q (fun x (kl : Fin 3 × Fin 3) => Sig i (inputShift x ω) kl.1 kl.2))) ≤ C) :
    (∀ i, boxRms Q (liftField (ptOf v w i) ω) ≤ C) ∧
      (∀ i, boxRms Q (fun x (_ : Unit) => v i (inputShift x ω)) ≤ C * Rc) ∧
      (∀ k, boxRms Q (fun x (_ : Unit) => Sig₀ (inputShift x ω) k) ≤ C * Rc) ∧
      (∀ i k l, boxRms Q (fun x (_ : Unit) => Sig i (inputShift x ω) k l) ≤ C * Rc) ∧
      (∀ i, boxRms Q (fun x (_ : Unit) => w i (inputShift x ω)) ≤ C) := by
  have hn : ∀ {κ : Type} [Fintype κ] (Y : Site → κ → ℝ), 0 ≤ boxRms Q Y := fun Y => boxRms_nonneg Q Y
  have hRi : 0 < Rc⁻¹ := inv_pos.2 hRc
  -- each summand is at most `C`
  have hsum1 : ∀ i, boxRms Q (fun x => ptOf v w i (inputShift x ω)) + Rc⁻¹ * boxRms Q (fun x (_ : Unit) => v i (inputShift x ω)) ≤
      C := fun i => by
    have h1 : boxRms Q (fun x => ptOf v w i (inputShift x ω)) + Rc⁻¹ * boxRms Q (fun x (_ : Unit) => v i (inputShift x ω)) ≤
        ∑ i : Fin 3, (boxRms Q (fun x => ptOf v w i (inputShift x ω)) +
          Rc⁻¹ * boxRms Q (fun x (_ : Unit) => v i (inputShift x ω))) :=
      Finset.single_le_sum (f := fun i => boxRms Q (fun x => ptOf v w i (inputShift x ω)) +
          Rc⁻¹ * boxRms Q (fun x (_ : Unit) => v i (inputShift x ω)))
        (fun j _ => add_nonneg (hn _) (mul_nonneg hRi.le (hn _))) (Finset.mem_univ i)
    have h2 := add_nonneg (hn (fun x (_ : Unit) => Y₀ (inputShift x ω))) (mul_nonneg hRi.le (hn (fun x => Sig₀ (inputShift x ω))))
    have h3 : 0 ≤ ∑ i : Fin 3, (boxRms Q (fun x => Y i (inputShift x ω)) +
          Rc⁻¹ * boxRms Q (fun x (kl : Fin 3 × Fin 3) => Sig i (inputShift x ω) kl.1 kl.2)) :=
      Finset.sum_nonneg fun j _ => add_nonneg (hn _) (mul_nonneg hRi.le (hn _))
    linarith
  have hsum2 : Rc⁻¹ * boxRms Q (fun x => Sig₀ (inputShift x ω)) ≤ C := by
    have h1 : 0 ≤ ∑ i : Fin 3, (boxRms Q (fun x => ptOf v w i (inputShift x ω)) +
          Rc⁻¹ * boxRms Q (fun x (_ : Unit) => v i (inputShift x ω))) :=
      Finset.sum_nonneg fun j _ => add_nonneg (hn _) (mul_nonneg hRi.le (hn _))
    have h3 : 0 ≤ ∑ i : Fin 3, (boxRms Q (fun x => Y i (inputShift x ω)) +
          Rc⁻¹ * boxRms Q (fun x (kl : Fin 3 × Fin 3) => Sig i (inputShift x ω) kl.1 kl.2)) :=
      Finset.sum_nonneg fun j _ => add_nonneg (hn _) (mul_nonneg hRi.le (hn _))
    have := hn (fun x (_ : Unit) => Y₀ (inputShift x ω))
    linarith
  have hsum3 : ∀ i, Rc⁻¹ * boxRms Q (fun x (kl : Fin 3 × Fin 3) => Sig i (inputShift x ω) kl.1 kl.2) ≤ C := fun i => by
    have h1 : 0 ≤ ∑ i : Fin 3, (boxRms Q (fun x => ptOf v w i (inputShift x ω)) +
          Rc⁻¹ * boxRms Q (fun x (_ : Unit) => v i (inputShift x ω))) :=
      Finset.sum_nonneg fun j _ => add_nonneg (hn _) (mul_nonneg hRi.le (hn _))
    have h2 := add_nonneg (hn (fun x (_ : Unit) => Y₀ (inputShift x ω))) (mul_nonneg hRi.le (hn (fun x => Sig₀ (inputShift x ω))))
    have h3 : boxRms Q (fun x => Y i (inputShift x ω)) +
          Rc⁻¹ * boxRms Q (fun x (kl : Fin 3 × Fin 3) => Sig i (inputShift x ω) kl.1 kl.2) ≤
        ∑ i : Fin 3, (boxRms Q (fun x => Y i (inputShift x ω)) +
          Rc⁻¹ * boxRms Q (fun x (kl : Fin 3 × Fin 3) => Sig i (inputShift x ω) kl.1 kl.2)) :=
      Finset.single_le_sum (f := fun i => boxRms Q (fun x => Y i (inputShift x ω)) +
          Rc⁻¹ * boxRms Q (fun x (kl : Fin 3 × Fin 3) => Sig i (inputShift x ω) kl.1 kl.2))
        (fun j _ => add_nonneg (hn _) (mul_nonneg hRi.le (hn _))) (Finset.mem_univ i)
    have := hn (fun x => Y i (inputShift x ω))
    linarith
  have hmul : ∀ {X : ℝ}, Rc⁻¹ * X ≤ C → X ≤ C * Rc := fun {X} hX => by
    rwa [inv_mul_le_iff₀ hRc, mul_comm] at hX
  refine ⟨fun i => ?_, fun i => ?_, fun k => ?_, fun i k l => ?_, fun i => ?_⟩
  · have := hsum1 i
    have := mul_nonneg hRi.le (hn (fun x (_ : Unit) => v i (inputShift x ω)))
    change boxRms Q (fun x => ptOf v w i (inputShift x ω)) ≤ C
    linarith
  · have := hn (fun x => ptOf v w i (inputShift x ω))
    exact hmul (by linarith [hsum1 i])
  · exact (boxRms_comp_le Q (fun x => Sig₀ (inputShift x ω)) k).trans (hmul hsum2)
  · exact (boxRms_comp_le Q (fun x (kl : Fin 3 × Fin 3) => Sig i (inputShift x ω) kl.1 kl.2) (k, l)).trans (hmul (hsum3 i))
  · have h1 := boxRms_comp_le Q (fun x => ptOf v w i (inputShift x ω)) none
    have h2 := hsum1 i
    have := mul_nonneg hRi.le (hn (fun x (_ : Unit) => v i (inputShift x ω)))
    exact h1.trans (by linarith)

end QD.PHomresp
