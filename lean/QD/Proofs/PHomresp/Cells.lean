module

public import QD.Lib.ResponseWeight
public import QD.Defs.M11.Fields
public import Mathlib.Order.Partition.Finpartition

/-!
# Proposition 16.3: weighted sums over a partition into cells ((16.36), proof of Proposition 16.3)

"For a field `Y` on the partition cells we will repeatedly use `r^{-3}∑_{x∈Λ}(1 + |x|/r)^{-10}|Y(x)|² ≤ C sup_Q ‖Y‖²_{2,Q}`. The
supremum of the weight on a cell is at most a constant times its infimum, since `J^{150} ≤ r`. Sum the cell volumes times these
suprema and use integrability in `ℝ³`. By Cauchy–Schwarz, replacing `|Y(x)|²` by `|Y(x)|` on the left gives the bound
`C sup_Q ‖Y‖_{2,Q}`."

For a partition of a finite set of sites into cells of diameter at most `r`:
* `sum_wt_sq_le`: `∑ wt·|Y|² ≤ 2^{10} b² (1 + 2r)³` if every `‖Y‖_{2,Q} ≤ b` (16.36);
* `sum_sq_le_of_wt`: `∑ |Y|² ≤ β² (1 + 2r)³` if `‖Y‖_{2,Q} ≤ β wt(x)` for every cell `Q` and `x ∈ Q` (fields whose cell
  averages decay like the weight, such as a commutator error);
* `sum_wt_abs_le`: `∑ wt·|y| ≤ 2^5 b (1 + 2r)³` (the weighted `ℓ¹` estimate).
-/

@[expose] public section

namespace QD.PHomresp

open QD.Lib.ResponseWeight

variable {S : Finset Site} {κ : Type*} [Fintype κ]

/-- A sum over a finite set is the sum over the parts of a partition. -/
lemma sum_parts (Pt : Finpartition S) (f : Site → ℝ) : ∑ x ∈ S, f x = ∑ Q ∈ Pt.parts, ∑ x ∈ Q, f x := by
  classical
  conv_lhs => rw [← Pt.biUnion_parts]
  exact Finset.sum_biUnion Pt.disjoint

/-- `|Q| ‖Y‖²_{2,Q} = ∑_{x ∈ Q} |Y(x)|²`. -/
lemma card_mul_boxRms_sq {Q : Finset Site} (hQ : Q.Nonempty) (Y : Site → κ → ℝ) :
    (Q.card : ℝ) * boxRms Q Y ^ 2 = ∑ x ∈ Q, ∑ k, Y x k ^ 2 := by
  have hc : (0 : ℝ) < Q.card := by exact_mod_cast hQ.card_pos
  unfold boxRms
  rw [Real.sq_sqrt (mul_nonneg (inv_nonneg.2 hc.le) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)),
    ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]

lemma boxRms_nonneg (Q : Finset Site) (Y : Site → κ → ℝ) : 0 ≤ boxRms Q Y :=
  Real.sqrt_nonneg _

/-- `∑_{x ∈ Q} |Y(x)|² = ∑_{x ∈ Q} ‖Y‖²_{2,Q}`. -/
lemma sum_sq_eq_sum_boxRms {Q : Finset Site} (hQ : Q.Nonempty) (Y : Site → κ → ℝ) :
    ∑ x ∈ Q, ∑ k, Y x k ^ 2 = ∑ _x ∈ Q, boxRms Q Y ^ 2 := by
  rw [← card_mul_boxRms_sq hQ, Finset.sum_const, nsmul_eq_mul]

/-- Sum of squares bound from cell averages decaying like the weight. -/
lemma sum_sq_le_of_wt {r β : ℝ} (hr : 0 < r) (Pt : Finpartition S) (Y : Site → κ → ℝ)
    (hY : ∀ Q ∈ Pt.parts, ∀ x ∈ Q, boxRms Q Y ≤ β * wt r x) :
    ∑ x ∈ S, ∑ k, Y x k ^ 2 ≤ β ^ 2 * (1 + 2 * r) ^ 3 := by
  have hQ : ∀ Q ∈ Pt.parts, ∑ x ∈ Q, ∑ k, Y x k ^ 2 ≤ ∑ x ∈ Q, β ^ 2 * wt r x := by
    intro Q hQ
    rw [sum_sq_eq_sum_boxRms (Pt.nonempty_of_mem_parts hQ)]
    refine Finset.sum_le_sum fun x hx => ?_
    have h0 := boxRms_nonneg Q Y
    have h1 := hY Q hQ x hx
    have hw0 := (wt_pos hr x).le
    have hw1 := wt_le_one hr x
    calc boxRms Q Y ^ 2 ≤ (β * wt r x) ^ 2 := pow_le_pow_left₀ h0 h1 2
      _ = β ^ 2 * (wt r x * wt r x) := by ring
      _ ≤ β ^ 2 * wt r x := by
          gcongr
          nlinarith
  calc ∑ x ∈ S, ∑ k, Y x k ^ 2 = ∑ Q ∈ Pt.parts, ∑ x ∈ Q, ∑ k, Y x k ^ 2 := sum_parts Pt _
    _ ≤ ∑ Q ∈ Pt.parts, ∑ x ∈ Q, β ^ 2 * wt r x := Finset.sum_le_sum hQ
    _ = β ^ 2 * ∑ x ∈ S, wt r x := by rw [← sum_parts Pt, Finset.mul_sum]
    _ ≤ β ^ 2 * (1 + 2 * r) ^ 3 := by
        gcongr
        exact sum_wt_le hr S

/-- **(16.36)**: the weighted sum of squares from bounds of the cell averages, cells of diameter at most `r`. -/
lemma sum_wt_sq_le {r b : ℝ} (hr : 0 < r) (Pt : Finpartition S) (Y : Site → κ → ℝ)
    (hdiam : ∀ Q ∈ Pt.parts, ∀ x ∈ Q, ∀ y ∈ Q, Site.norm (x - y) ≤ r) (hY : ∀ Q ∈ Pt.parts, boxRms Q Y ≤ b) :
    ∑ x ∈ S, wt r x * ∑ k, Y x k ^ 2 ≤ 2 ^ 10 * b ^ 2 * (1 + 2 * r) ^ 3 := by
  have hQ : ∀ Q ∈ Pt.parts, ∑ x ∈ Q, wt r x * ∑ k, Y x k ^ 2 ≤ 2 ^ 10 * b ^ 2 * ∑ x ∈ Q, wt r x := by
    intro Q hQ
    have hne := Pt.nonempty_of_mem_parts hQ
    have hc : (0 : ℝ) < Q.card := by exact_mod_cast hne.card_pos
    -- `wt x ≤ 2^{10}` times the mean of the weight on `Q`
    have hmean : ∀ x ∈ Q, wt r x ≤ 2 ^ 10 * ((Q.card : ℝ)⁻¹ * ∑ y ∈ Q, wt r y) := by
      intro x hx
      have : (Q.card : ℝ) * wt r x ≤ 2 ^ 10 * ∑ y ∈ Q, wt r y := by
        rw [Finset.mul_sum, ← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum fun y hy => wt_le_mul hr (hdiam Q hQ x hx y hy)
      rw [← mul_assoc, mul_comm (2 ^ 10 : ℝ), mul_assoc, le_inv_mul_iff₀ hc]
      linarith
    have hb0 : 0 ≤ boxRms Q Y := boxRms_nonneg Q Y
    have hsq : boxRms Q Y ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hb0 (hY Q hQ) 2
    calc ∑ x ∈ Q, wt r x * ∑ k, Y x k ^ 2
        ≤ ∑ x ∈ Q, 2 ^ 10 * ((Q.card : ℝ)⁻¹ * ∑ y ∈ Q, wt r y) * ∑ k, Y x k ^ 2 :=
          Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_right (hmean x hx)
            (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = 2 ^ 10 * ((Q.card : ℝ)⁻¹ * ∑ y ∈ Q, wt r y) * ∑ x ∈ Q, ∑ k, Y x k ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ = 2 ^ 10 * (∑ y ∈ Q, wt r y) * ((Q.card : ℝ)⁻¹ * ∑ x ∈ Q, ∑ k, Y x k ^ 2) := by ring
      _ = 2 ^ 10 * (∑ y ∈ Q, wt r y) * boxRms Q Y ^ 2 := by
          rw [boxRms, Real.sq_sqrt (mul_nonneg (inv_nonneg.2 hc.le)
            (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))]
      _ ≤ 2 ^ 10 * (∑ y ∈ Q, wt r y) * b ^ 2 := by
          exact mul_le_mul_of_nonneg_left hsq (mul_nonneg (by norm_num) (Finset.sum_nonneg fun y _ => (wt_pos hr y).le))
      _ = 2 ^ 10 * b ^ 2 * ∑ x ∈ Q, wt r x := by ring
  calc ∑ x ∈ S, wt r x * ∑ k, Y x k ^ 2 = ∑ Q ∈ Pt.parts, ∑ x ∈ Q, wt r x * ∑ k, Y x k ^ 2 := sum_parts Pt _
    _ ≤ ∑ Q ∈ Pt.parts, 2 ^ 10 * b ^ 2 * ∑ x ∈ Q, wt r x := Finset.sum_le_sum hQ
    _ = 2 ^ 10 * b ^ 2 * ∑ x ∈ S, wt r x := by rw [← Finset.mul_sum, ← sum_parts Pt]
    _ ≤ 2 ^ 10 * b ^ 2 * (1 + 2 * r) ^ 3 := by
        gcongr
        exact sum_wt_le hr S

/-- Cauchy–Schwarz with the weight: `(∑ wt·|y|)² ≤ (∑ wt)(∑ wt·y²)`. -/
lemma sum_wt_abs_sq_le {r : ℝ} (hr : 0 < r) (T : Finset Site) (y : Site → ℝ) :
    (∑ x ∈ T, wt r x * |y x|) ^ 2 ≤ (∑ x ∈ T, wt r x) * ∑ x ∈ T, wt r x * y x ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq T (fun x => √(wt r x)) (fun x => √(wt r x) * |y x|)
  have e1 : ∀ x, √(wt r x) * (√(wt r x) * |y x|) = wt r x * |y x| := fun x => by
    rw [← mul_assoc, Real.mul_self_sqrt (wt_pos hr x).le]
  have e2 : ∀ x, √(wt r x) ^ 2 = wt r x := fun x => Real.sq_sqrt (wt_pos hr x).le
  have e3 : ∀ x, (√(wt r x) * |y x|) ^ 2 = wt r x * y x ^ 2 := fun x => by
    rw [mul_pow, e2, sq_abs]
  simp only [e1, e2, e3] at h
  exact h

/-- **The weighted `ℓ¹` estimate**: `∑ wt·|y| ≤ 2^5 b (1 + 2r)³` if every `‖y‖_{2,Q} ≤ b`. -/
lemma sum_wt_abs_le {r b : ℝ} (hr : 0 < r) (hb : 0 ≤ b) (Pt : Finpartition S) (y : Site → ℝ)
    (hdiam : ∀ Q ∈ Pt.parts, ∀ x ∈ Q, ∀ y ∈ Q, Site.norm (x - y) ≤ r)
    (hY : ∀ Q ∈ Pt.parts, boxRms Q (fun x (_ : Unit) => y x) ≤ b) :
    ∑ x ∈ S, wt r x * |y x| ≤ 2 ^ 5 * b * (1 + 2 * r) ^ 3 := by
  have h2 := sum_wt_sq_le hr Pt (fun x (_ : Unit) => y x) hdiam hY
  simp only [Finset.univ_unique, Finset.sum_singleton] at h2
  have h1 := sum_wt_le hr S
  have hcs := sum_wt_abs_sq_le hr S y
  have hA : 0 ≤ ∑ x ∈ S, wt r x * |y x| := Finset.sum_nonneg fun x _ => mul_nonneg (wt_pos hr x).le (abs_nonneg _)
  have hW : 0 ≤ ∑ x ∈ S, wt r x := Finset.sum_nonneg fun x _ => (wt_pos hr x).le
  have hR : (0 : ℝ) ≤ (1 + 2 * r) ^ 3 := by positivity
  have hsq : (∑ x ∈ S, wt r x * |y x|) ^ 2 ≤ (2 ^ 5 * b * (1 + 2 * r) ^ 3) ^ 2 := by
    calc (∑ x ∈ S, wt r x * |y x|) ^ 2 ≤ (∑ x ∈ S, wt r x) * ∑ x ∈ S, wt r x * y x ^ 2 := hcs
      _ ≤ (1 + 2 * r) ^ 3 * (2 ^ 10 * b ^ 2 * (1 + 2 * r) ^ 3) :=
          mul_le_mul h1 h2 (Finset.sum_nonneg fun x _ => mul_nonneg (wt_pos hr x).le (sq_nonneg _)) hR
      _ = (2 ^ 5 * b * (1 + 2 * r) ^ 3) ^ 2 := by ring
  exact (pow_le_pow_iff_left₀ hA (by positivity) (by norm_num)).1 hsq

end QD.PHomresp
