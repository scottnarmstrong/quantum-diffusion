module

public import QD.Proofs.PHomresp.Scale
public import QD.Proofs.PHomresp.CellGrid

/-!
# Proposition 16.3: the geometric thresholds and the fixed cells

`geo_facts`: for `J ≥ 200` and `r ≥ J^{200}` the geometric conditions of `det_u`, `det_mass` hold. `cells_exist`: the cube has a
partition into cells (`IsCellPartition ⌈J^{150}⌉`), and such cells are boxes with sides in `[J^{150}, 3J^{150}]`
(`cells_sides`), as (16.31) asks.
-/

@[expose] public section

namespace QD.PHomresp

variable {J r : ℝ}

/-- **The geometric thresholds.** -/
theorem geo_facts (hJ : 200 ≤ J) (hr : J ^ (200 : ℝ) ≤ r) {νh : ℝ} (hν1 : νh ≤ 1) :
    1 ≤ r ∧ 3 * (ellOf J : ℝ) ≤ r ∧ 3 * (2 * (⌈J ^ (150 : ℝ)⌉₊ : ℝ) + 20 * (⌈J ^ (101 : ℝ)⌉₊ : ℝ)) ≤ r ∧
      2 * r ^ 2 + J ^ (102 : ℝ) + 4 ≤ (⌈r ^ 4⌉₊ : ℝ) / 2 ∧ J ^ νh + 2 ≤ r ∧ 0 < ⌈J ^ (150 : ℝ)⌉₊ ∧
      ⌈J ^ (150 : ℝ)⌉₊ ≤ ⌈r ^ 4⌉₊ := by
  have hJ1 : 1 ≤ J := by linarith
  have hJ0 : 0 < J := by linarith
  have hle : ∀ a : ℝ, a ≤ 199 → J ^ a ≤ J ^ (199 : ℝ) := fun a ha => Real.rpow_le_rpow_of_exponent_le hJ1 ha
  have h200 : J ^ (200 : ℝ) = J * J ^ (199 : ℝ) := by
    rw [show (200 : ℝ) = 1 + 199 by norm_num, Real.rpow_add hJ0, Real.rpow_one]
  have h199 : 1 ≤ J ^ (199 : ℝ) := Real.one_le_rpow hJ1 (by norm_num)
  have hJr : 200 * J ^ (199 : ℝ) ≤ r := by
    rw [h200] at hr
    nlinarith
  have hc150 := ceil_le_two_mul (Real.one_le_rpow hJ1 (show (0 : ℝ) ≤ 150 by norm_num))
  have hc101 := ceil_le_two_mul (Real.one_le_rpow hJ1 (show (0 : ℝ) ≤ 101 by norm_num))
  have hcl := ceil_le_two_mul (Real.one_le_rpow hJ1 (show (0 : ℝ) ≤ Numbers.cellExp by norm_num [Numbers.cellExp]))
  have p150 := hle 150 (by norm_num)
  have p101 := hle 101 (by norm_num)
  have p102 := hle 102 (by norm_num)
  have pc := hle Numbers.cellExp (by norm_num [Numbers.cellExp])
  have p1 : J ≤ J ^ (199 : ℝ) := by simpa using hle 1 (by norm_num)
  have hr1 : 200 ≤ r := by nlinarith
  have hn : r ^ 4 ≤ (⌈r ^ 4⌉₊ : ℝ) := Nat.le_ceil _
  have hJν : J ^ νh ≤ J := by simpa using Real.rpow_le_rpow_of_exponent_le hJ1 hν1
  have hm : 1 ≤ J ^ (150 : ℝ) := Real.one_le_rpow hJ1 (by norm_num)
  refine ⟨by linarith, ?_, ?_, ?_, by linarith, Nat.ceil_pos.2 (by linarith : (0 : ℝ) < J ^ (150 : ℝ)), ?_⟩
  · unfold ellOf
    linarith
  · linarith
  · have hr2 : 8 ≤ r ^ 2 := by nlinarith
    have : 2 * r ^ 2 + J ^ (102 : ℝ) + 4 ≤ r ^ 4 / 2 := by nlinarith
    linarith
  · refine Nat.ceil_mono ?_
    have : J ^ (150 : ℝ) ≤ r := by linarith
    have : r ≤ r ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
    linarith

/-- **The fixed cells.** -/
theorem cells_exist (a₀ : Site) {n m : ℕ} (hm : 0 < m) (hmn : m ≤ n) : ∃ Pt : Finpartition (cube a₀ n), IsCellPartition m Pt :=
  exists_cells a₀ hm hmn

/-- **The cells have the sides of (16.31).** -/
theorem cells_sides (hJ : 1 ≤ J) {Λ : Finset Site} {Pt : Finpartition Λ} (hPt : IsCellPartition ⌈J ^ (150 : ℝ)⌉₊ Pt) :
    ∀ Q ∈ Pt.parts, IsBoxWithSidesAtLeast (J ^ (150 : ℝ)) Q ∧ IsBoxWithSidesAtMost (3 * J ^ (150 : ℝ)) Q := by
  intro Q hQ
  obtain ⟨lo, hi, hlh, rfl, hs⟩ := hPt Q hQ
  have hm : 1 ≤ J ^ (150 : ℝ) := Real.one_le_rpow hJ (by norm_num)
  have hc := Nat.ceil_lt_add_one (show 0 ≤ J ^ (150 : ℝ) by linarith)
  have hc' := Nat.le_ceil (J ^ (150 : ℝ))
  refine ⟨⟨lo, hi, hlh, rfl, fun i => ?_⟩, ⟨lo, hi, hlh, rfl, fun i => ?_⟩⟩
  · have h1 : ((⌈J ^ (150 : ℝ)⌉₊ : ℤ) : ℝ) ≤ (boxSide lo hi i : ℝ) := by exact_mod_cast (hs i).1
    push_cast at h1
    linarith
  · have h1 : (boxSide lo hi i : ℝ) + 1 ≤ 2 * ((⌈J ^ (150 : ℝ)⌉₊ : ℤ) : ℝ) := by exact_mod_cast (hs i).2
    push_cast at h1
    linarith

end QD.PHomresp
