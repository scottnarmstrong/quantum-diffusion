module

public import QD.Lib.CondHalf
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import QD.Lib.WalkOps

/-!
# The energy inequality for the lazy walk and its exponential twist

For conductances `c ≥ 0` with `∑_y c_xy ≤ 1/2` (laziness) and finitely supported `f`:

* `sq_op_le`: `‖S f‖² ≤ ‖f‖² - E(f)`, with the Dirichlet form `E(f) = ∑_x ∑_j c_{x,x+e_j} (f(x+e_j) - f(x))²`;
* `sq_twist_op_le`: for the weight `w(x) = e^{λ xᵢ}` with `|λ| ≤ 1`, `‖w S f‖² ≤ (1 + 24 λ²) ‖w f‖²`. Writing
  `w S f = S g + D g` with `g = w f`, the first-order part of `D` cancels in `⟨g, D g⟩` by symmetry, and the cross term
  `⟨L g, D g⟩` with the Laplacian `L = 1 - S` is absorbed by the energy that laziness provides.
-/

@[expose] public section

open Function QD.Lib.WalkOps QD.Lib.CondHalf

namespace QD.DelmotteHeatKernel

/-- The Laplacian `L = 1 - S`: `(L f)(x) = ∑_j c_{x,x+e_j} (f x - f(x+e_j)) + c_{x-e_j,x} (f x - f(x-e_j))`. -/
noncomputable def lap (c : Cond) (f : Site → ℝ) (x : Site) : ℝ :=
  ∑ j, (c x j * (f x - f (x + coordVec j)) + c (x - coordVec j) j * (f x - f (x - coordVec j)))

/-- The Dirichlet form `E(f) = ∑_x ∑_j c_{x,x+e_j} (f(x+e_j) - f(x))²`. -/
noncomputable def energy (c : Cond) (f : Site → ℝ) : ℝ :=
  ∑ᶠ x, ∑ j, c x j * (f (x + coordVec j) - f x) ^ 2

lemma op_eq_sub_lap (c : Cond) (f : Site → ℝ) (x : Site) : op c f x = f x - lap c f x := by
  simp only [op, lap, Cond.degree, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, sub_mul,
    one_mul, ← Finset.sum_mul]
  ring

lemma fs_lap (c : Cond) {f : Site → ℝ} (hf : f.HasFiniteSupport) : (lap c f).HasFiniteSupport := by
  have h : lap c f = fun x => f x - op c f x := by
    funext x
    rw [op_eq_sub_lap]
    ring
  rw [h]
  exact fs_sub hf (fs_op c hf)

/-- Two-term weighted Cauchy–Schwarz, summed over the three directions. -/
lemma cs_pair (w₁ w₂ u v : Fin 3 → ℝ) (h₁ : ∀ j, 0 ≤ w₁ j) (h₂ : ∀ j, 0 ≤ w₂ j) :
    (∑ j, (w₁ j * u j + w₂ j * v j)) ^ 2 ≤
      (∑ j, (w₁ j + w₂ j)) * ∑ j, (w₁ j * u j ^ 2 + w₂ j * v j ^ 2) := by
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun j _ => add_nonneg (h₁ j) (h₂ j))
    (fun j _ => add_nonneg (mul_nonneg (h₁ j) (sq_nonneg _)) (mul_nonneg (h₂ j) (sq_nonneg _))) fun j _ => ?_
  nlinarith [mul_nonneg (mul_nonneg (h₁ j) (h₂ j)) (sq_nonneg (u j - v j))]

variable {c : Cond}

lemma cond_sub_le_half (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (x : Site) (j : Fin 3) :
    c (x - coordVec j) j ≤ 1 / 2 := cond_le_half hc hdeg _ _

/-- Summation by parts: `∑_x f(x) (L f)(x) = E(f)`. -/
lemma finsum_mul_lap (c : Cond) {f : Site → ℝ} (hf : f.HasFiniteSupport) :
    ∑ᶠ x, f x * lap c f x = energy c f := by
  have hA : ∀ j : Fin 3, (fun x => c x j * f x * (f x - f (x + coordVec j))).HasFiniteSupport := fun j =>
    (hf.mul_right (fun x => c x j)).mul_left (fun x => f x - f (x + coordVec j))
  have hB : ∀ j : Fin 3, (fun x => c (x - coordVec j) j * f x * (f x - f (x - coordVec j))).HasFiniteSupport :=
    fun j => (hf.mul_right (fun x => c (x - coordVec j) j)).mul_left (fun x => f x - f (x - coordVec j))
  have hB' : ∀ j : Fin 3, ∑ᶠ x, c (x - coordVec j) j * f x * (f x - f (x - coordVec j)) =
      ∑ᶠ x, c x j * f (x + coordVec j) * (f (x + coordVec j) - f x) := by
    intro j
    rw [← finsum_shift (fun x => c (x - coordVec j) j * f x * (f x - f (x - coordVec j))) (coordVec j)]
    simp
  have e : ∀ x, f x * lap c f x = ∑ j, (c x j * f x * (f x - f (x + coordVec j)) +
      c (x - coordVec j) j * f x * (f x - f (x - coordVec j))) := by
    intro x
    simp only [lap, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [e]
  rw [finsum_sum_comm _ _ (fun j _ => fs_add (hA j) (hB j))]
  simp_rw [finsum_add_distrib (hA _) (hB _), hB']
  have hE : ∀ j : Fin 3, (fun x => c x j * (f (x + coordVec j) - f x) ^ 2).HasFiniteSupport := fun j => by
    have := (fs_sq (fs_sub (fs_shift hf (coordVec j)) hf)).mul_right (fun x => c x j)
    exact this
  have hC : ∀ j : Fin 3, (fun x => c x j * f (x + coordVec j) * (f (x + coordVec j) - f x)).HasFiniteSupport :=
    fun j => ((fs_shift hf (coordVec j)).mul_right (fun x => c x j)).mul_left _
  unfold energy
  rw [finsum_sum_comm _ _ (fun j _ => hE j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← finsum_add_distrib (hA j) (hC j)]
  exact finsum_congr fun x => by ring

lemma energy_nonneg (hc : ∀ x j, 0 ≤ c x j) (f : Site → ℝ) : 0 ≤ energy c f :=
  finsum_nonneg fun x => Finset.sum_nonneg fun j _ => mul_nonneg (hc x j) (sq_nonneg _)

/-- `‖L f‖² ≤ E(f)` under laziness. -/
lemma finsum_sq_lap_le (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {f : Site → ℝ}
    (hf : f.HasFiniteSupport) : ∑ᶠ x, lap c f x ^ 2 ≤ energy c f := by
  set Q : Site → ℝ := fun x => ∑ j, (c x j * (f x - f (x + coordVec j)) ^ 2 +
    c (x - coordVec j) j * (f x - f (x - coordVec j)) ^ 2) with hQ
  have hpt : ∀ x, lap c f x ^ 2 ≤ 1 / 2 * Q x := by
    intro x
    have h := cs_pair (fun j => c x j) (fun j => c (x - coordVec j) j) (fun j => f x - f (x + coordVec j))
      (fun j => f x - f (x - coordVec j)) (fun _ => hc _ _) (fun _ => hc _ _)
    have hQ0 : 0 ≤ Q x := Finset.sum_nonneg fun j _ =>
      add_nonneg (mul_nonneg (hc _ _) (sq_nonneg _)) (mul_nonneg (hc _ _) (sq_nonneg _))
    have hd : ∑ j, (c x j + c (x - coordVec j) j) ≤ 1 / 2 := hdeg x
    calc lap c f x ^ 2 ≤ (∑ j, (c x j + c (x - coordVec j) j)) * Q x := h
      _ ≤ 1 / 2 * Q x := mul_le_mul_of_nonneg_right hd hQ0
  have hA : ∀ j : Fin 3, (fun x => c x j * (f x - f (x + coordVec j)) ^ 2).HasFiniteSupport := fun j =>
    (fs_sq (fs_sub hf (fs_shift hf (coordVec j)))).mul_right (fun x => c x j)
  have hB : ∀ j : Fin 3, (fun x => c (x - coordVec j) j * (f x - f (x - coordVec j)) ^ 2).HasFiniteSupport :=
    fun j => (fs_sq (fs_sub hf (fs_shift_sub hf (coordVec j)))).mul_right (fun x => c (x - coordVec j) j)
  have hQfs : Q.HasFiniteSupport := fs_sum Finset.univ fun j => fs_add (hA j) (hB j)
  have hsumQ : ∑ᶠ x, Q x = 2 * energy c f := by
    rw [hQ, finsum_sum_comm _ _ (fun j _ => fs_add (hA j) (hB j))]
    simp_rw [finsum_add_distrib (hA _) (hB _)]
    have hB' : ∀ j : Fin 3, ∑ᶠ x, c (x - coordVec j) j * (f x - f (x - coordVec j)) ^ 2 =
        ∑ᶠ x, c x j * (f (x + coordVec j) - f x) ^ 2 := by
      intro j
      rw [← finsum_shift (fun x => c (x - coordVec j) j * (f x - f (x - coordVec j)) ^ 2) (coordVec j)]
      simp
    have hA' : ∀ j : Fin 3, ∑ᶠ x, c x j * (f x - f (x + coordVec j)) ^ 2 =
        ∑ᶠ x, c x j * (f (x + coordVec j) - f x) ^ 2 := fun j => finsum_congr fun x => by ring
    simp_rw [hA', hB']
    unfold energy
    have hE : ∀ j : Fin 3, (fun x => c x j * (f (x + coordVec j) - f x) ^ 2).HasFiniteSupport := fun j =>
      (fs_sq (fs_sub (fs_shift hf (coordVec j)) hf)).mul_right (fun x => c x j)
    rw [finsum_sum_comm _ _ (fun j _ => hE j), Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hlap2 : (fun x => lap c f x ^ 2).HasFiniteSupport := fs_sq (fs_lap c hf)
  calc ∑ᶠ x, lap c f x ^ 2 ≤ ∑ᶠ x, 1 / 2 * Q x :=
        finsum_le_finsum hlap2 (hQfs.mul_right _) fun x => hpt x
    _ = energy c f := by rw [← mul_finsum, hsumQ]; ring

/-- `‖S f‖² ≤ ‖f‖² - E(f)` under laziness. -/
lemma sq_op_le (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {f : Site → ℝ}
    (hf : f.HasFiniteSupport) : ∑ᶠ x, op c f x ^ 2 ≤ ∑ᶠ x, f x ^ 2 - energy c f := by
  have e : ∀ x, op c f x ^ 2 = f x ^ 2 + ((-2) * (f x * lap c f x) + lap c f x ^ 2) := by
    intro x
    rw [op_eq_sub_lap]
    ring
  have h1 := fs_sq hf
  have h2 : (fun x => f x * lap c f x).HasFiniteSupport := (fs_lap c hf).mul_right _
  have h3 := fs_sq (fs_lap c hf)
  simp_rw [e]
  rw [finsum_add_distrib h1 (fs_add (fs_cmul h2 _) h3), finsum_add_distrib (fs_cmul h2 _) h3,
    ← mul_finsum, finsum_mul_lap c hf]
  linarith [finsum_sq_lap_le hc hdeg hf]

/-- `S` is a contraction of `ℓ²`. -/
lemma sq_op_le' (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {f : Site → ℝ}
    (hf : f.HasFiniteSupport) : ∑ᶠ x, op c f x ^ 2 ≤ ∑ᶠ x, f x ^ 2 := by
  linarith [sq_op_le hc hdeg hf, energy_nonneg hc f]

lemma sq_opPow_le (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (k : ℕ) {f : Site → ℝ}
    (hf : f.HasFiniteSupport) : ∑ᶠ x, opPow c k f x ^ 2 ≤ ∑ᶠ x, f x ^ 2 := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact (sq_op_le' hc hdeg (fs_opPow c k hf)).trans ih

/-! ### The twisted walk -/

/-- The perturbation `D g = ∑_j c_{x,x+e_j} αⱼ g(x+e_j) + c_{x-e_j,x} βⱼ g(x-e_j)`. -/
noncomputable def dgen (c : Cond) (α β : Fin 3 → ℝ) (g : Site → ℝ) (x : Site) : ℝ :=
  ∑ j, (c x j * α j * g (x + coordVec j) + c (x - coordVec j) j * β j * g (x - coordVec j))

lemma fs_dgen (c : Cond) (α β : Fin 3 → ℝ) {g : Site → ℝ} (hg : g.HasFiniteSupport) :
    (dgen c α β g).HasFiniteSupport :=
  fs_sum Finset.univ fun _ => fs_add ((fs_shift hg _).mul_right _) ((fs_shift_sub hg _).mul_right _)

section Twist

variable {α β : Fin 3 → ℝ} {lam : ℝ}

/-- `⟨g, D g⟩ ≤ 3 λ² ‖g‖²` when `0 ≤ αⱼ + βⱼ ≤ 2λ²`. -/
lemma finsum_mul_dgen_le (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    (hαβ : ∀ j, 0 ≤ α j + β j ∧ α j + β j ≤ 2 * lam ^ 2) {g : Site → ℝ} (hg : g.HasFiniteSupport) :
    ∑ᶠ x, g x * dgen c α β g x ≤ 3 * lam ^ 2 * ∑ᶠ x, g x ^ 2 := by
  have hA : ∀ j : Fin 3, (fun x => α j * (c x j * g x * g (x + coordVec j))).HasFiniteSupport := fun j =>
    ((fs_shift hg _).mul_right _).mul_right _
  have hB : ∀ j : Fin 3, (fun x => β j * (c (x - coordVec j) j * g x * g (x - coordVec j))).HasFiniteSupport :=
    fun j => ((fs_shift_sub hg _).mul_right _).mul_right _
  have e : ∀ x, g x * dgen c α β g x = ∑ j, (α j * (c x j * g x * g (x + coordVec j)) +
      β j * (c (x - coordVec j) j * g x * g (x - coordVec j))) := by
    intro x
    simp only [dgen, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hB' : ∀ j : Fin 3, ∑ᶠ x, β j * (c (x - coordVec j) j * g x * g (x - coordVec j)) =
      β j * ∑ᶠ x, c x j * g x * g (x + coordVec j) := by
    intro j
    rw [mul_finsum, ← finsum_shift (fun x => β j * (c (x - coordVec j) j * g x * g (x - coordVec j)))
      (coordVec j)]
    refine finsum_congr fun x => ?_
    simp only [add_sub_cancel_right]
    ring
  have hX : ∀ j : Fin 3, ∑ᶠ x, c x j * g x * g (x + coordVec j) ≤ 1 / 2 * ∑ᶠ x, g x ^ 2 := by
    intro j
    have hs := fs_sq hg
    have hs' := fs_sq (fs_shift hg (coordVec j))
    calc ∑ᶠ x, c x j * g x * g (x + coordVec j)
        ≤ ∑ᶠ x, (1 / 4 * g x ^ 2 + 1 / 4 * g (x + coordVec j) ^ 2) := by
          refine finsum_le_finsum ((fs_shift hg _).mul_right _) (fs_add (hs.mul_right _) (hs'.mul_right _))
            fun x => ?_
          have h0 := hc x j
          have h1 := cond_le_half hc hdeg x j
          nlinarith [mul_nonneg h0 (sq_nonneg (g x - g (x + coordVec j))),
            mul_nonneg (sub_nonneg.mpr h1) (add_nonneg (sq_nonneg (g x)) (sq_nonneg (g (x + coordVec j))))]
      _ = 1 / 2 * ∑ᶠ x, g x ^ 2 := by
          rw [finsum_add_distrib (fs_cmul hs _) (fs_cmul hs' _), ← mul_finsum, ← mul_finsum,
            finsum_shift (fun x => g x ^ 2) (coordVec j)]
          ring
  simp_rw [e]
  rw [finsum_sum_comm _ _ (fun j _ => fs_add (hA j) (hB j))]
  simp_rw [finsum_add_distrib (hA _) (hB _), hB', ← mul_finsum, ← add_mul]
  have hS : 0 ≤ ∑ᶠ x, g x ^ 2 := finsum_nonneg fun x => sq_nonneg _
  calc ∑ j, (α j + β j) * ∑ᶠ x, c x j * g x * g (x + coordVec j)
      ≤ ∑ _i : Fin 3, lam ^ 2 * ∑ᶠ x, g x ^ 2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        calc (α j + β j) * ∑ᶠ x, c x j * g x * g (x + coordVec j)
            ≤ (α j + β j) * (1 / 2 * ∑ᶠ x, g x ^ 2) := mul_le_mul_of_nonneg_left (hX j) (hαβ j).1
          _ ≤ 2 * lam ^ 2 * (1 / 2 * ∑ᶠ x, g x ^ 2) :=
            mul_le_mul_of_nonneg_right (hαβ j).2 (by positivity)
          _ = lam ^ 2 * ∑ᶠ x, g x ^ 2 := by ring
    _ = 3 * lam ^ 2 * ∑ᶠ x, g x ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- `‖D g‖² ≤ 6 λ² ‖g‖²` when `αⱼ², βⱼ² ≤ 4λ²`. -/
lemma finsum_sq_dgen_le (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    (hα : ∀ j, α j ^ 2 ≤ 4 * lam ^ 2) (hβ : ∀ j, β j ^ 2 ≤ 4 * lam ^ 2) {g : Site → ℝ}
    (hg : g.HasFiniteSupport) : ∑ᶠ x, dgen c α β g x ^ 2 ≤ 6 * lam ^ 2 * ∑ᶠ x, g x ^ 2 := by
  have hpt : ∀ x, dgen c α β g x ^ 2 ≤
      ∑ j, (lam ^ 2 * g (x + coordVec j) ^ 2 + lam ^ 2 * g (x - coordVec j) ^ 2) := by
    intro x
    have h := cs_pair (fun j => c x j) (fun j => c (x - coordVec j) j) (fun j => α j * g (x + coordVec j))
      (fun j => β j * g (x - coordVec j)) (fun _ => hc _ _) (fun _ => hc _ _)
    have h' : dgen c α β g x = ∑ j, (c x j * (α j * g (x + coordVec j)) +
        c (x - coordVec j) j * (β j * g (x - coordVec j))) :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [h']
    refine h.trans ?_
    have hd : ∑ j, (c x j + c (x - coordVec j) j) ≤ 1 / 2 := hdeg x
    have hR : ∑ j, (c x j * (α j * g (x + coordVec j)) ^ 2 + c (x - coordVec j) j * (β j * g (x - coordVec j)) ^ 2)
        ≤ ∑ j, (2 * lam ^ 2 * g (x + coordVec j) ^ 2 + 2 * lam ^ 2 * g (x - coordVec j) ^ 2) := by
      refine Finset.sum_le_sum fun j _ => add_le_add ?_ ?_
      · have h0 := hc x j
        have h1 := cond_le_half hc hdeg x j
        rw [mul_pow]
        have := hα j
        have hg2 := sq_nonneg (g (x + coordVec j))
        nlinarith [mul_nonneg (mul_nonneg h0 (sq_nonneg (α j))) hg2,
          mul_le_mul_of_nonneg_right this hg2, mul_nonneg (sub_nonneg.mpr h1) (mul_nonneg (sq_nonneg (α j)) hg2)]
      · have h0 := hc (x - coordVec j) j
        have h1 := cond_sub_le_half hc hdeg x j
        rw [mul_pow]
        have := hβ j
        have hg2 := sq_nonneg (g (x - coordVec j))
        nlinarith [mul_nonneg (mul_nonneg h0 (sq_nonneg (β j))) hg2,
          mul_le_mul_of_nonneg_right this hg2, mul_nonneg (sub_nonneg.mpr h1) (mul_nonneg (sq_nonneg (β j)) hg2)]
    have hR0 : 0 ≤ ∑ j, (c x j * (α j * g (x + coordVec j)) ^ 2 +
        c (x - coordVec j) j * (β j * g (x - coordVec j)) ^ 2) :=
      Finset.sum_nonneg fun j _ => add_nonneg (mul_nonneg (hc _ _) (sq_nonneg _)) (mul_nonneg (hc _ _) (sq_nonneg _))
    calc (∑ j, (c x j + c (x - coordVec j) j)) * ∑ j, (c x j * (α j * g (x + coordVec j)) ^ 2 +
          c (x - coordVec j) j * (β j * g (x - coordVec j)) ^ 2)
        ≤ 1 / 2 * ∑ j, (2 * lam ^ 2 * g (x + coordVec j) ^ 2 + 2 * lam ^ 2 * g (x - coordVec j) ^ 2) :=
          mul_le_mul hd hR hR0 (by norm_num)
      _ = _ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
  have hP : ∀ j : Fin 3, (fun x => lam ^ 2 * g (x + coordVec j) ^ 2).HasFiniteSupport := fun j =>
    (fs_sq (fs_shift hg _)).mul_right _
  have hM : ∀ j : Fin 3, (fun x => lam ^ 2 * g (x - coordVec j) ^ 2).HasFiniteSupport := fun j =>
    (fs_sq (fs_shift_sub hg _)).mul_right _
  calc ∑ᶠ x, dgen c α β g x ^ 2
      ≤ ∑ᶠ x, ∑ j, (lam ^ 2 * g (x + coordVec j) ^ 2 + lam ^ 2 * g (x - coordVec j) ^ 2) :=
        finsum_le_finsum (fs_sq (fs_dgen c α β hg)) (fs_sum Finset.univ fun j => fs_add (hP j) (hM j)) hpt
    _ = 6 * lam ^ 2 * ∑ᶠ x, g x ^ 2 := by
        rw [finsum_sum_comm _ _ (fun j _ => fs_add (hP j) (hM j))]
        simp_rw [finsum_add_distrib (hP _) (hM _), ← mul_finsum]
        simp_rw [finsum_shift (fun x => g x ^ 2), finsum_shift_sub (fun x => g x ^ 2)]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- `‖S g + D g‖² ≤ (1 + 24 λ²) ‖g‖²`. -/
lemma sq_op_add_dgen_le (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    (hα : ∀ j, α j ^ 2 ≤ 4 * lam ^ 2) (hβ : ∀ j, β j ^ 2 ≤ 4 * lam ^ 2)
    (hαβ : ∀ j, 0 ≤ α j + β j ∧ α j + β j ≤ 2 * lam ^ 2) {g : Site → ℝ} (hg : g.HasFiniteSupport) :
    ∑ᶠ x, (op c g x + dgen c α β g x) ^ 2 ≤ (1 + 24 * lam ^ 2) * ∑ᶠ x, g x ^ 2 := by
  set L := lap c g
  set D := dgen c α β g
  have hpt : ∀ x, (op c g x + D x) ^ 2 ≤
      g x ^ 2 + ((-2) * (g x * L x) + (3 / 2 * L x ^ 2 + (2 * (g x * D x) + 3 * D x ^ 2))) := by
    intro x
    rw [op_eq_sub_lap]
    nlinarith [sq_nonneg (L x + 2 * D x)]
  have hL := fs_lap c hg
  have hD := fs_dgen c α β hg
  have h1 := fs_sq hg
  have h2 : (fun x => g x * L x).HasFiniteSupport := hL.mul_right _
  have h3 := fs_sq hL
  have h4 : (fun x => g x * D x).HasFiniteSupport := hD.mul_right _
  have h5 := fs_sq hD
  have hsum : ∑ᶠ x, (g x ^ 2 + ((-2) * (g x * L x) + (3 / 2 * L x ^ 2 + (2 * (g x * D x) + 3 * D x ^ 2)))) =
      ∑ᶠ x, g x ^ 2 + ((-2) * ∑ᶠ x, g x * L x + (3 / 2 * ∑ᶠ x, L x ^ 2 +
        (2 * ∑ᶠ x, g x * D x + 3 * ∑ᶠ x, D x ^ 2))) := by
    rw [finsum_add_distrib h1 (fs_add (fs_cmul h2 _) (fs_add (fs_cmul h3 _)
        (fs_add (fs_cmul h4 _) (fs_cmul h5 _)))),
      finsum_add_distrib (fs_cmul h2 _) (fs_add (fs_cmul h3 _) (fs_add (fs_cmul h4 _) (fs_cmul h5 _))),
      finsum_add_distrib (fs_cmul h3 _) (fs_add (fs_cmul h4 _) (fs_cmul h5 _)),
      finsum_add_distrib (fs_cmul h4 _) (fs_cmul h5 _)]
    simp only [← mul_finsum]
    rfl
  have hgL : ∑ᶠ x, g x * L x = energy c g := finsum_mul_lap c hg
  have hLL := finsum_sq_lap_le hc hdeg hg
  have hgD := finsum_mul_dgen_le hc hdeg hαβ hg
  have hDD := finsum_sq_dgen_le hc hdeg hα hβ hg
  have hE := energy_nonneg hc g
  have hS : 0 ≤ ∑ᶠ x, g x ^ 2 := finsum_nonneg fun x => sq_nonneg _
  calc ∑ᶠ x, (op c g x + D x) ^ 2 ≤ _ :=
        finsum_le_finsum (fs_sq (fs_add (fs_op c hg) hD))
          (fs_add h1 (fs_add (h2.mul_right _) (fs_add (h3.mul_right _) (fs_add (h4.mul_right _) (h5.mul_right _)))))
          hpt
    _ = _ := hsum
    _ ≤ (1 + 24 * lam ^ 2) * ∑ᶠ x, g x ^ 2 := by
        rw [hgL]
        nlinarith

end Twist

end QD.DelmotteHeatKernel
