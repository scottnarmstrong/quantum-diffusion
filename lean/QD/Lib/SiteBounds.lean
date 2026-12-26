module

public import QD.Lib.Walk
public import QD.Defs.M1.Matrices

/-!
# Library: sites at distance one and the normalized site trace

At most `27` sites of a cube are within distance one of a site (from the proof of Lemma 6.14), and a normalized site trace is at
most the operator norm (from the proof of Lemma 11.3).
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Lib.SiteBounds

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma card_supDist_le_one (u : Λ) : (Finset.univ.filter fun v : Λ => supDist u.1 v.1 ≤ 1).card ≤ 27 := by
  have h : (Finset.univ.filter fun v : Λ => supDist u.1 v.1 ≤ 1).card ≤ (Finset.Icc (u.1 - 1) (u.1 + 1)).card := by
    refine Finset.card_le_card_of_injOn Subtype.val (fun v hv => ?_) Subtype.val_injective.injOn
    have hv' : supDist u.1 v.1 ≤ 1 := (Finset.mem_filter.mp hv).2
    have hi : ∀ i, (u.1 i - v.1 i).natAbs ≤ 1 := fun i => (Finset.sup_le_iff.mp hv') i (Finset.mem_univ i)
    simp only [Finset.coe_Icc, Set.mem_Icc, Pi.le_def, Pi.sub_apply, Pi.add_apply, Pi.one_apply]
    exact ⟨fun i => by have := hi i; omega, fun i => by have := hi i; omega⟩
  refine h.trans_eq ?_
  rw [Pi.card_Icc]
  have h3 : ∀ i : Fin 3, (Finset.Icc ((u.1 - 1) i) ((u.1 + 1) i)).card = 3 := fun i => by
    rw [Int.card_Icc, Pi.sub_apply, Pi.add_apply, Pi.one_apply]
    omega
  rw [Finset.prod_congr rfl fun i _ => h3 i]
  simp

/-- A normalized site trace is at most the norm. -/
lemma norm_siteTrace_le (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x : Λ) : ‖siteTrace G x‖ ≤ ‖G‖ := by
  unfold siteTrace
  rcases Nat.eq_zero_or_pos M with hM | hM
  · subst hM
    simp
  have h1 : ‖∑ a : Fin M, G (x, a) (x, a)‖ ≤ M * ‖G‖ := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun a _ => QD.Lib.Walk.norm_entry_le_norm G (x, a) (x, a)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc (M : ℝ)⁻¹ * ‖∑ a : Fin M, G (x, a) (x, a)‖ ≤ (M : ℝ)⁻¹ * (M * ‖G‖) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hM'.le)
    _ = ‖G‖ := by field_simp

end QD.Lib.SiteBounds
