module

public import QD.Proofs.Continuation.Forms
public import QD.Lib.RelNorm
public import QD.Lib.DistOppSelf
public import QD.Lib.DistChain

/-!
# Chains of continuations (proof of Proposition 5.9, Step 5)

At each junction the arriving and the new data are continued directly to the last time; the differences telescope by
(5.21), which also gives the existence of the direct continuation, and each is bounded by the stability estimate with
the same final time. The distances `distOpp` and `distSame` satisfy the triangle inequality.
-/

@[expose] public section

open scoped Matrix ENNReal Matrix.Norms.L2Operator

namespace QD.Continuation

/-- Telescoping: `d(z_k, z_0) ≤ ∑_{j=1}^k d(z_j, z_{j-1})`. -/
lemma telescope {α β : Type*} [AddCommMonoid α] [PartialOrder α] [IsOrderedAddMonoid α] (d : β → β → α)
    (hself : ∀ x, d x x = 0) (htri : ∀ x y z, d x z ≤ d x y + d y z) (z : ℕ → β) (k : ℕ) :
    d (z k) (z 0) ≤ ∑ j ∈ Finset.Icc 1 k, d (z j) (z (j - 1)) := by
  induction k with
  | zero => rw [hself, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Nat.add_sub_cancel]
    refine (htri _ (z k) _).trans ?_
    rw [add_comm]
    exact add_le_add ih le_rfl

/-- A chain of continuations, abstractly: existence of the direct continuation and the summation estimate. -/
theorem chain_generic {α V M : Type*} [Semiring α] [PartialOrder α] [IsOrderedRing α]
    (d : ℝ → V → M → V → M → α) (Ward : ℝ → V → M → Prop) (near : ℝ → V → M → Prop) (adm : ℝ → Prop)
    (Uok : ℝ → M → Prop) (cont : ℝ → M → M) (C : α)
    (hself : ∀ t, t ≤ 1 → ∀ v X, d t v X v X = 0)
    (htri : ∀ t, t ≤ 1 → ∀ v X v' X' v'' X'', d t v X v'' X'' ≤ d t v X v' X' + d t v' X' v'' X'')
    (hsymm : ∀ t, t ≤ 1 → ∀ v X v' X', d t v X v' X' = d t v' X' v X)
    (hcont0 : ∀ X, cont 0 X = X) (hU0 : ∀ X, Uok 0 X)
    (hex : ∀ s s', 0 ≤ s → s ≤ s' → s' ≤ 1 → adm s' → ∀ v X, Ward s v X → near s v X → Uok (s' - s) X)
    (hlip : ∀ s s', 0 ≤ s → s ≤ s' → s' ≤ 1 → adm s' → ∀ v v' X X', Ward s v X → Ward s v' X' →
      near s v X → near s v' X' → d s' v (cont (s' - s) X) v' (cont (s' - s) X') ≤ C * d s v X v' X')
    (hpres : ∀ s s' v X, Ward s v X → Uok (s' - s) X → Ward s' v (cont (s' - s) X))
    (hcomp : ∀ s s' s'' X, Uok (s' - s) X →
      (Uok (s'' - s') (cont (s' - s) X) ↔ Uok (s'' - s) X) ∧
        (Uok (s'' - s) X → cont (s'' - s') (cont (s' - s) X) = cont (s'' - s) X))
    (k : ℕ) (ss : ℕ → ℝ) (v : ℕ → V) (X : ℕ → M)
    (h0 : 0 ≤ ss 0) (hmono : ∀ j < k, ss j ≤ ss (j + 1)) (hk1 : ss k ≤ 1) (hadm : adm (ss k))
    (hW : ∀ j ≤ k, Ward (ss j) (v j) (X j))
    (hstep : ∀ j, 1 ≤ j → j ≤ k →
      Uok (ss j - ss (j - 1)) (X (j - 1)) ∧ near (ss j) (v (j - 1)) (cont (ss j - ss (j - 1)) (X (j - 1))) ∧
        near (ss j) (v j) (X j)) :
    Uok (ss k - ss 0) (X 0) ∧
      d (ss k) (v k) (X k) (v 0) (cont (ss k - ss 0) (X 0)) ≤
        C * ∑ j ∈ Finset.Icc 1 k, d (ss j) (v (j - 1)) (cont (ss j - ss (j - 1)) (X (j - 1))) (v j) (X j) := by
  have hle : ∀ i j, i ≤ j → j ≤ k → ss i ≤ ss j := by
    intro i j hij hjk
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hij ih => exact (ih (by omega)).trans (hmono j (by omega))
  -- the facts at a junction `j`
  have hj : ∀ j, 1 ≤ j → j ≤ k →
      Uok (ss k - ss (j - 1)) (X (j - 1)) ∧
        cont (ss k - ss j) (cont (ss j - ss (j - 1)) (X (j - 1))) = cont (ss k - ss (j - 1)) (X (j - 1)) ∧
        d (ss k) (v j) (cont (ss k - ss j) (X j)) (v (j - 1)) (cont (ss k - ss (j - 1)) (X (j - 1))) ≤
          C * d (ss j) (v (j - 1)) (cont (ss j - ss (j - 1)) (X (j - 1))) (v j) (X j) := by
    intro j hj1 hjk
    obtain ⟨hU, hnP, hnX⟩ := hstep j hj1 hjk
    have hsj0 : 0 ≤ ss j := h0.trans (hle 0 j (by omega) hjk)
    have hsjk : ss j ≤ ss k := hle j k hjk le_rfl
    have hWP := hpres (ss (j - 1)) (ss j) (v (j - 1)) (X (j - 1)) (hW (j - 1) (by omega)) hU
    have hUP := hex (ss j) (ss k) hsj0 hsjk hk1 hadm _ _ hWP hnP
    obtain ⟨hiff, hcc⟩ := hcomp (ss (j - 1)) (ss j) (ss k) (X (j - 1)) hU
    have hUk := hiff.1 hUP
    refine ⟨hUk, hcc hUk, ?_⟩
    rw [← hcc hUk, hsymm (ss j) (hsjk.trans hk1)]
    exact hlip (ss j) (ss k) hsj0 hsjk hk1 hadm _ _ _ _ (hW j hjk) hWP hnX hnP
  refine ⟨?_, ?_⟩
  · rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      rw [sub_self]
      exact hU0 _
    · simpa using (hj 1 le_rfl hk).1
  · have ht := telescope (fun p q : V × M => d (ss k) p.1 p.2 q.1 q.2) (fun p => hself _ hk1 p.1 p.2)
      (fun p q r => htri _ hk1 p.1 p.2 q.1 q.2 r.1 r.2) (fun j => (v j, cont (ss k - ss j) (X j))) k
    simp only [sub_self, hcont0] at ht
    refine ht.trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hjm => ?_
    obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.1 hjm
    exact (hj j hj1 hjk).2.2

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma distSame_comm (τ η : ℝ) (X X' : Matrix n n ℂ) : distSame τ η X X' = distSame τ η X' X := by
  rw [distSame, distSame, show matOpNorm (X - X') = ‖X - X'‖ from rfl, show matOpNorm (X' - X) = ‖X' - X‖ from rfl,
    norm_sub_rev]

lemma distSame_self (τ η : ℝ) (X : Matrix n n ℂ) : distSame τ η X X = 0 := by
  rw [distSame, sub_self, show matOpNorm (0 : Matrix n n ℂ) = ‖(0 : Matrix n n ℂ)‖ from rfl, norm_zero, mul_zero]

lemma distSame_nonneg {τ η : ℝ} (h : 0 ≤ τ + η) (X X' : Matrix n n ℂ) : 0 ≤ distSame τ η X X' :=
  mul_nonneg h (norm_nonneg (X - X'))

end QD.Continuation
