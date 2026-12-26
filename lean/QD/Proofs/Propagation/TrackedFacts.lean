module

public import QD.Proofs.Propagation.StandingFacts
public import QD.Proofs.Propagation.Intervals

/-!
# Proposition 11.1: reading a tracked path

Along a tracked path every branch solution is the canonical one (Proposition 5.1), and the
conditions of the common stop hold with the canonical trace fields: the branch, the bounds of Definition 8.9, the basic
bounds,
and the further conditions `stopQ`.
-/

@[expose] public section

open scoped Matrix NNReal

namespace QD.Propagation

variable {B : Base} {c : Cond} {Λ : Finset (Fin 3 → ℤ)} {n M : ℕ} {J ν₀ η : ℝ} {U : List ℂ} {𝒢 : Finpartition Λ}
  {sJ sF T : ℝ≥0} {R R' ε₂ εd μ : ℝ} {qStar : ℕ} {Cd : ℝ} {further : List (ℕ × ℝ)} {δ M₁ : ℝ → ℝ}
  {H : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}

/-- At a state of the set of the stop the witnesses are the canonical branches on `U`. -/
lemma mem_stopSet_branchOf (hy : Hyps) (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) (hM : 0 < M) {t : ℝ≥0}
    (ht : t ≤ sF) (hx : pathState sJ t H ∈ stopSet (M := M) c U η n J R R' ε₂ εd sJ sF 𝒢) :
    (H t).IsHermitian ∧ (H sJ).IsHermitian ∧ ∃ g g₀ : ℂ → Λ → ℂ,
      (∀ z ∈ U, g z = branchOf (walkMatrix c Λ) (H t) t z) ∧
      (∀ z ∈ U, g₀ z = branchOf (walkMatrix c Λ) (H sJ) sJ z) ∧
      CoreAt (walkMatrix c Λ) U η n R ε₂ t (H t) g ∧ CoreAt (walkMatrix c Λ) U η n R ε₂ sJ (H sJ) g₀ ∧
      stopQ c U η n J R R' εd sJ 𝒢 t (H t) (H sJ) g g₀ := by
  obtain ⟨h1, -, hH, hH₀, g, g₀, hcore, hcore₀, hQ⟩ := hx
  have ht1 : (t : ℝ) ≤ 1 := (NNReal.coe_le_coe.2 ht).trans hst.sF_le_one
  have hJ1 : (sJ : ℝ) ≤ 1 := le_trans h1 ht1
  refine ⟨hH, hH₀, g, g₀, fun z hz => ?_, fun z hz => ?_, hcore, hcore₀, hQ⟩
  · exact (branchOf_eq hy.stability B.hc0 B.hc1 hst.isBox hst.hc hst.hdeg hM hH t.2 ht1 (hcore z hz).1).symm
  · exact (branchOf_eq hy.stability B.hc0 B.hc1 hst.isBox hst.hc hst.hdeg hM hH₀ sJ.2 hJ1 (hcore₀ z hz).1).symm

/-- Along a tracked path every branch solution is the canonical one. -/
lemma tracked_branch_eq (hy : Hyps) (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) (hM : 0 < M) (hTF : T ≤ sF)
    (hT : Tracked c U η n J R R' ε₂ εd μ 𝒢 qStar Cd further δ M₁ sJ T sF H) {s : ℝ≥0} (h1 : sJ ≤ s) (h2 : s ≤ T)
    {gs : ℂ → Λ → ℂ} (hs : ∀ z ∈ U, M4.IsStabilityBranch (H s) (walkMatrix c Λ) s z (gs z)) :
    ∀ z ∈ U, gs z = branchOf (walkMatrix c Λ) (H s) s z := by
  obtain ⟨hH, -⟩ := mem_stopSet_branchOf hy hst hM (h2.trans hTF) (hT.1 s h1 h2)
  have ht1 : (s : ℝ) ≤ 1 := (NNReal.coe_le_coe.2 (h2.trans hTF)).trans hst.sF_le_one
  exact fun z hz => (branchOf_eq hy.stability B.hc0 B.hc1 hst.isBox hst.hc hst.hdeg hM hH s.2 ht1 (hs z hz)).symm

/-- Along a tracked path the input at `s_J` is Hermitian (needed to read the branches at `s_J`). -/
lemma tracked_branch_eq_start (hy : Hyps) (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) (hM : 0 < M) (hTF : T ≤ sF)
    (hJT : sJ ≤ T) (hT : Tracked c U η n J R R' ε₂ εd μ 𝒢 qStar Cd further δ M₁ sJ T sF H) {g₀ : ℂ → Λ → ℂ}
    (h₀ : ∀ z ∈ U, M4.IsStabilityBranch (H sJ) (walkMatrix c Λ) sJ z (g₀ z)) :
    ∀ z ∈ U, g₀ z = branchOf (walkMatrix c Λ) (H sJ) sJ z :=
  tracked_branch_eq hy hst hM hTF hT le_rfl hJT h₀

/-- **One step inside a doubling interval** along a tracked path: for `a_k ≤ a ≤ b ≤ a_{k+1}`, `b ≤ T`, the step of
Proposition 11.5 (a), (b) from `a` to `b` holds with `h(s_a) = 2^k h_J`. -/
lemma tracked_step {S : Matrix Λ Λ ℝ} (hS : S = walkMatrix c Λ)
    (hT : Tracked c U η n J R R' ε₂ εd μ 𝒢 qStar Cd further δ M₁ sJ T sF H) (hF : 0 < 1 - (sF : ℝ) + η)
    (hJT : sJ ≤ T) (hTF : T ≤ sF) {k : ℕ} {a b : ℝ}
    (hka : dTime η (heightLength (1 - (sJ : ℝ)) η) k ≤ a) (hab : a ≤ b)
    (hbk : b ≤ dTime η (heightLength (1 - (sJ : ℝ)) η) (k + 1)) (hbT : b ≤ T) :
    FCStep S (cellAverage 𝒢) U η J H (dTime η (heightLength (1 - (sJ : ℝ)) η) k).toNNReal a.toNNReal b.toNNReal ∧
      heightLength (1 - ((dTime η (heightLength (1 - (sJ : ℝ)) η) k).toNNReal : ℝ)) η =
        2 ^ k * heightLength (1 - (sJ : ℝ)) η ∧ 0 ≤ a := by
  subst hS
  obtain ⟨hsa, hJsa, hsbF, hsb, hha, hhb⟩ := doubling_interval (η := η) hF (hJT.trans hTF) k
  have ha0 : 0 ≤ a := le_trans (by rw [← hsa]; exact NNReal.coe_nonneg _) hka
  have hb0 : 0 ≤ b := ha0.trans hab
  refine ⟨hT.2.1 k _ _ hJsa hsbF hha hhb a.toNNReal b.toNNReal ?_ (Real.toNNReal_le_toNNReal hab) ?_ ?_, hha, ha0⟩
  · rw [← NNReal.coe_le_coe, hsa, Real.coe_toNNReal _ ha0]
    exact hka
  · rw [← NNReal.coe_le_coe, hsb, Real.coe_toNNReal _ hb0]
    exact le_min hbk (hbT.trans (NNReal.coe_le_coe.2 hTF))
  · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hb0]
    exact hbT

end QD.Propagation
