module

public import QD.Lib.Approx
public import QD.Proofs.M9Transport.Compare

/-!
# Lemma 14.8, Step 2: the bound on the change of the inverse on `Q`

From the resolvent identity of `QD.M9Transport.compare_identity`: the norm of
`P_Q(G_b - ι G_s ιᴴ)P_Q` is at most `‖G_b‖ ‖D ι G_s ιᴴ P_Q‖`; the blocks of `D` have norm at most `2a` and vanish off the
columns `F`, and the blocks `(G_s)_{vy}` (`v ∈ F`, `y ∈ Q`) are exponentially small. The factor `|Λ_b|³` comes from summing
the blocks; it is a fixed power of `ℓ` in the application.
-/

@[expose] public section

open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

namespace QD.M9Transport

variable {M : ℕ} {Λs Λb : Finset (Fin 3 → ℤ)}

/-- The site of `Λ_b` of a site of `Λ_s ⊆ Λ_b`. -/
def subSite (h : Λs ⊆ Λb) (x : Λs) : Λb := ⟨x.1, h x.2⟩

lemma push_apply (h : Λs ⊆ Λb) (A : Matrix (Λs × Fin M) (Λs × Fin M) ℂ) (p q : Λb × Fin M) :
    push h A p q = if hp : p.1.1 ∈ Λs then if hq : q.1.1 ∈ Λs then A (⟨p.1.1, hp⟩, p.2) (⟨q.1.1, hq⟩, q.2) else 0
      else 0 := by
  by_cases hp : p.1.1 ∈ Λs
  · by_cases hq : q.1.1 ∈ Λs
    · simp only [hp, hq, ↓reduceDIte]
      exact push_apply_emb h A (⟨p.1.1, hp⟩, p.2) (⟨q.1.1, hq⟩, q.2)
    · simp only [hp, hq, ↓reduceDIte]
      rw [push]
      exact mul_incl_conjTranspose_apply_of_not h _ hq _
  · simp only [hp, ↓reduceDIte]
    rw [push, Matrix.mul_assoc]
    exact incl_mul_apply_of_not h _ hp _

lemma push_one (h : Λs ⊆ Λb) : push h (1 : Matrix (Λs × Fin M) (Λs × Fin M) ℂ) = orbProjSet M Λs := by
  have e : orbProjSet (Λ := Λs) M Λs = 1 := by
    ext p q
    simp [orbProjSet, Matrix.diagonal_apply, Matrix.one_apply]
  rw [orbProjSet_eq_push h (subset_refl Λs), e]

/-- The blocks of the difference `D = ι H_s ιᴴ - H_b ι ιᴴ` vanish off the columns of `F`. -/
lemma block_diff_eq_zero (h : Λs ⊆ Λb) {Hs : Matrix (Λs × Fin M) (Λs × Fin M) ℂ}
    {Hb : Matrix (Λb × Fin M) (Λb × Fin M) ℂ} (hRb : IsRangeOne Hb) {F : Finset (Fin 3 → ℤ)}
    (hagree : ∀ x y : Λs, (x ≠ y ∨ x.1 ∉ F) → block Hs x y = block Hb (subSite h x) (subSite h y))
    (hbdry : ∀ (w : Λb) (v : Λs), w.1 ∉ Λs → IsNNBond w.1 v.1 → v.1 ∈ F) (x v : Λb)
    (hv : ¬ (v.1 ∈ Λs ∧ v.1 ∈ F)) : block (push h Hs - Hb * push h 1) x v = 0 := by
  ext α β
  simp only [block, Matrix.sub_apply, Matrix.zero_apply, push_one, orbProjSet, Matrix.mul_diagonal, push_apply]
  by_cases hvs : v.1 ∈ Λs
  · have hvF : v.1 ∉ F := fun hF => hv ⟨hvs, hF⟩
    simp only [hvs, ↓reduceDIte, ite_true, mul_one]
    by_cases hxs : x.1 ∈ Λs
    · simp only [hxs, ↓reduceDIte]
      have := congrFun (congrFun (hagree ⟨x.1, hxs⟩ ⟨v.1, hvs⟩ (by
        by_cases e : (⟨x.1, hxs⟩ : Λs) = ⟨v.1, hvs⟩
        · exact Or.inr (by rw [e]; exact hvF)
        · exact Or.inl e)) α) β
      simp only [block] at this
      rw [this]
      exact sub_self _
    · simp only [hxs, ↓reduceDIte]
      rw [zero_sub, neg_eq_zero]
      have hne : x ≠ v := fun e => hxs (e ▸ hvs)
      have hnn : ¬ IsNNBond x.1 v.1 := fun hb => hvF (hbdry x ⟨v.1, hvs⟩ hxs hb)
      exact congrFun (congrFun (hRb x v hne hnn) α) β
  · simp [hvs]

/-- The blocks of `ι G ιᴴ P_Q`. -/
lemma block_push_proj (h : Λs ⊆ Λb) (G : Matrix (Λs × Fin M) (Λs × Fin M) ℂ) (Q : Finset (Fin 3 → ℤ)) (v y : Λb) :
    ‖block (push h G * orbProjSet M Q) v y‖ ≤
      if hv : v.1 ∈ Λs then if hy : y.1 ∈ Λs ∧ y.1 ∈ Q then ‖block G ⟨v.1, hv⟩ ⟨y.1, hy.1⟩‖ else 0 else 0 := by
  have e : block (push h G * orbProjSet M Q) v y =
      if hv : v.1 ∈ Λs then if hy : y.1 ∈ Λs ∧ y.1 ∈ Q then block G ⟨v.1, hv⟩ ⟨y.1, hy.1⟩ else 0 else 0 := by
    ext α β
    simp only [block, orbProjSet, Matrix.mul_diagonal, push_apply]
    by_cases hv : v.1 ∈ Λs
    · by_cases hy : y.1 ∈ Λs ∧ y.1 ∈ Q
      · simp [hv, hy.1, hy.2, block]
      · by_cases hys : y.1 ∈ Λs
        · have hyQ : y.1 ∉ Q := fun hQ => hy ⟨hys, hQ⟩
          simp [hv, hys, hyQ]
        · simp [hv, hys]
    · simp [hv]
  rw [e]
  split_ifs <;> simp

/-- **Step 2, the bound** (proof of Lemma 14.8): the change of the inverse on `Q` when the cube grows from `Λ_s` to `Λ_b`,
for inputs
of norm at most `a` which agree on `Λ_s` except at the diagonal blocks of `F`, where `F` contains the sites of `Λ_s` next to
`Λ_b \ Λ_s`, and `F` is at distance at least `d` from `Q`. -/
theorem compare_bound (hE : QD.M7aExpConjClaim.Stmt) :
    ∃ cE : ℝ, 0 < cE ∧ ∀ {M : ℕ} {Λs Λb : Finset (Fin 3 → ℤ)} (h : Λs ⊆ Λb) {Hs : Matrix (Λs × Fin M) (Λs × Fin M) ℂ}
      {Hb : Matrix (Λb × Fin M) (Λb × Fin M) ℂ} {z : ℂ} {a d : ℝ} {F Q : Finset (Fin 3 → ℤ)},
      Hs.IsHermitian → Hb.IsHermitian → IsRangeOne Hs → IsRangeOne Hb → 0 < z.im → 0 ≤ a → ‖Hs‖ ≤ a → ‖Hb‖ ≤ a →
      Q ⊆ Λs →
      (∀ x y : Λs, (x ≠ y ∨ x.1 ∉ F) → block Hs x y = block Hb (subSite h x) (subSite h y)) →
      (∀ (w : Λb) (v : Λs), w.1 ∉ Λs → IsNNBond w.1 v.1 → v.1 ∈ F) →
      (∀ v ∈ F, ∀ y ∈ Q, d ≤ supDist v y) →
      ‖orbProjSet M Q * (matResolvent Hb z - push h (matResolvent Hs z)) * orbProjSet M Q‖ ≤
        8 * a * z.im⁻¹ ^ 2 * (Λb.card : ℝ) ^ 3 * Real.exp (-(cE * d) / (1 + 2 * a * z.im⁻¹)) := by
  obtain ⟨cE, hcE, hdec⟩ := block_resolvent_decay hE
  refine ⟨cE, hcE, fun {M Λs Λb} h {Hs Hb z a d F Q} hHs hHb hRs hRb hz ha hHsa hHba hQ hagree hbdry hdist => ?_⟩
  set D := push h Hs - Hb * push h 1 with hD
  set X := push h (matResolvent Hs z) * orbProjSet M Q with hX
  set E : ℝ := 2 * z.im⁻¹ * Real.exp (-(cE * d) / (1 + 2 * a * z.im⁻¹)) with hE
  have hE0 : 0 ≤ E := by positivity
  have hDn : ‖D‖ ≤ 2 * a := by
    have h1 : ‖push h (1 : Matrix (Λs × Fin M) (Λs × Fin M) ℂ)‖ ≤ 1 := (norm_push_le h 1).trans QD.Lib.Approx.norm_one_le
    calc ‖D‖ ≤ ‖push h Hs‖ + ‖Hb‖ * ‖push h (1 : Matrix (Λs × Fin M) (Λs × Fin M) ℂ)‖ :=
          (norm_sub_le _ _).trans (add_le_add le_rfl (Matrix.l2_opNorm_mul _ _))
      _ ≤ a + a * 1 := add_le_add ((norm_push_le h Hs).trans hHsa)
          (mul_le_mul hHba h1 (norm_nonneg _) ha)
      _ = 2 * a := by ring
  have hterm : ∀ x v y : Λb, ‖block D x v‖ * ‖block X v y‖ ≤ 2 * a * E := by
    intro x v y
    by_cases hv : v.1 ∈ Λs ∧ v.1 ∈ F
    · refine mul_le_mul ((QD.Lib.norm_block_le D x v).trans hDn) ?_ (norm_nonneg _) (by positivity)
      refine (block_push_proj h _ Q v y).trans ?_
      simp only [hv.1, ↓reduceDIte]
      split_ifs with hy
      · refine (hdec hHs hRs hz ha hHsa _ _).trans ?_
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
        refine div_le_div_of_nonneg_right (neg_le_neg ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hdist v.1 hv.2 y.1 hy.2) hcE.le
      · exact hE0
    · rw [block_diff_eq_zero h hRb hagree hbdry x v hv, norm_zero, zero_mul]
      positivity
  have hsum : ‖D * X‖ ≤ 2 * ((Λb.card : ℝ) ^ 3 * (2 * a * E)) := by
    refine (norm_le_sum_blocks _).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    have hc : (Fintype.card Λb : ℝ) = Λb.card := by rw [Fintype.card_coe]
    calc ∑ x, ∑ y, ‖block (D * X) x y‖ ≤ ∑ _x : Λb, ∑ _y : Λb, ∑ _v : Λb, 2 * a * E :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
            (norm_block_mul_le D X x y).trans (Finset.sum_le_sum fun v _ => hterm x v y)
      _ = (Λb.card : ℝ) ^ 3 * (2 * a * E) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc]
          ring
  rw [compare_identity h hHs hHb hz hQ]
  calc ‖orbProjSet M Q * matResolvent Hb z * (D * X)‖ ≤ ‖orbProjSet M Q‖ * ‖matResolvent Hb z‖ * ‖D * X‖ :=
        (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ 1 * z.im⁻¹ * (2 * ((Λb.card : ℝ) ^ 3 * (2 * a * E))) := by
        refine mul_le_mul (mul_le_mul (norm_orbProjSet_le Q) (norm_matResolvent_le hHb hz) (norm_nonneg _)
          zero_le_one) hsum (norm_nonneg _) (by positivity)
    _ = _ := by rw [hE]; ring

end QD.M9Transport
