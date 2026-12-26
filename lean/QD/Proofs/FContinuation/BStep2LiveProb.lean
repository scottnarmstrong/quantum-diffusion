module

public import QD.Proofs.FContinuation.BStep2LiveBlk
public import QD.Proofs.FContinuation.BStep2Live
public import QD.Proofs.FContinuation.BStep2Tail
public import QD.Proofs.FContinuation.BStep2Zero
public import QD.Proofs.FContinuation.BStep1Inc

/-!
# Proposition 11.5, Step 2: the relative norm of the increments over the blocks, with probability

proof of Proposition 11.5. Increments `I k` over the groups of roots of the blocks (`blockOf`) with noise `N` and root
drifts `Dr` whose coefficients have zero sums up to `σ'` except at one time `t₀` (every path) and are small far from their root on
an event `E` up to `T ≤ σ'` (`FarSmall`), with `∑ₖ I k t = F t - F s_a` a.e. Outside the events of Step 1 (`incBig`), of the
tails (`tail_masked`, two per block: the pairs in `(U₂ k × U₂ k) ∖ (U₁ k × U₁ k)`, at most `(L + 2R₂)⁶`, and the pairs off
`U₂ k × U₂ k`) and a null set, on `E`, for `s_a ≤ s₁ ≤ s₂ ≤ T` the relative norm of `F s₂ - F s₁` is at most `step2Bound`
(`step2_prob`): zero sums of `Y_k = I_k(s₂) - I_k(s₁)` by `groupIncrement_zeroSums_off`, `‖Y_k‖ ≤ b`, the entries in the two
regions at most `δ_i = 2(u_i + 4L³ε_i(s_b - s_a))`, and `relNorm_blocks`. The counts are those of one block: at most `4L³` roots
(`card_roots_block_le`, a site and three bonds per site) and `2M²` directions per root (`card_dirs_le`).
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal Matrix Matrix.Norms.L2Operator

namespace QD.FContinuation

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The entries of `K` with an index farther than `R` from the site of the root `r` are at most `ε`. -/
def FarSmall (R : ℕ) (ε : ℝ) (r : Root Λ) (K : Matrix Λ Λ ℂ) : Prop :=
  ∀ x y : Λ, (R < supDist x.1 (Root.site r).1 ∨ R < supDist y.1 (Root.site r).1) → ‖K x y‖ ≤ ε

lemma hasZeroSums_of_rowColZero {K : Matrix Λ Λ ℂ} (h : RowColZero K) : HasZeroSums K := by
  refine ⟨funext fun x => ?_, funext fun y => ?_⟩
  · simpa [Matrix.mulVec, dotProduct] using h.1 x
  · simpa [Matrix.vecMul, dotProduct] using h.2 y

/-- Off the enlargement of the block of a root, an index is far from the root. -/
lemma far_of_not_mem {o : Fin 3 → ℤ} {L : ℕ} (hL : 0 < L) (R : ℕ) {r : Root Λ} {k : Blocks Λ o L}
    (hk : blockOf o L r = k) {x y : Λ} (h : ¬(x.1 ∈ blockBox o L R k.1 ∧ y.1 ∈ blockBox o L R k.1)) :
    R < supDist x.1 (Root.site r).1 ∨ R < supDist y.1 (Root.site r).1 := by
  subst hk
  by_cases hx : x.1 ∈ blockBox o L R (blockOf o L r).1
  · exact Or.inr (lt_supDist_of_not_mem hL fun hy => h ⟨hx, hy⟩)
  · exact Or.inl (lt_supDist_of_not_mem hL hx)

/-- An entry of a sum of root drifts over a group, each small, is at most `|group| ε`. -/
lemma norm_sum_entry_le {s : Finset (Root Λ)} {D : Root Λ → Matrix Λ Λ ℂ} {ε : ℝ} {x y : Λ}
    (h : ∀ r ∈ s, ‖D r x y‖ ≤ ε) : ‖(∑ r ∈ s, D r) x y‖ ≤ s.card * ε := by
  rw [Matrix.sum_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ h).trans ?_)
  rw [nsmul_eq_mul]

/-- A root is determined by its site and its kind (the site itself, or the direction of its bond). -/
def rootCode : Root Λ → (Fin 3 → ℤ) × Option (Fin 3)
  | .inl x => (x.1, none)
  | .inr b => (b.1.1.1, some b.1.2)

lemma rootCode_fst (r : Root Λ) : (rootCode r).1 = (Root.site r).1 := by
  rcases r with x | b <;> rfl

lemma rootCode_injective : Function.Injective (rootCode (Λ := Λ)) := by
  intro r r' h
  rcases r with x | ⟨⟨x, i⟩, hb⟩ <;> rcases r' with x' | ⟨⟨x', i'⟩, hb'⟩ <;>
    simp only [rootCode, Prod.mk.injEq, reduceCtorEq, and_false, Option.some.injEq] at h
  · rw [Subtype.ext h.1]
  · obtain ⟨h1, h2⟩ := h
    have : x = x' := Subtype.ext h1
    subst this h2
    rfl

/-- **A block has at most `4L³` roots**: its sites lie in a box of side `L`, each with itself and three bonds. -/
lemma card_roots_block_le {o : Fin 3 → ℤ} {L : ℕ} (hL : 0 < L) (k : Blocks Λ o L) :
    ((Finset.univ.filter (blockOf o L · = k)).card : ℝ) ≤ 4 * (L : ℝ) ^ 3 := by
  have h := Finset.card_le_card_of_injOn (s := Finset.univ.filter (blockOf o L · = k))
    (t := blockBox o L 0 k.1 ×ˢ (Finset.univ : Finset (Option (Fin 3)))) rootCode (fun r hr => by
      refine Finset.mem_product.2 ⟨?_, Finset.mem_univ _⟩
      rw [rootCode_fst, ← (Finset.mem_filter.1 hr).2]
      exact mem_blockBox_blockIdx hL _) rootCode_injective.injOn
  rw [Finset.card_product, Finset.card_univ] at h
  have hc : ((blockBox o L 0 k.1).card : ℝ) = (L : ℝ) ^ 3 := by rw [card_blockBox]; simp
  calc _ ≤ (((blockBox o L 0 k.1).card * Fintype.card (Option (Fin 3)) : ℕ) : ℝ) := by exact_mod_cast h
    _ = 4 * (L : ℝ) ^ 3 := by push_cast; rw [hc]; simp; ring

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

/-- Zero sums of the increment over a group, from the zero sums of the coefficients except at `t₀`. -/
lemma group_zeroSums (hIE : QD.ItoIntegralExists.Stmt) {Wl : LatticeDirection M → ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianFamily P ℱ Wl) {s : Finset (Root Λ)} {sa : ℝ≥0} {σ' : Ω → ℝ≥0}
    {N : CubeDirection Λ M → ℝ≥0 → Ω → Matrix Λ Λ ℂ} {Dr : Root Λ → ℝ≥0 → Ω → Matrix Λ Λ ℂ}
    {I : ℝ≥0 → Ω → Matrix Λ Λ ℂ}
    (hI : M3.IsGroupIncrement P ℱ (fun ι => Wl ι.toLattice) s sa σ' N (fun t ω => ∑ r ∈ s, Dr r t ω) I) (t₀ : ℝ≥0)
    (hZ : ∀ ω t, sa ≤ t → t ≤ σ' ω → t ≠ t₀ → (∀ ι, RowColZero (N ι t ω)) ∧ ∀ r, RowColZero (Dr r t ω))
    (hDi : ∀ᵐ ω ∂P, ∀ t, sa ≤ t → ∀ r x y,
      IntervalIntegrable (fun u : ℝ => (if u.toNNReal ≤ σ' ω then Dr r u.toNNReal ω else 0) x y) volume sa t) :
    ∀ᵐ ω ∂P, ∀ t, sa ≤ t → RowColZero (I t ω) := by
  have hWc : IsBrownianFamily P ℱ (fun ι : CubeDirection Λ M => Wl ι.toLattice) :=
    QD.Lib.ItoTools.brownian_subfamily hW QD.Lib.toLattice_injective
  refine groupIncrement_zeroSums_off hIE hWc hI t₀ (fun ι t ω h1 h2 h3 => (hZ ω t h1.le h2 h3).1 ι)
    (fun t ω h1 h2 h3 => ⟨fun x => ?_, fun y => ?_⟩) ?_
  · simp only [Matrix.sum_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun r _ => ((hZ ω t h1 h2 h3).2 r).1 x
  · simp only [Matrix.sum_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun r _ => ((hZ ω t h1 h2 h3).2 r).2 y
  · filter_upwards [hDi] with ω hω t ht x y
    have e : (fun u : ℝ => (if u.toNNReal ≤ σ' ω then ∑ r ∈ s, Dr r u.toNNReal ω else 0) x y) =
        ∑ r ∈ s, fun u : ℝ => (if u.toNNReal ≤ σ' ω then Dr r u.toNNReal ω else 0) x y := by
      funext u
      rw [Finset.sum_apply]
      split_ifs <;> simp [Matrix.sum_apply]
    rw [e]
    exact IntervalIntegrable.sum _ fun r _ => hω t ht r x y

/-- The tail event of one block on a set `Q` of pairs off its enlargement by `R`, by `tail_masked`. -/
lemma tail_block (hIE : QD.ItoIntegralExists.Stmt) (hmax : QD.M2Maximal.Stmt) (hex : QD.ExitStopping.Stmt)
    (haug : QD.AugmentBrownian.Stmt) (hrc : QD.BrownianRightCont.Stmt) {Wl : LatticeDirection M → ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianFamily P ℱ Wl) {o : Fin 3 → ℤ} {L : ℕ} (hL : 0 < L) (R : ℕ) (k : Blocks Λ o L)
    {sa sb : ℝ≥0} (hab : sa ≤ sb) {σ' T : Ω → ℝ≥0} (hσb : ∀ ω, σ' ω ≤ sb) (hT : ∀ ω, T ω ≤ σ' ω)
    {N : CubeDirection Λ M → ℝ≥0 → Ω → Matrix Λ Λ ℂ} {Dr : Root Λ → ℝ≥0 → Ω → Matrix Λ Λ ℂ}
    {I : ℝ≥0 → Ω → Matrix Λ Λ ℂ}
    (hI : M3.IsGroupIncrement P ℱ (fun ι => Wl ι.toLattice) (Finset.univ.filter (blockOf o L · = k)) sa σ' N
      (fun t ω => ∑ r ∈ Finset.univ.filter (blockOf o L · = k), Dr r t ω) I)
    (E : Set Ω) (Q : Finset (Λ × Λ)) (hQ : ∀ p ∈ Q, ¬(p.1.1 ∈ blockBox o L R k.1 ∧ p.2.1 ∈ blockBox o L R k.1))
    {B ε u v₀ : ℝ} (hQB : (Q.card : ℝ) ≤ B) (hε : 0 ≤ ε) (hu : 0 < u) (hv0 : 0 < v₀)
    (hv : 4 * (L : ℝ) ^ 3 * (2 * M ^ 2) * (B * ε ^ 2) * ((sb : ℝ) - sa) ≤ v₀)
    (hloc : ∀ ω ∈ E, ∀ t, sa ≤ t → t ≤ T ω →
      (∀ ι, FarSmall R ε ι.root (N ι t ω)) ∧ ∀ r, FarSmall R ε r (Dr r t ω))
    (A : Set Ω) (hA : MeasurableSet[ℱ sa] A) :
    P (A ∩ E ∩ {ω | ∃ t, sa ≤ t ∧ t ≤ T ω ∧ ∃ p ∈ Q, u + 4 * (L : ℝ) ^ 3 * ε * ((sb : ℝ) - sa) < ‖I t ω p.1 p.2‖}) ≤
      ENNReal.ofReal (2 * Fintype.card Λ * Real.exp (-(u ^ 2) / (2 * v₀))) * P A := by
  have hc := card_roots_block_le hL k
  have hsab : (0 : ℝ) ≤ (sb : ℝ) - sa := sub_nonneg.2 (by exact_mod_cast hab)
  refine tail_masked hIE hmax hex haug hrc hW hab hσb hI E hT Q hε (by positivity) hu hv0 (le_trans ?_ hv) ?_ ?_ A hA
  · refine mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right hc (by positivity))
      (mul_le_mul_of_nonneg_right hQB (sq_nonneg _)) (by positivity) (by positivity)) hsab
  · intro ω hω ι t hι h1 h2 p hp
    rw [Finset.mem_filter] at hι
    exact (hloc ω hω t h1.le h2).1 ι p.1 p.2 (far_of_not_mem hL R hι.2 (hQ p hp))
  · intro ω hω t h1 h2 p hp
    refine (norm_sum_entry_le fun r hr => ?_).trans (mul_le_mul_of_nonneg_right hc hε)
    rw [Finset.mem_filter] at hr
    exact (hloc ω hω t h1 h2).2 r p.1 p.2 (far_of_not_mem hL R hr.2 (hQ p hp))

lemma rowColZero_sub {A B : Matrix Λ Λ ℂ} (hA : RowColZero A) (hB : RowColZero B) : RowColZero (A - B) :=
  ⟨fun x => by simp only [Matrix.sub_apply, Finset.sum_sub_distrib, hA.1 x, hB.1 x, sub_self],
    fun y => by simp only [Matrix.sub_apply, Finset.sum_sub_distrib, hA.2 y, hB.2 y, sub_self]⟩

/-- **Step 2 on one interval, with probability.** Outside the events of Step 1 and of the tails and a null set, on `E`, the
relative norm of `F s₂ - F s₁` for `s_a ≤ s₁ ≤ s₂ ≤ T` is at most `step2Bound` with `β = b` and the tails
`δ_i = 2(u_i + 4L³ε_i(s_b - s_a))`. -/
theorem step2_prob (hIE : QD.ItoIntegralExists.Stmt) (hmax : QD.M2Maximal.Stmt) (hex : QD.ExitStopping.Stmt)
    (haug : QD.AugmentBrownian.Stmt) (hrc : QD.BrownianRightCont.Stmt) (hlocz : QD.M2Localization.Stmt)
    {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ (ℰ : Matrix Λ Λ ℂ) (r : ℝ), 0 < r → IsEnergyFloor (walkMatrix c Λ) ℰ r (1 / 2) →
    ∀ Kg : ℝ, 0 ≤ Kg → (∀ Z : Matrix Λ Λ ℂ, HasZeroSums Z → relNorm ℰ Z ≤ ENNReal.ofReal (Kg * ‖Z‖)) →
    ∀ (o : Fin 3 → ℤ) (L R₁ R₂ : ℕ), 0 < L → R₁ ≤ R₂ → r ≤ (L : ℝ) + 2 * R₁ →
    ∀ (M : ℕ) (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (Wl : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ Wl →
    ∀ (sa sb : ℝ≥0) (σ' T : Ω → ℝ≥0), sa ≤ sb → (∀ ω, σ' ω ≤ sb) → (∀ ω, T ω ≤ σ' ω) →
    ∀ (N : CubeDirection Λ M → ℝ≥0 → Ω → Matrix Λ Λ ℂ) (Dr : Root Λ → ℝ≥0 → Ω → Matrix Λ Λ ℂ)
      (F : ℝ≥0 → Ω → Matrix Λ Λ ℂ) (I : Blocks Λ o L → ℝ≥0 → Ω → Matrix Λ Λ ℂ),
    (∀ k, M3.IsGroupIncrement P ℱ (fun ι => Wl ι.toLattice) (Finset.univ.filter (blockOf o L · = k)) sa σ' N
      (fun t ω => ∑ r ∈ Finset.univ.filter (blockOf o L · = k), Dr r t ω) (I k)) →
    (∀ᵐ ω ∂P, ∀ t, sa ≤ t → t ≤ σ' ω → ∑ k, I k t ω = F t ω - F sa ω) →
    ∀ t₀ : ℝ≥0, (∀ ω t, sa ≤ t → t ≤ σ' ω → t ≠ t₀ → (∀ ι, RowColZero (N ι t ω)) ∧ ∀ r, RowColZero (Dr r t ω)) →
    (∀ᵐ ω ∂P, ∀ t, sa ≤ t → ∀ r x y,
      IntervalIntegrable (fun u : ℝ => (if u.toNNReal ≤ σ' ω then Dr r u.toNNReal ω else 0) x y) volume sa t) →
    ∀ bnd pr : ℝ, 0 ≤ bnd →
    (∀ k (A : Set Ω), MeasurableSet[ℱ sa] A → P (A ∩ incBig bnd sa σ' (I k)) ≤ ENNReal.ofReal pr * P A) →
    ∀ (E : Set Ω) (ε₁ ε₂ u₁ u₂ v₁ v₂ : ℝ), 0 ≤ ε₁ → 0 ≤ ε₂ → 0 < u₁ → 0 < u₂ → 0 < v₁ → 0 < v₂ →
    4 * (L : ℝ) ^ 3 * (2 * M ^ 2) * ((((L : ℝ) + 2 * R₂) ^ 3) ^ 2 * ε₁ ^ 2) * ((sb : ℝ) - sa) ≤ v₁ →
    4 * (L : ℝ) ^ 3 * (2 * M ^ 2) * ((Fintype.card Λ : ℝ) ^ 2 * ε₂ ^ 2) * ((sb : ℝ) - sa) ≤ v₂ →
    (∀ ω ∈ E, ∀ t, sa ≤ t → t ≤ T ω →
      (∀ ι, FarSmall R₁ ε₁ ι.root (N ι t ω) ∧ FarSmall R₂ ε₂ ι.root (N ι t ω)) ∧
      ∀ r, FarSmall R₁ ε₁ r (Dr r t ω) ∧ FarSmall R₂ ε₂ r (Dr r t ω)) →
    ∀ A : Set Ω, MeasurableSet[ℱ sa] A →
      P (A ∩ E ∩ {ω | ∃ s₁ s₂ : ℝ≥0, sa ≤ s₁ ∧ s₁ ≤ s₂ ∧ s₂ ≤ T ω ∧
        ENNReal.ofReal (step2Bound C r L R₁ R₂ Kg (Fintype.card Λ) bnd
          (2 * (u₁ + 4 * (L : ℝ) ^ 3 * ε₁ * ((sb : ℝ) - sa)))
          (2 * (u₂ + 4 * (L : ℝ) ^ 3 * ε₂ * ((sb : ℝ) - sa)))) < relNorm ℰ (F s₂ ω - F s₁ ω)}) ≤
        (Fintype.card Λ : ℝ≥0∞) * (ENNReal.ofReal pr +
          ENNReal.ofReal (2 * Fintype.card Λ * Real.exp (-(u₁ ^ 2) / (2 * v₁))) +
          ENNReal.ofReal (2 * Fintype.card Λ * Real.exp (-(u₂ ^ 2) / (2 * v₂)))) * P A := by
  obtain ⟨C, hC, hB⟩ := relNorm_blocks hlocz hc0 hc1
  refine ⟨C, hC, fun n Λ hΛ c hc hdeg ℰ r hr hfl Kg hKg0 hKg o L R₁ R₂ hL hR hrL M Ω mΩ P ℱ Wl hW sa sb σ' T hab
    hσb hT N Dr F I hI hsum t₀ hZ hDi bnd pr hbnd hbig E ε₁ ε₂ u₁ u₂ v₁ v₂ hε₁ hε₂ hu₁ hu₂ hv₁ hv₂ hvv₁ hvv₂ hlocE
    A hA => ?_⟩
  classical
  have hsab : (0 : ℝ) ≤ (sb : ℝ) - sa := sub_nonneg.2 (by exact_mod_cast hab)
  have hcr : (0 : ℝ) ≤ 4 * (L : ℝ) ^ 3 := by positivity
  have hδ₁ : 0 ≤ 2 * (u₁ + 4 * (L : ℝ) ^ 3 * ε₁ * ((sb : ℝ) - sa)) := by
    have := mul_nonneg (mul_nonneg hcr hε₁) hsab
    linarith
  have hδ₂ : 0 ≤ 2 * (u₂ + 4 * (L : ℝ) ^ 3 * ε₂ * ((sb : ℝ) - sa)) := by
    have := mul_nonneg (mul_nonneg hcr hε₂) hsab
    linarith
  have hgood : ∀ᵐ ω ∂P, (∀ t, sa ≤ t → t ≤ σ' ω → ∑ k, I k t ω = F t ω - F sa ω) ∧
      ∀ k t, sa ≤ t → RowColZero (I k t ω) :=
    hsum.and (ae_all_iff.2 fun k => group_zeroSums hIE hW (hI k) t₀ hZ hDi)
  have hG := ae_iff.1 hgood
  let Q₁ : Blocks Λ o L → Finset (Λ × Λ) := fun k => Finset.univ.filter fun p : Λ × Λ =>
    (p.1.1 ∈ blockBox o L R₂ k.1 ∧ p.2.1 ∈ blockBox o L R₂ k.1) ∧
      ¬(p.1.1 ∈ blockBox o L R₁ k.1 ∧ p.2.1 ∈ blockBox o L R₁ k.1)
  let Q₂ : Blocks Λ o L → Finset (Λ × Λ) := fun k => Finset.univ.filter fun p : Λ × Λ =>
    ¬(p.1.1 ∈ blockBox o L R₂ k.1 ∧ p.2.1 ∈ blockBox o L R₂ k.1)
  have hQ₁c : ∀ k, ((Q₁ k).card : ℝ) ≤ (((L : ℝ) + 2 * R₂) ^ 3) ^ 2 := fun k => by
    have := card_filter_pairs_le (blockBox o L R₂ k.1)
      (fun p : Λ × Λ => ¬(p.1.1 ∈ blockBox o L R₁ k.1 ∧ p.2.1 ∈ blockBox o L R₁ k.1))
    rwa [card_blockBox] at this
  have hQ₂c : ∀ k, ((Q₂ k).card : ℝ) ≤ (Fintype.card Λ : ℝ) ^ 2 := fun k => by
    have : (Q₂ k).card ≤ Fintype.card (Λ × Λ) := Finset.card_le_univ _
    rw [Fintype.card_prod] at this
    rw [sq]
    exact_mod_cast this
  let tl : (Blocks Λ o L → Finset (Λ × Λ)) → ℝ → ℝ → Blocks Λ o L → Set Ω := fun Q ε u k => A ∩ E ∩
    {ω | ∃ t, sa ≤ t ∧ t ≤ T ω ∧ ∃ p ∈ Q k, u + 4 * (L : ℝ) ^ 3 * ε * ((sb : ℝ) - sa) < ‖I k t ω p.1 p.2‖}
  have hU0 : P (⋃ k, A ∩ incBig bnd sa σ' (I k)) ≤ ∑ _k : Blocks Λ o L, ENNReal.ofReal pr * P A :=
    (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun k _ => hbig k A hA)
  have hU1 : P (⋃ k, tl Q₁ ε₁ u₁ k) ≤
      ∑ _k : Blocks Λ o L, ENNReal.ofReal (2 * Fintype.card Λ * Real.exp (-(u₁ ^ 2) / (2 * v₁))) * P A :=
    (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun k _ => tail_block hIE hmax hex haug hrc hW hL R₁ k
      hab hσb hT (hI k) E (Q₁ k) (fun p hp => (Finset.mem_filter.1 hp).2.2) (hQ₁c k) hε₁ hu₁ hv₁ hvv₁
      (fun ω hω t h1 h2 => ⟨fun ι => ((hlocE ω hω t h1 h2).1 ι).1,
        fun r => ((hlocE ω hω t h1 h2).2 r).1⟩) A hA)
  have hU2 : P (⋃ k, tl Q₂ ε₂ u₂ k) ≤
      ∑ _k : Blocks Λ o L, ENNReal.ofReal (2 * Fintype.card Λ * Real.exp (-(u₂ ^ 2) / (2 * v₂))) * P A :=
    (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun k _ => tail_block hIE hmax hex haug hrc hW hL R₂ k
      hab hσb hT (hI k) E (Q₂ k) (fun p hp => (Finset.mem_filter.1 hp).2) (hQ₂c k) hε₂ hu₂ hv₂ hvv₂
      (fun ω hω t h1 h2 => ⟨fun ι => ((hlocE ω hω t h1 h2).1 ι).2,
        fun r => ((hlocE ω hω t h1 h2).2 r).2⟩) A hA)
  refine le_trans (measure_mono (μ := P) (t := (⋃ k, A ∩ incBig bnd sa σ' (I k)) ∪ (⋃ k, tl Q₁ ε₁ u₁ k) ∪
    (⋃ k, tl Q₂ ε₂ u₂ k) ∪ {ω | ¬((∀ t, sa ≤ t → t ≤ σ' ω → ∑ k, I k t ω = F t ω - F sa ω) ∧
      ∀ k t, sa ≤ t → RowColZero (I k t ω))}) ?_) ?_
  · rintro ω ⟨⟨hωA, hωE⟩, s₁, s₂, h1, h12, h2T, hlt⟩
    by_contra hcon
    simp only [mem_union, mem_iUnion, not_or, not_exists, mem_ofPred_eq, not_not] at hcon
    obtain ⟨⟨⟨hb, hq₁⟩, hq₂⟩, hg⟩ := hcon
    refine (not_le.2 hlt) ?_
    have hs₂σ : s₂ ≤ σ' ω := h2T.trans (hT ω)
    have hs₁σ : s₁ ≤ σ' ω := h12.trans hs₂σ
    have heq : F s₂ ω - F s₁ ω = ∑ k, (I k s₂ ω - I k s₁ ω) := by
      rw [Finset.sum_sub_distrib, hg.1 s₂ (h1.trans h12) hs₂σ, hg.1 s₁ h1 hs₁σ]
      abel
    rw [heq]
    have hent : ∀ (Q : Blocks Λ o L → Finset (Λ × Λ)) (ε u : ℝ), (∀ k, ω ∉ tl Q ε u k) → ∀ k (x y : Λ),
        (x, y) ∈ Q k → ‖(I k s₂ ω - I k s₁ ω) x y‖ ≤ 2 * (u + 4 * (L : ℝ) ^ 3 * ε * ((sb : ℝ) - sa)) := by
      intro Q ε u hq k x y hp
      have a₂ : ‖I k s₂ ω x y‖ ≤ u + 4 * (L : ℝ) ^ 3 * ε * ((sb : ℝ) - sa) :=
        le_of_not_gt fun h => hq k ⟨⟨hωA, hωE⟩, s₂, h1.trans h12, h2T, (x, y), hp, h⟩
      have a₁ : ‖I k s₁ ω x y‖ ≤ u + 4 * (L : ℝ) ^ 3 * ε * ((sb : ℝ) - sa) :=
        le_of_not_gt fun h => hq k ⟨⟨hωA, hωE⟩, s₁, h1, h12.trans h2T, (x, y), hp, h⟩
      rw [Matrix.sub_apply]
      linarith [norm_sub_le (I k s₂ ω x y) (I k s₁ ω x y)]
    refine hB n Λ hΛ c hc hdeg ℰ r hr hfl Kg hKg0 hKg o L R₁ R₂ hL hR hrL _ bnd _ _ hbnd hδ₁ hδ₂
      (fun k => hasZeroSums_of_rowColZero (rowColZero_sub (hg.2 k s₂ (h1.trans h12)) (hg.2 k s₁ h1)))
      (fun k => ?_) (fun k x y hx hy => hent Q₁ ε₁ u₁ hq₁ k x y (Finset.mem_filter.2 ⟨Finset.mem_univ _, hx, hy⟩))
      (fun k x y hxy => hent Q₂ ε₂ u₂ hq₂ k x y (Finset.mem_filter.2 ⟨Finset.mem_univ _, hxy⟩))
    by_contra hn
    exact hb k ⟨hωA, s₁, s₂, h1, h12, hs₂σ, not_le.1 hn⟩
  · refine ((measure_union_le (μ := P) _ _).trans (add_le_add ((measure_union_le (μ := P) _ _).trans
      (add_le_add (measure_union_le (μ := P) _ _) le_rfl)) le_rfl)).trans ?_
    rw [hG, add_zero]
    refine (add_le_add (add_le_add hU0 hU1) hU2).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hK : (Fintype.card (Blocks Λ o L) : ℝ≥0∞) ≤ Fintype.card Λ := by exact_mod_cast card_blocks_le o L
    calc (Fintype.card (Blocks Λ o L) : ℝ≥0∞) * (ENNReal.ofReal pr * P A) +
          Fintype.card (Blocks Λ o L) *
            (ENNReal.ofReal (2 * Fintype.card Λ * Real.exp (-(u₁ ^ 2) / (2 * v₁))) * P A) +
          Fintype.card (Blocks Λ o L) *
            (ENNReal.ofReal (2 * Fintype.card Λ * Real.exp (-(u₂ ^ 2) / (2 * v₂))) * P A) =
        (Fintype.card (Blocks Λ o L) : ℝ≥0∞) * (ENNReal.ofReal pr +
          ENNReal.ofReal (2 * Fintype.card Λ * Real.exp (-(u₁ ^ 2) / (2 * v₁))) +
          ENNReal.ofReal (2 * Fintype.card Λ * Real.exp (-(u₂ ^ 2) / (2 * v₂)))) * P A := by ring
      _ ≤ _ := by gcongr

end QD.FContinuation
