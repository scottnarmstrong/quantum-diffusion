module

public import QD.Proofs.M9Locality.Quant
public import QD.Defs.M4.Setting
public import Mathlib.Topology.Instances.Matrix

/-!
# Lemma 14.10: the set of inputs on which the bounds hold is closed

The probabilities of the proof of Lemma 14.10 are of the sets of Gaussian coordinates whose input has branches with the
bounds. Here such a set is closed: the branches and the inverses in the bounds range over compact balls, and every condition is a
closed one.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M9Locality

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {S : Matrix Λ Λ ℝ} {𝒬 : Matrix Λ Λ ℂ} {s N Cf : ℝ} {z z₁ z₂ w κ vs : ℂ}
  {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g g₁ g₂ : Λ → ℂ}
  {E : Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Prop}

/-- The bounds of §14.7 at one parameter, with the further condition `E` of the case on the input and
its resolvent. -/
def SingleB (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (s N Cf : ℝ)
    (E : Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Prop) (z κ vs : ℂ)
    (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : Λ → ℂ) : Prop :=
  M4.IsStabilityBranch H S s z g ∧ matOpNorm H ≤ N ∧ matOpNorm (shiftedResolvent H S s z g) ≤ N ∧
    (∀ x, 0 < (g x).im ∧ ((g x).im)⁻¹ ≤ N) ∧
    FactorBounds S (1 - s) Cf (Tm 𝒬 κ vs g g)
      (twoRes (shiftedResolvent H S s z g) (shiftedResolvent H S s z g)ᴴ)
      (twoRes (shiftedResolvent H S s z g) (shiftedResolvent H S s z g)) ∧
    E H (shiftedResolvent H S s z g)

/-- The closed form of `SingleB`, with the resolvent `G` and the two inverses `V`, `R` as data. -/
def ClosedB (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (s N Cf : ℝ)
    (E : Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Prop) (z κ vs : ℂ)
    (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : Λ → ℂ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (V R : Matrix Λ Λ ℂ) : Prop :=
  shiftedArg H S s z g * G = 1 ∧ ‖G‖ ≤ N ∧ ‖H‖ ≤ N ∧ (∀ x, g x = siteTrace G x) ∧ (∀ x, N⁻¹ ≤ (g x).im) ∧
    ‖Tm 𝒬 κ vs g g‖ ≤ Cf ∧ ‖((1 - s : ℝ) : ℂ) • twoRes G Gᴴ‖ ≤ Cf ∧
    (1 + ((1 - s : ℝ) : ℂ) • (twoRes G Gᴴ * (1 - cplx S))) * V = 1 ∧ ‖V‖ ≤ Cf ∧
    ‖((1 - s : ℝ) : ℂ) • twoRes G G‖ ≤ Cf ∧ (1 - ((1 - s : ℝ) : ℂ) • (twoRes G G * cplx S)) * R = 1 ∧ ‖R‖ ≤ Cf ∧
    E H G

lemma inv_of_right {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ} (h : A * B = 1) :
    IsUnit A ∧ A⁻¹ = B :=
  ⟨(Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_right_inverse h), Matrix.inv_eq_right_inv h⟩

lemma mul_inv_of_unit {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} (h : IsUnit A) : A * A⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 h)

lemma ClosedB.resolvent {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {V R : Matrix Λ Λ ℂ}
    (h : ClosedB S 𝒬 s N Cf E z κ vs H g G V R) : shiftedResolvent H S s z g = G :=
  (inv_of_right h.1).2

lemma singleB_closed (h : SingleB S 𝒬 s N Cf E z κ vs H g) :
    ∃ V R : Matrix Λ Λ ℂ, ClosedB S 𝒬 s N Cf E z κ vs H g (shiftedResolvent H S s z g) V R := by
  obtain ⟨hb, hH, hG, him, ⟨⟨hT, hX, hu, hi⟩, hXr, hur, hir⟩, hE⟩ := h
  have hsol : SolvesShifted H S s z g := by
    rcases hb with ⟨-, h, -⟩ | ⟨hz, -, h, -⟩
    · exact h
    · have e : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [hz])
      rwa [← e] at h
  refine ⟨_, _, mul_inv_of_unit hsol.1, hG, hH, hsol.2, fun x => ?_, hT, hX, mul_inv_of_unit hu, hi, hXr,
    mul_inv_of_unit hur, hir, hE⟩
  exact inv_le_of_inv_le₀ (him x).1 (him x).2

lemma closed_singleB {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {V R : Matrix Λ Λ ℂ}
    (hS : IsWalk S) (hs : s < 1) (hz : 0 ≤ z.im) (hN : 0 < N)
    (h : ClosedB S 𝒬 s N Cf E z κ vs H g G V R) : SingleB S 𝒬 s N Cf E z κ vs H g := by
  have eG := h.resolvent
  obtain ⟨h1, hG, hH, htr, him, hT, hX, hV, hVn, hXr, hR, hRn, hE⟩ := h
  have hu := (inv_of_right h1).1
  have hsol : SolvesShifted H S s z g := ⟨hu, fun x => by rw [eG]; exact htr x⟩
  have hpos : ∀ x, 0 < (g x).im := fun x => (inv_pos.2 hN).trans_le (him x)
  obtain ⟨u1, i1⟩ := inv_of_right hV
  obtain ⟨u2, i2⟩ := inv_of_right hR
  refine ⟨?_, hH, ?_, fun x => ⟨hpos x, inv_le_of_inv_le₀ hN (him x)⟩, ?_, eG.symm ▸ hE⟩
  · rcases hz.lt_or_eq with hz | hz
    · exact Or.inl ⟨hz, hsol, fun x => (hpos x).le⟩
    have e : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [← hz])
    refine Or.inr ⟨hz.symm, ?_⟩
    unfold IsPositiveBranch
    rw [← e]
    refine ⟨hs, hsol, fun x => ?_, eG.symm ▸ u2⟩
    obtain ⟨y, hy⟩ : ∃ y, 0 < S x y := by
      by_contra hcon
      push Not at hcon
      have := Finset.sum_nonpos fun y (_ : y ∈ Finset.univ) => hcon y
      rw [hS.row x] at this
      norm_num at this
    exact Finset.sum_pos' (fun w _ => mul_nonneg (hS.nonneg x w) (hpos w).le)
      ⟨y, Finset.mem_univ _, mul_pos hy (hpos y)⟩
  · rw [eG]
    exact hG
  · rw [eG]
    exact ⟨⟨hT, hX, u1, i1.symm ▸ hVn⟩, hXr, u2, i2.symm ▸ hRn⟩

/-! ### Closedness -/

section Topology

variable {X : Type*} [TopologicalSpace X] {H' : X → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g' : X → Λ → ℂ}
  {G' G'' : X → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {V' R' : X → Matrix Λ Λ ℂ}

lemma cont_twoRes (h : Continuous G') (h' : Continuous G'') : Continuous fun x => twoRes (G' x) (G'' x) := by
  refine continuous_matrix fun a b => ?_
  simp only [twoRes]
  refine continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_)
  exact (h.matrix_elem _ _).mul (h'.matrix_elem _ _)

lemma cont_Tm (h : Continuous g') (h' : Continuous R') (κ vs : ℂ) {g'' : X → Λ → ℂ} (h'' : Continuous g'') :
    Continuous fun x => Tm (R' x) κ vs (g' x) (g'' x) := by
  have hd : Continuous fun x => fun y => traceGap (g' x) (fun y => starRingEnd ℂ (g'' x y)) y - vs := by
    refine continuous_pi fun y => ?_
    simp only [traceGap]
    exact ((((continuous_apply y).comp h).sub (Complex.continuous_conj.comp
      ((continuous_apply y).comp h''))).div_const _).sub continuous_const
  exact continuous_const.add ((hd.matrix_diagonal.matrix_mul h').fun_const_smul κ)

lemma cont_siteTrace (h : Continuous G') (y : Λ) : Continuous fun x => siteTrace (G' x) y := by
  simp only [siteTrace]
  exact continuous_const.mul (continuous_finsetSum _ fun i _ => h.matrix_elem _ _)

lemma cont_mnorm {n : Type*} [Fintype n] [DecidableEq n] {f : X → Matrix n n ℂ} (h : Continuous f) :
    Continuous fun x => ‖f x‖ := continuous_norm.comp h

lemma cont_arg (hH : Continuous H') (hg : Continuous g') :
    Continuous fun x => shiftedArg (H' x) S s z (g' x) := by
  have h : Continuous fun x => (orbDiag (cplx S *ᵥ g' x) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) := by
    unfold orbDiag
    refine Continuous.matrix_diagonal (continuous_pi fun a => ?_)
    exact (continuous_apply a.1).comp (continuous_const.matrix_mulVec hg)
  exact (hH.sub continuous_const).sub (h.fun_const_smul _)

lemma isClosed_right_inverse {n : Type*} [Fintype n] [DecidableEq n] {A B : X → Matrix n n ℂ} (hA : Continuous A)
    (hB : Continuous B) (b : ℝ) : IsClosed {x | A x * B x = 1 ∧ ‖B x‖ ≤ b} :=
  (isClosed_eq (hA.matrix_mul hB) continuous_const).inter (isClosed_le (cont_mnorm hB) continuous_const)

lemma isClosed_factors (hg : Continuous g') (hG : Continuous G') (hV : Continuous V') (hR : Continuous R') :
    IsClosed {x | ‖Tm 𝒬 κ vs (g' x) (g' x)‖ ≤ Cf ∧ ‖((1 - s : ℝ) : ℂ) • twoRes (G' x) (G' x)ᴴ‖ ≤ Cf ∧
      (1 + ((1 - s : ℝ) : ℂ) • (twoRes (G' x) (G' x)ᴴ * (1 - cplx S))) * V' x = 1 ∧ ‖V' x‖ ≤ Cf ∧
      ‖((1 - s : ℝ) : ℂ) • twoRes (G' x) (G' x)‖ ≤ Cf ∧
      (1 - ((1 - s : ℝ) : ℂ) • (twoRes (G' x) (G' x) * cplx S)) * R' x = 1 ∧ ‖R' x‖ ≤ Cf} := by
  have hGc : Continuous fun x => (G' x)ᴴ := hG.matrix_conjTranspose
  have hX1 := cont_twoRes hG hGc
  have hX2 := cont_twoRes hG hG
  have c1 : IsClosed {x | ‖Tm 𝒬 κ vs (g' x) (g' x)‖ ≤ Cf} :=
    isClosed_le (cont_mnorm (cont_Tm hg continuous_const κ vs hg)) continuous_const
  have c2 : IsClosed {x | ‖((1 - s : ℝ) : ℂ) • twoRes (G' x) (G' x)ᴴ‖ ≤ Cf} :=
    isClosed_le (cont_mnorm (hX1.fun_const_smul _)) continuous_const
  have c3 : IsClosed {x | (1 + ((1 - s : ℝ) : ℂ) • (twoRes (G' x) (G' x)ᴴ * (1 - cplx S))) * V' x = 1 ∧
      ‖V' x‖ ≤ Cf} :=
    isClosed_right_inverse (continuous_const.add ((hX1.matrix_mul continuous_const).fun_const_smul _)) hV Cf
  have c4 : IsClosed {x | ‖((1 - s : ℝ) : ℂ) • twoRes (G' x) (G' x)‖ ≤ Cf} :=
    isClosed_le (cont_mnorm (hX2.fun_const_smul _)) continuous_const
  have c5 : IsClosed {x | (1 - ((1 - s : ℝ) : ℂ) • (twoRes (G' x) (G' x) * cplx S)) * R' x = 1 ∧ ‖R' x‖ ≤ Cf} :=
    isClosed_right_inverse (continuous_const.sub ((hX2.matrix_mul continuous_const).fun_const_smul _)) hR Cf
  convert c1.inter (c2.inter (c3.inter (c4.inter c5))) using 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, and_assoc]

lemma isClosed_closedB (hH : Continuous H') (hg : Continuous g') (hG : Continuous G') (hV : Continuous V')
    (hR : Continuous R') (hE : IsClosed {p : Matrix (Λ × Fin M) (Λ × Fin M) ℂ × Matrix (Λ × Fin M) (Λ × Fin M) ℂ |
      E p.1 p.2}) :
    IsClosed {x | ClosedB S 𝒬 s N Cf E z κ vs (H' x) (g' x) (G' x) (V' x) (R' x)} := by
  have c1 : IsClosed {x | shiftedArg (H' x) S s z (g' x) * G' x = 1 ∧ ‖G' x‖ ≤ N} :=
    isClosed_right_inverse (cont_arg hH hg) hG N
  have c2 : IsClosed {x | ‖H' x‖ ≤ N} := isClosed_le (cont_mnorm hH) continuous_const
  have c3 : IsClosed {x | ∀ y, g' x y = siteTrace (G' x) y} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun y => isClosed_eq ((continuous_apply y).comp hg) (cont_siteTrace hG y)
  have c4 : IsClosed {x | ∀ y, N⁻¹ ≤ (g' x y).im} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun y =>
      isClosed_le continuous_const (Complex.continuous_im.comp ((continuous_apply y).comp hg))
  have c5 := isClosed_factors (S := S) (𝒬 := 𝒬) (s := s) (Cf := Cf) (κ := κ) (vs := vs) hg hG hV hR
  have c6 : IsClosed {x | E (H' x) (G' x)} := hE.preimage (hH.prodMk hG)
  convert c1.inter (c2.inter (c3.inter (c4.inter (c5.inter c6)))) using 1
  ext x
  simp only [ClosedB, Set.mem_ofPred_eq, Set.mem_inter_iff, and_assoc]

end Topology

/-- The condition of the case on the input and its resolvent is closed. -/
lemma isClosed_case [Nonempty Λ] (case : Bool) (a b r ε : ℝ) :
    IsClosed {p : Matrix (Λ × Fin M) (Λ × Fin M) ℂ × Matrix (Λ × Fin M) (Λ × Fin M) ℂ |
      (case = true → matOpNorm p.1 ≤ a ∧ matOpNorm p.2 ≤ b) ∧ (case = false → BlockTailsAtMost r ε p.2)} := by
  cases case
  swap
  · simp only [forall_const, Bool.true_eq_false, IsEmpty.forall_iff, and_true]
    exact (isClosed_le (cont_mnorm continuous_fst) continuous_const).inter
      (isClosed_le (cont_mnorm continuous_snd) continuous_const)
  simp only [Bool.false_eq_true, IsEmpty.forall_iff, true_and, forall_const, BlockTailsAtMost]
  have hb : ∀ x y : Λ, Continuous fun p : Matrix (Λ × Fin M) (Λ × Fin M) ℂ × Matrix (Λ × Fin M) (Λ × Fin M) ℂ =>
      matOpNorm (block p.2 x y) := by
    intro x y
    exact cont_mnorm (continuous_matrix fun i j => continuous_snd.matrix_elem (x, i) (y, j))
  have sup : ∀ f : Λ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ × Matrix (Λ × Fin M) (Λ × Fin M) ℂ → ℝ,
      (∀ x, Continuous (f x)) → IsClosed {p | (⨆ x, f x p) ≤ ε} := by
    intro f hf
    have e : {p | (⨆ x, f x p) ≤ ε} = ⋂ x, {p | f x p ≤ ε} := by
      ext p
      rw [Set.mem_iInter]
      exact ciSup_le_iff (Set.finite_range fun x : Λ => f x p).bddAbove
    rw [e]
    exact isClosed_iInter fun x => isClosed_le (hf x) continuous_const
  exact (sup _ fun x => continuous_finsetSum _ fun y _ => hb x y).inter
    (sup _ fun y => continuous_finsetSum _ fun x _ => hb x y)

/-- The data of one parameter: trace field, resolvent and two inverses. -/
abbrev BData (Λ : Finset (Fin 3 → ℤ)) (M : ℕ) : Type :=
  (Λ → ℂ) × Matrix (Λ × Fin M) (Λ × Fin M) ℂ × Matrix Λ Λ ℂ × Matrix Λ Λ ℂ

/-- The balls in which the data of one parameter lie. -/
def bBall (Λ : Finset (Fin 3 → ℤ)) (M : ℕ) (N Cf : ℝ) : Set (BData Λ M) :=
  Metric.closedBall 0 N ×ˢ Metric.closedBall 0 N ×ˢ Metric.closedBall 0 Cf ×ˢ Metric.closedBall 0 Cf

lemma isCompact_bBall (N Cf : ℝ) : IsCompact (bBall Λ M N Cf) := by
  have : ProperSpace (Matrix (Λ × Fin M) (Λ × Fin M) ℂ) := FiniteDimensional.proper ℂ _
  have : ProperSpace (Matrix Λ Λ ℂ) := FiniteDimensional.proper ℂ _
  exact (isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))

lemma mem_bBall {V R : Matrix Λ Λ ℂ} {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hN : 0 ≤ N)
    (h : ClosedB S 𝒬 s N Cf E z κ vs H g G V R) : (g, G, V, R) ∈ bBall Λ M N Cf := by
  obtain ⟨-, hG, -, htr, -, -, -, -, hVn, -, -, hRn, -⟩ := h
  refine ⟨?_, mem_closedBall_zero_iff.2 hG, mem_closedBall_zero_iff.2 hVn, mem_closedBall_zero_iff.2 hRn⟩
  rw [mem_closedBall_zero_iff]
  refine (pi_norm_le_iff_of_nonneg hN).2 fun y => ?_
  change ‖g y‖ ≤ N
  rw [htr y]
  exact norm_siteTrace_le hN fun a => Bd.of_norm hG _ _

/-- The closed form of the conditions at the pair. -/
def PairC (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (s Cf : ℝ) (κ vs : ℂ) (d₁ d₂ : BData Λ M) (V : Matrix Λ Λ ℂ) : Prop :=
  ‖Tm 𝒬 κ vs d₁.1 d₂.1‖ ≤ Cf ∧ ‖((1 - s : ℝ) : ℂ) • twoRes d₁.2.1 d₂.2.1ᴴ‖ ≤ Cf ∧
    (1 + ((1 - s : ℝ) : ℂ) • (twoRes d₁.2.1 d₂.2.1ᴴ * (1 - cplx S))) * V = 1 ∧ ‖V‖ ≤ Cf

lemma isClosed_pairC {X : Type*} [TopologicalSpace X] {d₁ d₂ : X → BData Λ M} {V : X → Matrix Λ Λ ℂ}
    (h1 : Continuous d₁) (h2 : Continuous d₂) (hV : Continuous V) :
    IsClosed {x | PairC S 𝒬 s Cf κ vs (d₁ x) (d₂ x) (V x)} := by
  have hX := cont_twoRes h1.snd.fst h2.snd.fst.matrix_conjTranspose
  have c1 : IsClosed {x | ‖Tm 𝒬 κ vs (d₁ x).1 (d₂ x).1‖ ≤ Cf} :=
    isClosed_le (cont_mnorm (cont_Tm h1.fst continuous_const κ vs h2.fst)) continuous_const
  have c2 : IsClosed {x | ‖((1 - s : ℝ) : ℂ) • twoRes (d₁ x).2.1 (d₂ x).2.1ᴴ‖ ≤ Cf} :=
    isClosed_le (cont_mnorm (hX.fun_const_smul _)) continuous_const
  have c3 : IsClosed {x | (1 + ((1 - s : ℝ) : ℂ) • (twoRes (d₁ x).2.1 (d₂ x).2.1ᴴ * (1 - cplx S))) * V x = 1 ∧
      ‖V x‖ ≤ Cf} :=
    isClosed_right_inverse (continuous_const.add ((hX.matrix_mul continuous_const).fun_const_smul _)) hV Cf
  exact c1.inter (c2.inter c3)

/-- The closed set of inputs and data. -/
def dataSet (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (s N Cf : ℝ)
    (E : Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Prop)
    (z₁ z₂ κ₁ vs₁ κ₂ vs₂ κ vs : ℂ) :
    Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ × BData Λ M × BData Λ M × Matrix Λ Λ ℂ) :=
  {p | ClosedB S 𝒬 s N Cf E z₁ κ₁ vs₁ p.1 p.2.1.1 p.2.1.2.1 p.2.1.2.2.1 p.2.1.2.2.2 ∧
    ClosedB S 𝒬 s N Cf E z₂ κ₂ vs₂ p.1 p.2.2.1.1 p.2.2.1.2.1 p.2.2.1.2.2.1 p.2.2.1.2.2.2 ∧
    PairC S 𝒬 s Cf κ vs p.2.1 p.2.2.1 p.2.2.2}

lemma isClosed_dataSet
    (hE : IsClosed {p : Matrix (Λ × Fin M) (Λ × Fin M) ℂ × Matrix (Λ × Fin M) (Λ × Fin M) ℂ | E p.1 p.2})
    (κ₁ vs₁ κ₂ vs₂ : ℂ) : IsClosed (dataSet S 𝒬 s N Cf E z₁ z₂ κ₁ vs₁ κ₂ vs₂ κ vs) := by
  have h0 : Continuous fun p : Matrix (Λ × Fin M) (Λ × Fin M) ℂ × BData Λ M × BData Λ M × Matrix Λ Λ ℂ => p.1 :=
    continuous_fst
  have d1 : Continuous fun p : Matrix (Λ × Fin M) (Λ × Fin M) ℂ × BData Λ M × BData Λ M × Matrix Λ Λ ℂ => p.2.1 :=
    continuous_snd.fst
  have d2 : Continuous fun p : Matrix (Λ × Fin M) (Λ × Fin M) ℂ × BData Λ M × BData Λ M × Matrix Λ Λ ℂ => p.2.2.1 :=
    continuous_snd.snd.fst
  have dV : Continuous fun p : Matrix (Λ × Fin M) (Λ × Fin M) ℂ × BData Λ M × BData Λ M × Matrix Λ Λ ℂ => p.2.2.2 :=
    continuous_snd.snd.snd
  exact (isClosed_closedB h0 d1.fst d1.snd.fst d1.snd.snd.fst d1.snd.snd.snd hE).inter
    ((isClosed_closedB h0 d2.fst d2.snd.fst d2.snd.snd.fst d2.snd.snd.snd hE).inter (isClosed_pairC d1 d2 dV))

/-- A closed set of pairs with data in a compact set has a closed projection. -/
lemma isClosed_proj {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {K : Set Y} (hK : IsCompact K)
    {C : Set (X × Y)} (hC : IsClosed C) : IsClosed {x | ∃ y ∈ K, (x, y) ∈ C} := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have h := isClosedMap_fst_of_compactSpace (Y := K) _
    (hC.preimage (continuous_id.prodMap (continuous_subtype_val (p := fun y => y ∈ K))))
  convert h using 1
  ext x
  constructor
  · rintro ⟨y, hy, h⟩
    exact ⟨(x, ⟨y, hy⟩), h, rfl⟩
  · rintro ⟨⟨x', y⟩, h, rfl⟩
    exact ⟨y.1, y.2, h⟩

/-- The inputs with branches and all the bounds form a closed set. -/
lemma isClosed_good (hS : IsWalk S) (hs : s < 1) (hz₁ : 0 ≤ z₁.im) (hz₂ : 0 ≤ z₂.im) (hN : 0 < N)
    (hE : IsClosed {p : Matrix (Λ × Fin M) (Λ × Fin M) ℂ × Matrix (Λ × Fin M) (Λ × Fin M) ℂ | E p.1 p.2})
    (κ₁ vs₁ κ₂ vs₂ : ℂ) :
    IsClosed {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ | ∃ g₁ g₂ : Λ → ℂ,
      SingleB S 𝒬 s N Cf E z₁ κ₁ vs₁ H g₁ ∧ SingleB S 𝒬 s N Cf E z₂ κ₂ vs₂ H g₂ ∧
      TransferFactorBounds S (1 - s) Cf (Tm 𝒬 κ vs g₁ g₂)
        (twoRes (shiftedResolvent H S s z₁ g₁) (shiftedResolvent H S s z₂ g₂)ᴴ)} := by
  have : ProperSpace (Matrix Λ Λ ℂ) := FiniteDimensional.proper ℂ _
  have hK := (isCompact_bBall (Λ := Λ) (M := M) N Cf).prod
    ((isCompact_bBall (Λ := Λ) (M := M) N Cf).prod (isCompact_closedBall (0 : Matrix Λ Λ ℂ) Cf))
  have himg := isClosed_proj hK (isClosed_dataSet (S := S) (𝒬 := 𝒬) (s := s) (N := N) (Cf := Cf) (z₁ := z₁)
    (z₂ := z₂) (κ := κ) (vs := vs) hE κ₁ vs₁ κ₂ vs₂)
  convert himg using 1
  ext H
  constructor
  · rintro ⟨g₁, g₂, h1, h2, hT, hX, hu, hi⟩
    obtain ⟨V₁, R₁, c1⟩ := singleB_closed h1
    obtain ⟨V₂, R₂, c2⟩ := singleB_closed h2
    refine ⟨((g₁, shiftedResolvent H S s z₁ g₁, V₁, R₁), (g₂, shiftedResolvent H S s z₂ g₂, V₂, R₂),
      (1 + ((1 - s : ℝ) : ℂ) • (twoRes (shiftedResolvent H S s z₁ g₁) (shiftedResolvent H S s z₂ g₂)ᴴ *
        (1 - cplx S)))⁻¹), ⟨mem_bBall hN.le c1, mem_bBall hN.le c2, mem_closedBall_zero_iff.2 hi⟩,
      c1, c2, hT, hX, mul_inv_of_unit hu, hi⟩
  · rintro ⟨⟨d₁, d₂, V⟩, -, c1, c2, hT, hX, hu, hi⟩
    refine ⟨d₁.1, d₂.1, closed_singleB hS hs hz₁ hN c1, closed_singleB hS hs hz₂ hN c2, hT, ?_⟩
    obtain ⟨u, i⟩ := inv_of_right hu
    rw [c1.resolvent, c2.resolvent]
    exact ⟨hX, u, i.symm ▸ hi⟩

end QD.M9Locality
