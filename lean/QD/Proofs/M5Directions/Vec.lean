module

public import QD.Proofs.M5Directions.Inv
public import QD.Proofs.M5Directions.Core
public import QD.Statements.M5.M5Deletion

/-!
# Steps 1-2 for a pair of fixed unit vectors

proof of Proposition 9.2. For fixed unit vectors `u` at `x` and `u'` at `y` (equal if `x = y`), rotate them to the
first coordinate vectors of their sites (`QD.M5Directions.map_conj_gaussMatLaw`, `QD.M5Directions.tripleCount_conj`); the
counts (9.28) on triples `𝒜₁, 𝒜₂` around `x, y` give the necessary counts (9.30) by Lemma 9.11, and the
coordinate test `QD.M5Directions.pair_test` bounds `P[counts ∧ |u^* 𝒴_{xy} u'| > T]`, also for the resolvent with a set `D` of
at most one site deleted.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix

namespace QD.M5Directions

open QD.Lib.ImaginaryTools QD.Lib.GaussMatrix

section Reindex

variable {n κ : Type} [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ]

/-- Counts are unchanged by a relabelling of the coordinates. -/
lemma eigCount_submatrix_equiv (hI : QD.CauchyInterlacing.Stmt) {A : Matrix n n ℂ} (hA : A.IsHermitian) (e : κ ≃ n)
    (t : ℝ) : eigCountAtLeast (A.submatrix e e) t = eigCountAtLeast A t := by
  set U : Matrix n κ ℂ := Matrix.of fun a k => if a = e k then 1 else 0 with hU
  have h1 : Uᴴ * U = 1 := by
    ext k l
    simp [hU, Matrix.mul_apply, Matrix.one_apply, apply_ite (star : ℂ → ℂ), eq_comm]
  have h2 : Uᴴ * A * U = A.submatrix e e := by
    ext k l
    simp [hU, Matrix.mul_apply, apply_ite (star : ℂ → ℂ)]
  rw [← h2, eigCount_conj hI hA h1 (Fintype.card_congr e)]

end Reindex

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
lemma matImPart_apply (Y : Matrix ι ι ℂ) (a b : ι) :
    matImPart Y a b = (2 * Complex.I)⁻¹ * (Y a b - star (Y b a)) := by
  simp [matImPart, Matrix.sub_apply, Matrix.conjTranspose_apply]

/-- Lemma 9.11, read on the decoupled matrix: the count on `𝒜 ∖ 𝓑` for the resolvent with `𝓑` decoupled. -/
lemma deletion_count (hD : QD.M5Deletion.Stmt) (hI : QD.CauchyInterlacing.Stmt) {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) {z : ℂ} (hz : 0 < z.im) (A B : Finset ι) {lam : ℝ} {q : ℕ}
    (hq : q ≤ eigCountAtLeast (compress (matImPart (matResolvent H z)) A) lam) :
    q ≤ eigCountAtLeast (compress (matImPart (matResolvent (decouple H B) z)) (A.filter (· ∉ B))) lam + B.card +
      (A ∩ B).card := by
  have h := hD ι H hH z hz A B lam q hq
  set As := A.subtype (· ∈ Bᶜ) with hAs
  let e : (A.filter (· ∉ B)) ≃ As :=
    { toFun := fun a => ⟨⟨a.1, Finset.mem_compl.2 (Finset.mem_filter.1 a.2).2⟩,
        Finset.mem_subtype.2 (Finset.mem_filter.1 a.2).1⟩
      invFun := fun a => ⟨a.1.1, Finset.mem_filter.2 ⟨Finset.mem_subtype.1 a.2, Finset.mem_compl.1 a.1.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hC : (compress (matImPart (deletedResolvent H z B)) As).submatrix e e =
      compress (matImPart (matResolvent (decouple H B) z)) (A.filter (· ∉ B)) := by
    ext i j
    have hi := (Finset.mem_filter.1 i.2).2
    have hj := (Finset.mem_filter.1 j.2).2
    simp only [Matrix.submatrix_apply, compress, rectBlock, matImPart_apply]
    rw [resolvent_decouple hH hz B hi hj, resolvent_decouple hH hz B hj hi]
    rfl
  rw [← hC, eigCount_submatrix_equiv hI (A := compress (matImPart (deletedResolvent H z B)) As)
    ((isHermitian_matImPart _).submatrix _) e]
  exact h

lemma measurable_resolvent (z : ℂ) : Measurable fun H : Matrix ι ι ℂ => matResolvent H z :=
  QD.Lib.ItoTools.measurable_matinv (continuous_id.sub continuous_const).measurable

section Sites

variable {σ : Type} [Fintype σ] [DecidableEq σ] {M : ℕ}

lemma measurableSet_tripleCount (z : ℂ) (b : ℝ) (A : Finset σ) :
    MeasurableSet {H : Matrix (σ × Fin M) (σ × Fin M) ℂ | TripleCount z b H A} := by
  have hc : Continuous fun Y : Matrix (σ × Fin M) (σ × Fin M) ℂ => compress (matImPart Y) (orbitalsOf M A) := by
    unfold compress rectBlock matImPart
    fun_prop
  exact measurableSet_le measurable_const (measurable_eigCountAtLeast (hc.measurable.comp (measurable_resolvent z))
    (fun H => (isHermitian_matImPart _).submatrix _) _)

omit [Fintype σ] [DecidableEq σ] in
lemma card_orbitalsOf (D : Finset σ) : (orbitalsOf M D).card = D.card * M := by
  simp [orbitalsOf, Finset.card_product]

/-- **Steps 1-2 for fixed unit vectors** (proof of Proposition 9.2). -/
theorem vec_test (hD : QD.M5Deletion.Stmt) (hB : QD.M5BallClaim.Stmt) (hI : QD.CauchyInterlacing.Stmt)
    (s : σ → σ → ℝ) (hs : ∀ x y, s x y = s y x) {z : ℂ} (hz : 0 < z.im) (hM : 16 ≤ M) (D : Finset σ)
    (hD1 : D.card ≤ 1) {x y : σ} (hx : x ∉ D) (hy : y ∉ D) {A₁ A₂ : Finset σ} (hA₁D : ∀ w ∈ A₁, w ∉ D)
    (hA₂D : ∀ w ∈ A₂, w ∉ D) {c : ℝ} (hc : 0 < c) (hA₁s : ∀ w ∈ A₁, c ≤ s w x ^ 2) (hA₂s : ∀ w ∈ A₂, c ≤ s w y ^ 2)
    {b T : ℝ} (hT : 0 < T) (hsmall : Real.exp 1 ≤ ((M - 1 : ℕ) : ℝ) * (c * Real.exp (-(100 * b)) * T))
    (u u' : EuclideanSpace ℂ (Fin M)) (hu : ‖u‖ = 1) (hu' : ‖u'‖ = 1) (hxy : x = y → u = u') :
    gaussMatLaw (fun a b : σ × Fin M => s a.1 b.1) {H | TripleCount z b H A₁ ∧ TripleCount z b H A₂ ∧
        T < ‖star (u : Fin M → ℂ) ⬝ᵥ
          (block (matResolvent (decouple H (orbitalsOf M D)) z) x y *ᵥ (u' : Fin M → ℂ))‖} ≤
      2 * ENNReal.ofReal ((Real.exp 1 / (((M - 1 : ℕ) : ℝ) * (c * Real.exp (-(100 * b)) * T))) ^ (M - 1)) := by
  have hM0 : 0 < M := by omega
  set o₀ : Fin M := ⟨0, hM0⟩ with ho₀
  obtain ⟨Ux, hUx, hUx0⟩ := exists_unitary_col hM0 u hu
  obtain ⟨Uy, hUy, hUy0⟩ := exists_unitary_col hM0 u' hu'
  set U : σ → Matrix (Fin M) (Fin M) ℂ := fun w => if w = x then Ux else Uy with hUdef
  have hU : ∀ w, (U w)ᴴ * U w = 1 := fun w => by
    by_cases h : w = x
    · simp only [hUdef, h, ite_true, hUx]
    · simp only [hUdef, h, ite_false, hUy]
  have hcol : (fun p => U x p o₀) = (u : Fin M → ℂ) := funext fun p => by
    simp only [hUdef, ite_true]; exact hUx0 p
  have hcol' : (fun p => U y p o₀) = (u' : Fin M → ℂ) := funext fun p => by
    by_cases h : y = x
    · simp only [hUdef, h, ite_true]; rw [← hxy h.symm]; exact hUx0 p
    · simp only [hUdef, h, ite_false]; exact hUy0 p
  have hV := blockDiag_unitary hU
  set sd : σ × Fin M → σ × Fin M → ℝ := fun a b => s a.1 b.1 with hsd
  set E := {H : Matrix (σ × Fin M) (σ × Fin M) ℂ | TripleCount z b H A₁ ∧ TripleCount z b H A₂ ∧
    T < ‖matResolvent (decouple H (orbitalsOf M D)) z (x, o₀) (y, o₀)‖} with hE
  have hpre : {H : Matrix (σ × Fin M) (σ × Fin M) ℂ | TripleCount z b H A₁ ∧ TripleCount z b H A₂ ∧
      T < ‖star (u : Fin M → ℂ) ⬝ᵥ
        (block (matResolvent (decouple H (orbitalsOf M D)) z) x y *ᵥ (u' : Fin M → ℂ))‖} =
      (fun H => (blockDiag U)ᴴ * H * blockDiag U) ⁻¹' E := by
    ext H
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, hE]
    rw [tripleCount_conj hI hU, tripleCount_conj hI hU, decouple_conj, resolvent_conj hV.1 hV.2, conj_entry, hcol,
      hcol']
  have hEm : MeasurableSet E := by
    refine (measurableSet_tripleCount z b A₁).inter ((measurableSet_tripleCount z b A₂).inter ?_)
    have hc : Continuous fun H : Matrix (σ × Fin M) (σ × Fin M) ℂ => decouple H (orbitalsOf M D) := by
      refine continuous_pi fun a => continuous_pi fun b => ?_
      simp only [decouple_apply]
      split_ifs
      · exact continuous_const
      · exact (continuous_apply b).comp (continuous_apply a)
    have hm := hc.measurable
    exact measurableSet_lt measurable_const
      ((continuous_norm.measurable.comp (measurable_pi_apply _)).comp ((measurable_pi_apply _).comp
        ((measurable_resolvent z).comp hm)))
  have hconj : Measurable fun H : Matrix (σ × Fin M) (σ × Fin M) ℂ => (blockDiag U)ᴴ * H * blockDiag U := by
    fun_prop
  rw [hpre, ← Measure.map_apply hconj hEm, map_conj_gaussMatLaw s hs U hU, gaussMatLaw,
    Measure.map_apply (continuous_gauss _).measurable hEm]
  set ID := orbitalsOf M D with hID
  set sd' : σ × Fin M → σ × Fin M → ℝ := fun a b => if a ∈ ID ∨ b ∈ ID then 0 else sd a b with hsd'
  have hsd's : ∀ a b, sd' a b = sd' b a := fun a b => by
    simp only [hsd', hsd, hs a.1 b.1, or_comm]
  set c₁ : σ × Fin M := (x, o₀) with hc₁
  set c₂ : σ × Fin M := (y, o₀) with hc₂
  set B : Finset (σ × Fin M) := ID ∪ {c₁, c₂} with hBdef
  have hc₁D : c₁ ∉ ID := fun h => hx (mem_orbitalsOf.1 h)
  have hc₂D : c₂ ∉ ID := fun h => hy (mem_orbitalsOf.1 h)
  have hBcard : B.card ≤ M + 2 := by
    refine (Finset.card_union_le _ _).trans (add_le_add ?_ (Finset.card_le_two))
    rw [hID, card_orbitalsOf]
    nlinarith
  have hceil : 2 * M + 4 ≤ ⌈(9 / 4 : ℝ) * M⌉₊ := by
    have h1 : ((2 * M + 4 : ℕ) : ℝ) ≤ (9 / 4 : ℝ) * M := by
      have : (16 : ℝ) ≤ M := by exact_mod_cast hM
      push_cast; linarith
    exact_mod_cast h1.trans (Nat.le_ceil _)
  have hcount : ∀ {A : Finset σ} (g : (σ × Fin M) × (σ × Fin M) → ℝ), (∀ w ∈ A, w ∉ D) →
      TripleCount z b (gaussMatOfNoise sd g) A →
      M ≤ eigCountAtLeast (compress (matImPart (matResolvent (decouple (gaussMatOfNoise sd' g) {c₁, c₂}) z))
        ((orbitalsOf M A).filter (· ∉ B))) (Real.exp (-(100 * b))) := by
    intro A g hAD hT
    have hH : (gaussMatOfNoise sd g).IsHermitian := gauss_isHermitian (fun a b => hs a.1 b.1) g
    have hT' : 2 * M + 4 ≤ eigCountAtLeast (compress (matImPart (matResolvent (gaussMatOfNoise sd g) z))
        (orbitalsOf M A)) (Real.exp (-(100 * b))) := hceil.trans hT
    have h := deletion_count hD hI hH hz (orbitalsOf M A) B hT'
    have hsub : orbitalsOf M A ∩ B ⊆ {c₁, c₂} := fun a ha => by
      rw [Finset.mem_inter, hBdef, Finset.mem_union] at ha
      rcases ha.2 with h' | h'
      · exact absurd (mem_orbitalsOf.1 h') (hAD _ (mem_orbitalsOf.1 ha.1))
      · exact h'
    have hinter : (orbitalsOf M A ∩ B).card ≤ 2 := (Finset.card_le_card hsub).trans Finset.card_le_two
    have hdec : decouple (gaussMatOfNoise sd' g) {c₁, c₂} = decouple (gaussMatOfNoise sd g) B := by
      rw [hsd', ← decouple_gaussMatOfNoise, decouple_decouple]
    rw [hdec]
    omega
  refine le_trans (measure_mono ?_) (pair_test hB sd' hsd's hz c₁ c₂ ((orbitalsOf M A₁).filter (· ∉ B))
    ((orbitalsOf M A₂).filter (· ∉ B)) ?_ ?_ hc ?_ ?_ (Real.exp_pos _) (q := M) (by omega) hT hsmall)
  · intro g hg
    obtain ⟨h1, h2, h3⟩ := hg
    refine ⟨hcount g hA₁D h1, hcount g hA₂D h2, ?_⟩
    have : gaussMatOfNoise sd' g = decouple (gaussMatOfNoise sd g) ID := by
      rw [hsd', ← decouple_gaussMatOfNoise]
    rw [this]
    exact h3
  · intro a ha hab
    exact (Finset.mem_filter.1 ha).2 (Finset.mem_union_right _ hab)
  · intro a ha hab
    exact (Finset.mem_filter.1 ha).2 (Finset.mem_union_right _ hab)
  · intro a ha
    have haB := (Finset.mem_filter.1 ha).2
    have haD : a ∉ ID := fun h => haB (Finset.mem_union_left _ h)
    simp only [hsd', haD, hc₁D, or_self, ite_false, hsd]
    exact hA₁s _ (mem_orbitalsOf.1 (Finset.mem_filter.1 ha).1)
  · intro a ha
    have haB := (Finset.mem_filter.1 ha).2
    have haD : a ∉ ID := fun h => haB (Finset.mem_union_left _ h)
    simp only [hsd', haD, hc₂D, or_self, ite_false, hsd]
    exact hA₂s _ (mem_orbitalsOf.1 (Finset.mem_filter.1 ha).1)

end Sites

end QD.M5Directions
