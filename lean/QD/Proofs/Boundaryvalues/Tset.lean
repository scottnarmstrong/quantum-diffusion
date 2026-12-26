module

public import QD.Proofs.Boundaryvalues.GoodSet

/-!
# Proposition 3.4: the Borel set of matrices carrying all conclusions, and how a matrix enters it

proof of Proposition 3.4. `Tset t D` is `cset t` (good matrices with uniform boundary values) intersected with the
positivity sets of every single site and, for every `k`, of some `k` sites. A matrix enters it when it is good, its blocks have
uniform limits for one calculus (`BoundaryAsClaim`), the diagonal boundary blocks have positive definite imaginary part, and
some
`k` sites carry a positive definite `[Im G](E+i0)` for every `k` (Proposition 15.3).
-/

@[expose] public section

open MeasureTheory Filter Topology UnboundedSpectral
open scoped ComplexOrder

namespace QD.Boundaryvalues

open QD.Lib.ResolventLimit QD.Lib.GoodHamSet

variable {M : ℕ} {a b : ℝ} {t : ℕ → Set (ℝ × ℝ × ℝ)}

/-- The good set: uniform boundary values, and positivity on every site and on some `k` sites for every `k`. -/
def Tset (t : ℕ → Set (ℝ × ℝ × ℝ)) (D : Set ℝ) : Set (Mat M) :=
  cset t ∩ ((⋂ x : Site, posSet t D {x}) ∩ ⋂ k : ℕ, ⋃ S : Finset Site, ⋃ (_ : S.card = k), posSet t D S)

lemma measurableSet_Tset (hSA : SelfAdjointResolvent.Stmt) (ht : IsCauchyGrid a b t) {D : Set ℝ} (hD : D.Countable)
    (hDs : D ⊆ Set.Icc a b) : MeasurableSet (Tset (M := M) t D) :=
  (measurableSet_cset ht).inter ((MeasurableSet.iInter fun _ => measurableSet_posSet hSA ht hD hDs _).inter
    (MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
      measurableSet_posSet hSA ht hD hDs _))

/-- `[Im G](E+i0)` at one site is the imaginary part of the diagonal block. -/
lemma imBlock_singleton (h : Mat M) (x : Site) (E : ℝ) :
    imBlock h {x} E = (matImPart (bvBlock h x x E)).submatrix Prod.snd Prod.snd := by
  ext p q
  obtain ⟨⟨y, hy⟩, o⟩ := p
  obtain ⟨⟨z, hz⟩, o'⟩ := q
  rw [Finset.mem_singleton] at hy hz
  subst hy hz
  simp only [imBlock, imBoundaryMatrix, matImPart, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.conjTranspose_apply, smul_eq_mul]

lemma snd_injective_singleton (x : Site) : Function.Injective (Prod.snd : ({x} : Finset Site) × Fin M → Fin M) := by
  rintro ⟨⟨y, hy⟩, o⟩ ⟨⟨z, hz⟩, o'⟩ k
  rw [Finset.mem_singleton] at hy hz
  subst hy hz
  change o = o' at k
  subst k
  rfl

/-- **Entering the good set.** -/
lemma mem_Tset (hSA : SelfAdjointResolvent.Stmt) (ht : IsCauchyGrid a b t) (hab : a ≤ b) {D : Set ℝ}
    (hDs : D ⊆ Set.Icc a b) {h : Mat M} (hg : QD.Lib.ResolventLimit.Good h)
    (hU : ∀ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, IsBorelCalculus (hamOp h).closure Φ → ∀ x y : Site,
      ∃ Bf : ℝ → Matrix (Fin M) (Fin M) ℂ,
        TendstoUniformlyOn (fun (η : ℝ) (E : ℝ) => latticeResolventBlock Φ ((E : ℂ) + (η : ℂ) * Complex.I) x y) Bf
          (𝓝[>] 0) (Set.Icc a b))
    (h1 : ∀ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, IsBorelCalculus (hamOp h).closure Φ → ∀ x : Site, ∀ E ∈ Set.Icc a b,
      ∀ Bxx, IsBoundaryBlock Φ E x x Bxx → (matImPart Bxx).PosDef)
    (hk : ∀ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, IsBorelCalculus (hamOp h).closure Φ → ∀ k : ℕ,
      ∃ S : Finset Site, S.card = k ∧ ∀ E ∈ Set.Icc a b, ∀ A, IsImBoundaryMatrix Φ E S A → A.PosDef) :
    h ∈ Tset t D := by
  obtain ⟨Φ, hΦ⟩ := hg.exists_calculus
  have hc : h ∈ cset t := by
    refine ⟨hg, Set.mem_iInter.2 fun p => mem_cauchySet ht fun x _ y _ => ?_⟩
    obtain ⟨Bf, hBf⟩ := hU Φ hΦ x.1 y.1
    have hev : UniformContinuous fun A : Matrix (Fin M) (Fin M) ℂ => A x.2 y.2 :=
      (Pi.uniformContinuous_proj _ y.2).comp (Pi.uniformContinuous_proj _ x.2)
    refine ⟨fun E => Bf E x.2 y.2, (hev.comp_tendstoUniformlyOn hBf).congr ?_⟩
    filter_upwards [self_mem_nhdsWithin] with η hη E _
    exact block_apply_eq hg hΦ x.1 y.1 x.2 y.2 (ne_of_gt (Set.mem_Ioi.1 hη))
  refine ⟨hc, Set.mem_iInter.2 fun x => ?_, Set.mem_iInter.2 fun k => ?_⟩
  · refine mem_posSet_of_posDef hSA ht hc hab hDs fun E hE => ?_
    rw [imBlock_singleton]
    exact (h1 Φ hΦ x E hE _ (isBoundaryBlock_bvBlock hSA ht hc hΦ x x hE)).submatrix (snd_injective_singleton x)
  · obtain ⟨S, hS, hpos⟩ := hk Φ hΦ k
    refine Set.mem_iUnion₂.2 ⟨S, hS, mem_posSet_of_posDef hSA ht hc hab hDs fun E hE => ?_⟩
    exact hpos E hE _ ⟨fun x y => bvBlock h x.1 y.1 E, fun x y => isBoundaryBlock_bvBlock hSA ht hc hΦ x.1 y.1 hE, rfl⟩

end QD.Boundaryvalues
