module

public import QD.Proofs.Propagation.BadMomentPair
public import QD.Statements.M2.M2Continuation
public import QD.Lib.PairIncrement
public import QD.Lib.ResidualAlgebra
public import QD.Lib.Walk
public import QD.Lib.MomentDuhamel
public import QD.Lib.PersistShared

/-!
# Proposition 11.1, Step 2: (6.8) for the conjugate pair from Lemma 6.2

proof of Proposition 11.1 ("The stop gives the hypotheses of Lemma 7.12"): the hypothesis (7.20) of
Lemma 7.12 and `M3MomentconsClaim` is (6.8) of Lemma 6.2 (`QD.M2Continuation.Stmt`, an input) for the conjugate
pair `X⁺ = 𝒳(G, G^*)`: both places at the same upper parameter `z` and branch `g`, the second with the lower sign (`l₂ = true`),
no input drift (`H'_dr = 0`).

* `pairDrift_zero_input`: at `H'_dr = 0` the drift `∑_b (XS_bX + Ψ_b) + inX` of
  (6.8) is `QD.M3.pairDriftOn S s G₁ G₂ univ` (`QD.Lib.ResidualAlgebra.sum_pairRootDrift`).
* `exists_pair_m2c`: from Lemma 6.2 on an input `H` Hermitian at every time and given by the Brownian formula on
  `[s_in, s_fin]`, with the branch hypotheses at the live times `[s_in, τ]` (`τ ≤ s_fin` a stopping time), an integrand `B`, its
  Itô integral `N^X`, `B` almost surely the pair noise of `(G, G^*)` on `(s_in, τ]` and, almost surely,
  `X = X_{s_in} + (N^X - N^X_{s_in}) + ∫ pairDriftOn` on `[s_in, τ]` with the drift entries integrable: exactly `hNX`, `hB`, `hX`
  of `isPairIncrement_of_ae` (`BadMomentPair.lean`), with `X = 𝒳(G, G^*)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexConjugate NNReal

namespace QD.Propagation

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma twoRes_zero_left (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : twoRes (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) G = 0 := by
  funext x y
  simp [twoRes]

lemma twoRes_zero_right (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : twoRes G (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) = 0 := by
  funext x y
  simp [twoRes]

/-- **The drift of (6.8) without input drift** is `pairDriftOn` over all roots. -/
lemma pairDrift_zero_input (S : Matrix Λ Λ ℝ) (hS : ∀ x y, 0 ≤ S x y) (hsymm : ∀ x y, S x y = S y x) (s : ℝ)
    (G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    ∑ r : Root Λ, (twoRes G₁ G₂ * cplx (rootMatrix S r) * twoRes G₁ G₂ + pairRootDrift S s G₁ G₂ r) +
        (twoRes (inputDrift S s G₁ 0) G₂ + twoRes G₁ (inputDrift S s G₂ 0)) =
      M3.pairDriftOn S s G₁ G₂ Finset.univ := by
  rw [QD.Lib.PersistShared.inputDrift_zero, QD.Lib.PersistShared.inputDrift_zero, twoRes_zero_left, twoRes_zero_right, add_zero, add_zero, Finset.sum_add_distrib,
    QD.Lib.ResidualAlgebra.sum_pairRootDrift S hS hsymm s G₁ G₂ Finset.univ, M3.residualDrift]
  abel

section Pair

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

/-- The lower resolvent is the adjoint of the upper one at a Hermitian input. -/
lemma lowerRes_eq {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) (S : Matrix Λ Λ ℝ) (s : ℝ) (z : ℂ)
    (g : Λ → ℂ) : shiftedResolvent H S s (conj z) (fun x => conj (g x)) = (shiftedResolvent H S s z g)ᴴ := by
  have h := QD.Lib.PairIncrement.sideRes_eq hH S s true z g
  simpa [QD.Lib.PairIncrement.sideRes] using h

/-- Entries of a Pi-valued interval integrable function are interval integrable. -/
lemma intervalIntegrable_entry {f : ℝ → Λ → Λ → ℂ} {a b : ℝ} (hf : IntervalIntegrable f volume a b) (p q : Λ) :
    IntervalIntegrable (fun s => f s p q) volume a b := by
  let L : (Λ → Λ → ℂ) →L[ℝ] ℂ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Λ => ℂ) q).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Λ => Λ → ℂ) p)
  exact ⟨L.integrable_comp hf.1, L.integrable_comp hf.2⟩

/-- **(6.8) for the conjugate pair** (Lemma 6.2 at `z₁ = z₂ = z`, `l₂ = true`, `H'_dr = 0`), in the form of
the hypotheses `hNX`, `hB`, `hX` of `isPairIncrement_of_ae`. -/
theorem exists_pair_m2c (hm2c : QD.M2Continuation.Stmt) {cstar a b : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) {n : ℕ} (hΛ : IsCubeOfSide Λ n) {c : Cond} (hc : ∀ x j, cstar ≤ c x j)
    (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 1 ≤ M) {z : ℂ} (hz : z.re ∈ Set.Icc a b) (hz0 : 0 ≤ z.im) (hz1 : z.im ≤ 1)
    {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W) {sIn sFin : ℝ≥0} (hsF : sIn ≤ sFin)
    (hF1 : (sFin : ℝ) ≤ 1) {τ : Ω → ℝ≥0} (hτ : IsStoppingTime ℱ fun ω => (τ ω : WithTop ℝ≥0)) (hτF : ∀ ω, τ ω ≤ sFin)
    {H : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : ℝ≥0 → Ω → Λ → ℂ}
    (hH0 : Measurable[ℱ sIn] (H sIn)) (hHerm : ∀ t ω, (H t ω).IsHermitian)
    (hHeq : ∀ t ω, sIn ≤ t → t ≤ sFin → H t ω = H sIn ω + ∑ ι : CubeDirection Λ M,
      ((W ι.toLattice t ω - W ι.toLattice sIn ω : ℝ) : ℂ) • direction (walkMatrix c Λ) ι)
    (hbr : ∀ t ω, sIn ≤ t → t ≤ τ ω →
      (if 0 < z.im then IsUpperSolution (H t ω) (walkMatrix c Λ) t z (g t ω)
        else IsPositiveBranch (H t ω) (walkMatrix c Λ) t z.re (g t ω)) ∧
      IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes (shiftedResolvent (H t ω) (walkMatrix c Λ) t z (g t ω))
        (shiftedResolvent (H t ω) (walkMatrix c Λ) t z (g t ω)) * cplx (walkMatrix c Λ)))) :
    let S := walkMatrix c Λ
    let G : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => shiftedResolvent (H t ω) S t z (g t ω)
    ∃ (B : CubeDirection Λ M → ℝ≥0 → Ω → Matrix Λ Λ ℂ) (NX : ℝ≥0 → Ω → Matrix Λ Λ ℂ),
      IsItoIntegral P ℱ (fun ι => W ι.toLattice) B NX ∧
      (∀ᵐ ω ∂P, ∀ ι t, sIn < t → t ≤ τ ω → B ι t ω = pairNoise S t (G t ω) (G t ω)ᴴ ι) ∧
      ∀ᵐ ω ∂P, ∀ t, sIn ≤ t → t ≤ τ ω →
        (∀ p q, IntervalIntegrable (fun s : ℝ => M3.pairDriftOn S (s.toNNReal : ℝ) (G s.toNNReal ω)
          (G s.toNNReal ω)ᴴ Finset.univ p q) volume sIn t) ∧
        twoRes (G t ω) (G t ω)ᴴ = twoRes (G sIn ω) (G sIn ω)ᴴ + (NX t ω - NX sIn ω) +
          M3.matTimeIntegral (fun u => M3.pairDriftOn S u (G u ω) (G u ω)ᴴ Finset.univ) sIn t := by
  intro S G
  simp only [S, G]
  have hS : ∀ x y, 0 ≤ walkMatrix c Λ x y := QD.Lib.Walk.walkMatrix_nonneg (Λ := Λ) (fun x j => hc0.le.trans (hc x j)) hdeg
  have hsymm : ∀ x y, walkMatrix c Λ x y = walkMatrix c Λ y x := QD.Lib.Walk.walkMatrix_symm (Λ := Λ)
  have hlow : ∀ (t : ℝ≥0) ω, shiftedResolvent (H t ω) (walkMatrix c Λ) t (conj z) (fun x => conj (g t ω x)) =
      (shiftedResolvent (H t ω) (walkMatrix c Λ) t z (g t ω))ᴴ :=
    fun t ω => lowerRes_eq (hHerm t ω) S t z (g t ω)
  have hlive : ∀ ω t, sIn ≤ t → t ≤ τ ω → sIn ≤ t ∧ t ≤ sFin ∧ (t : WithTop ℝ≥0) ≤ (τ ω : WithTop ℝ≥0) :=
    fun ω t h1 h2 => ⟨h1, h2.trans (hτF ω), WithTop.coe_le_coe.2 h2⟩
  obtain ⟨H₀, g₁₀, g₂₀, -, -, -, hae, ⟨NX, hNX, hXd⟩, -⟩ := hm2c cstar hc0 hc1 a b ha hab hb n Λ hΛ c hc hdeg M hM z z
    false true hz hz hz0 hz1 rfl Ω mΩ P ℱ W hW sIn sFin (fun ω => (τ ω : WithTop ℝ≥0)) hsF hF1 hτ H 0 g g hH0
    (ae_of_all _ fun ω => hHerm sIn ω) (by simpa using isStronglyProgressive_const ℱ (0 : Λ × Fin M → Λ × Fin M → ℂ))
    (fun _ _ => Matrix.isHermitian_zero) (ae_of_all _ fun _ _ => by simp)
    (ae_of_all _ fun ω t h1 h2 => by simp [timeIntegral, hHeq t ω h1 h2])
    (ae_of_all _ fun ω t ht zg hzg => by
      have hb := hbr t ω ht.1 (WithTop.coe_le_coe.1 ht.2.2)
      simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hzg
      subst hzg
      exact hb)
  refine ⟨_, NX, hNX, ?_, ?_⟩
  · filter_upwards [hae] with ω hω ι t h1 h2
    have hl := hlive ω t h1.le h2
    obtain ⟨e1, e2, e3⟩ := hω t hl
    simp only [Set.indicator, Set.mem_ofPred_eq, hl, and_self, ite_true, Bool.false_eq_true, ite_false, e1, e2, e3,
      hlow]
  · filter_upwards [hXd] with ω hω t h1 h2
    obtain ⟨hint, heq⟩ := hω t (hlive ω t h1 h2)
    simp only [Bool.false_eq_true, ite_true, ite_false, hlow, Pi.zero_apply, QD.Lib.PersistShared.inputDrift_zero, twoRes_zero_left,
      twoRes_zero_right, add_zero, Finset.sum_add_distrib,
      QD.Lib.ResidualAlgebra.sum_pairRootDrift _ hS hsymm, M3.residualDrift, add_sub_cancel] at hint heq
    refine ⟨intervalIntegrable_entry hint, ?_⟩
    rw [heq]
    congr 1
    ext p q
    let L : (Λ → Λ → ℂ) →L[ℝ] ℂ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Λ => ℂ) q).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Λ => Λ → ℂ) p)
    have h := L.intervalIntegral_comp_comm hint
    rw [QD.Lib.Moment.matTimeIntegral_apply]
    exact h.symm

end Pair

end QD.Propagation
