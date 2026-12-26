module

public import QD.Statements.M2.M2Continuation
public import QD.Statements.M6.M6MaximumClaim
public import QD.Statements.M6.M6TraceClaim
public import QD.Lib.M6Path
public import QD.Lib.Ito
public import QD.Lib.ItoTools
public import QD.Lib.Lattice
public import QD.Lib.MomentDuhamel
public import QD.Proofs.M6Repeated.Ident
public import QD.Proofs.M6Repeated.Good

/-!
# Lemma 10.6: the forcing along the stopped path ((10.25), proof of Lemma 10.6)

`forcing_run`: along the stopped path of `QD.Lib.M6Path` (exit from the good inputs `D.good F`), `pair_ito` gives (10.16) for
`X = 𝒳(G, G)` (`l = false`) or `X = 𝒳(G, G^*)` (`l = true`); `forcing_bound` controls its martingale. Outside the event of
`forcing_bound`, at every time `s` up to which the trace field `gp` is a solution with unknowns in `F`, `gp` is the solution of
the path on `[0, s]` (uniqueness) and the forcing bound holds with the integrated drift (`forcingGood_of_path`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped Matrix ComplexConjugate NNReal ENNReal Matrix.Norms.L2Operator

namespace QD.M6Repeated

open QD.Lib.M6Path

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The path `𝒳(G_u, G_u)` (`l = false`) or `𝒳(G_u, G_u^*)` (`l = true`) of the trace field `g`. -/
noncomputable def pathX {Ω : Type*} (S : Matrix Λ Λ ℝ) (z : ℂ) (W : LatticeDirection M → ℝ≥0 → Ω → ℝ)
    (g : ℝ≥0 → Ω → Λ → ℂ) (l : Bool) (u : ℝ≥0) (ω : Ω) : Matrix Λ Λ ℂ :=
  twoRes (shiftedResolvent (hermitianBM S W u ω) S u z (g u ω))
    (secondRes l (shiftedResolvent (hermitianBM S W u ω) S u z (g u ω)))

/-- The second resolvent of `pair_ito` is `secondRes l G`. -/
lemma second_eq (l : Bool) {H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H'.IsHermitian) (S : Matrix Λ Λ ℝ) (t : ℝ)
    (z : ℂ) (g : Λ → ℂ) :
    (if l then shiftedResolvent H' S t (conj z) (fun x => conj (g x)) else shiftedResolvent H' S t z g) =
      secondRes l (shiftedResolvent H' S t z g) := by
  cases l
  · rfl
  · exact (QD.Lib.InputchangeShared.res_conjTranspose hH S t z g).symm

lemma second_eq_bm {Ω : Type*} (l : Bool) (S : Matrix Λ Λ ℝ) (W : LatticeDirection M → ℝ≥0 → Ω → ℝ) (t : ℝ≥0)
    (ω : Ω) (z : ℂ) (g : Λ → ℂ) :
    (if l then shiftedResolvent (hermitianBM S W t ω) S t (conj z) (fun x => conj (g x))
      else shiftedResolvent (hermitianBM S W t ω) S t z g) =
      secondRes l (shiftedResolvent (hermitianBM S W t ω) S t z g) :=
  second_eq l (isHermitian_input S _) S t z g

/-- The drift of (10.16): `∑_𝒜 (X S_𝒜 X + Ψ_𝒜) = X S X + ∑_𝒜 Ψ_𝒜`. -/
lemma drift_split (cd : Cond) (X : Matrix Λ Λ ℂ) (Ψ : Root Λ → Matrix Λ Λ ℂ) :
    ∑ r : Root Λ, (X * cplx (rootMatrix (walkMatrix cd Λ) r) * X + Ψ r) = X * cplx (walkMatrix cd Λ) * X + ∑ r, Ψ r := by
  rw [Finset.sum_add_distrib, QD.Lib.Moment.sum_root_sandwich]

/-- The stopped integrand: a sum of squares off the stopping set is zero. -/
lemma sum_indicator_sq_le {κ Ω : Type*} [Fintype κ] {A : Set Ω} {f : κ → Ω → Matrix Λ Λ ℂ} {ω : Ω} {x y : Λ} {w : ℝ}
    (hw : 0 ≤ w) (h : ω ∈ A → ∑ ι, ‖f ι ω x y‖ ^ 2 ≤ w) : ∑ ι, ‖A.indicator (f ι) ω x y‖ ^ 2 ≤ w := by
  by_cases hA : ω ∈ A
  · simp only [Set.indicator_of_mem hA]
    exact h hA
  · simp only [Set.indicator_of_notMem hA, Matrix.zero_apply, norm_zero]
    simpa using hw

theorem forcing_run (hCont : QD.M2Continuation.Stmt) (hMax : QD.M6MaximumClaim.Stmt) (hTr : QD.M6TraceClaim.Stmt)
    {cstar a b' : ℝ} (hcs : 0 < cstar) (hcs' : cstar ≤ 1 / 12) (ha : -2 < a) (hab : a ≤ b') (hb' : b' < 2) {n : ℕ}
    (hΛ : IsCubeOfSide Λ n) (cd : Cond) (hcd : ∀ x j, cstar ≤ cd x j) (hdeg : ∀ x, cd.degree x ≤ 1 / 2) (hM : 1 ≤ M)
    (l : Bool) {z m : ℂ} {T ε c C : ℝ} (D : Setup Λ M) (hD : D = ⟨walkMatrix cd Λ, z, m, T, ε, c, C⟩)
    (hzre : z.re ∈ Icc a b') (hη0 : 0 ≤ z.im) (hη1 : z.im ≤ 1) (hT0 : 0 ≤ T) (hT1 : T ≤ 1) (hTlt : T < 1 + z.im)
    (hTη : z.im = 0 → T < 1) (hc : 0 < c) {K : ℕ} (hKT : T ≤ (1 + z.im) * (1 - 4⁻¹ ^ K))
    {Cpr q Cq : ℝ} (hCpr : 1 ≤ Cpr) (hq : 1 ≤ q) (hCq : 0 < Cq)
    {F : Set (Unknowns Λ M)} (hclosed : IsClosed (D.good F))
    (hstart : ((0 : ℝ), (0 : CubeDirection Λ M → ℝ)) ∈ D.good F)
    (hnoise : ∀ p ∈ F, p.1 ≤ T →
      IsUnit (1 - ((1 - p.1 : ℝ) : ℂ) • (twoRes p.2.2.2.1 p.2.2.2.1 * cplx (walkMatrix cd Λ))) → ∀ x y,
      ∑ ι : CubeDirection Λ M, ‖pairNoise (walkMatrix cd Λ) p.1 p.2.2.2.1 (secondRes l p.2.2.2.1) ι x y‖ ^ 2 ≤
        weight z.im Cpr q Cq M x y p.1)
    (huniq : ∀ t : ℝ, t ≤ T → ∀ H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, H'.IsHermitian → ∀ g g' G G' J J',
      D.Base t H' g G J → D.Base t H' g' G' J' → g = g')
    {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W) (hW' : IsBrownianFamily P ℱ.rightCont W)
    (gp : ℝ≥0 → Ω → Λ → ℂ) (Live : ℝ≥0 → Ω → Prop)
    (hsol : ∀ ω s, Live s ω → (s : ℝ) ≤ T ∧ ∀ v ≤ s, ∃ G J,
      D.Base v (hermitianBM (walkMatrix cd Λ) W v ω) (gp v ω) G J ∧ ((v : ℝ), coords W v ω, gp v ω, G, J) ∈ F)
    (hdrift : ∀ ω s, Live s ω → ∀ v ≤ s, ∀ x y, ∑ r : Root Λ, ‖pairRootDrift (walkMatrix cd Λ) v
      (shiftedResolvent (hermitianBM (walkMatrix cd Λ) W v ω) (walkMatrix cd Λ) v z (gp v ω))
      (secondRes l (shiftedResolvent (hermitianBM (walkMatrix cd Λ) W v ω) (walkMatrix cd Λ) v z (gp v ω))) r x y‖ ≤
        Cq * heightLength (1 - v) z.im ^ 2 * prof z.im Cpr q x y v / (M : ℝ) ^ 2) :
    P {ω | ¬ ∀ s, Live s ω → ForcingGood (cplx (walkMatrix cd Λ)) (fun u => pathX (walkMatrix cd Λ) z W gp l u ω) s
        fun x y => (4 * K * 2 ^ q * Cq * (M : ℝ) ^ (-0.52 : ℝ) +
          Cq * (Real.log 2 + 2 * Real.log (heightLength (1 - s) z.im)) / (M : ℝ) ^ 2) * prof z.im Cpr q x y s} ≤
      ENNReal.ofReal (K * Fintype.card Λ ^ 2 * (2 * Real.exp (-(((M : ℝ) ^ (0.48 : ℝ)) ^ 2) / 2))) := by
  subst hD
  set S : Matrix Λ Λ ℝ := walkMatrix cd Λ with hS
  have hM0 : 0 < M := hM
  have hsT : ((T.toNNReal : ℝ≥0) : ℝ) = T := Real.coe_toNNReal _ hT0
  have hTb : 0 < 1 - T + z.im := by linarith
  obtain ⟨σ, gs, hσ, hσ1, hgsC, hgood⟩ := Setup.exists_path _ F hclosed hstart hW
  have hbranch : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (0 ≤ t ∧ t ≤ T.toNNReal ∧ (t : WithTop ℝ≥0) ≤ (σ ω : WithTop ℝ≥0)) →
      (if 0 < z.im then IsUpperSolution (hermitianBM S W t ω) S t z (gs t ω)
        else IsPositiveBranch (hermitianBM S W t ω) S t z.re (gs t ω)) ∧
      IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes (shiftedResolvent (hermitianBM S W t ω) S t z (gs t ω))
        (shiftedResolvent (hermitianBM S W t ω) S t z (gs t ω)) * cplx S)) := by
    filter_upwards [hgood] with ω hω t ht
    have hgd := hω.2.2 t (WithTop.coe_le_coe.1 ht.2.2)
    obtain ⟨G, J, hB, -⟩ := hgsC t ω hgd
    exact Setup.branch_of_base _ hTb hT1 hTη hη0 hc hgd.1.2 hB
  obtain ⟨H₀, g₁₀, g₂₀, -, -, -, hagree, ⟨NX, hNX, hdecX⟩, -⟩ := pair_ito hCont hcs hcs' ha hab hb' hΛ cd hcd hdeg hM
    z hzre hη0 hη1 l hW' T.toNNReal (by rw [hsT]; exact hT1) (fun ω => (σ ω : WithTop ℝ≥0)) hσ gs hbranch
  beta_reduce at hagree hNX hdecX
  simp only [Bool.false_eq_true, ↓reduceIte, second_eq_bm, drift_split] at hNX hdecX
  have hWc : IsBrownianFamily P ℱ.rightCont (fun ι : CubeDirection Λ M => W ι.toLattice) :=
    QD.Lib.ItoTools.brownian_subfamily hW' QD.Lib.toLattice_injective
  have hCpq : 0 < Cpr * q := mul_pos (by linarith) (by linarith)
  refine (measure_mono_ae ?_).trans (forcing_bound hMax hTr hWc hNX hM0 hη0 hT0 hTlt hKT hCpr hq hCq ?_)
  · filter_upwards [hagree, hdecX, QD.Lib.Ito.ae_continuous_of_isItoIntegral hNX] with ω hag hde hNc
    intro hbad hall
    refine hbad fun s hs => ?_
    obtain ⟨hsT', hall'⟩ := hsol ω s hs
    have hgdv : ∀ v ≤ s, ((v : ℝ), coords W v ω) ∈ Setup.good ⟨S, z, m, T, ε, c, C⟩ F := fun v hv => by
      obtain ⟨G, J, hB, hF⟩ := hall' v hv
      exact ⟨⟨v.coe_nonneg, (NNReal.coe_le_coe.2 hv).trans hsT'⟩, gp v ω, G, J, hB, hF⟩
    have hsσ : s ≤ σ ω := hσ1 ω s hsT' hgdv
    have hlive : ∀ v ≤ s, 0 ≤ v ∧ v ≤ T.toNNReal ∧ (v : WithTop ℝ≥0) ≤ (σ ω : WithTop ℝ≥0) := fun v hv =>
      ⟨zero_le, by rw [← NNReal.coe_le_coe, hsT]; exact (NNReal.coe_le_coe.2 hv).trans hsT',
        WithTop.coe_le_coe.2 (hv.trans hsσ)⟩
    have heq : ∀ v ≤ s, gs v ω = gp v ω := fun v hv => by
      obtain ⟨G, J, hB, -⟩ := hall' v hv
      obtain ⟨G', J', hB', -⟩ := hgsC v ω (hgdv v hv)
      exact huniq v ((NNReal.coe_le_coe.2 hv).trans hsT') _ (isHermitian_input S _) _ _ _ _ _ _ hB' hB
    refine ForcingGood.congr (X := fun u => pathX S z W gs l u ω) ?_ fun u hu => by simp only [pathX, heq u hu]
    set Ψs : ℝ≥0 → Matrix Λ Λ ℂ := fun u => ∑ r : Root Λ, pairRootDrift S u
      (shiftedResolvent (hermitianBM S W u ω) S u z (gs u ω))
      (secondRes l (shiftedResolvent (hermitianBM S W u ω) S u z (gs u ω))) r with hΨs
    set Xs : ℝ≥0 → Matrix Λ Λ ℂ := fun u => pathX S z W gs l u ω with hXs
    have hint : IntervalIntegrable (fun u : ℝ => Matrix.of.symm (Xs u.toNNReal * cplx S * Xs u.toNNReal +
        Ψs u.toNNReal)) volume 0 s := (hde s (hlive s le_rfl)).1
    have hdec : ∀ t ≤ s, Xs t = Xs 0 + (NX t ω - NX 0 ω) +
        Matrix.of (timeIntegral (fun u => Matrix.of.symm (Xs u * cplx S * Xs u + Ψs u)) 0 t) :=
      fun t ht => (hde t (hlive t ht)).2
    have hs1 : 0 < 1 - (s : ℝ) + z.im := by linarith
    refine forcingGood_of_path (NX := fun u => NX u ω) hint hdec hNc hM0 hη0 hη1 hCq.le hCpq (by linarith) hs1
      (fun sa hsa x y => hall s sa hsT' hsa x y) fun u hu x y => ?_
    rw [hΨs]
    beta_reduce
    rw [Matrix.sum_apply, heq u hu]
    exact (norm_sum_le _ _).trans (hdrift ω s hs u hu x y)
  · filter_upwards [hgood, hagree] with ω hω hag t htT x y
    refine sum_indicator_sq_le (sq_nonneg _) fun hl => ?_
    obtain ⟨h1, h2, h3⟩ := hag t hl
    have hgd := hω.2.2 t (WithTop.coe_le_coe.1 hl.2.2)
    obtain ⟨G, J, hB, hF⟩ := hgsC t ω hgd
    obtain ⟨hG, -, -, hU, -⟩ := hB.spec _ hη0 hc (Setup.len_pos _ hTb t) (hgd.1.2.trans hT1)
      (fun h0 => lt_of_le_of_lt hgd.1.2 (hTη h0))
    have h4 := hnoise _ hF hgd.1.2 hU x y
    simp only [h1, h2, h3, second_eq_bm]
    rw [hG] at h4
    exact h4

end QD.M6Repeated
