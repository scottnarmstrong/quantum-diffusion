module

public import QD.Lib.Walk
public import QD.Lib.NormNearOne
public import QD.Proofs.M6Repeated.Run
public import QD.Proofs.M6Repeated.Facts
public import QD.Proofs.M6Repeated.Pathwise

/-!
# Lemma 10.6: the forcing run on the stopped path of the paper's data (§10.2)

`uniq_path`: two solutions of the conditions of `pathSetup` at a time up to `T` coincide (`Setup.Base.unique`).
`run_bound`: `forcing_run` for the setup `pathSetup` and the good unknowns `pathGood` of `OkAt`, with the hypotheses of the run
from the point bounds (`PointBounds`) and the start.
-/

@[expose] public section

open MeasureTheory Set
open scoped Matrix ComplexConjugate NNReal ENNReal Matrix.Norms.L2Operator

namespace QD.M6Repeated

open QD.Lib.M6Path QD.Lib.NormNearOne

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **Uniqueness** of the solution of the conditions up to the final time. -/
lemma uniq_path {cd : Cond} (hcd0 : ∀ x j, 0 ≤ cd x j) (hdeg : ∀ x, cd.degree x ≤ 1 / 2) (hM : 0 < M) {z m : ℂ}
    (hm1 : ‖m‖ ≤ 1) (hη0 : 0 ≤ z.im) {T c C : ℝ} (hT1 : T ≤ 1) (hTη : z.im = 0 → T < 1) (hTb : 0 < 1 - T + z.im)
    (hc : 0 < c) (hsmall : 4 * C ^ 2 / c * (M : ℝ) ^ (-0.49 : ℝ) < 1) {t : ℝ} (htT : t ≤ T)
    {H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH' : H'.IsHermitian) {g g' : Λ → ℂ}
    {G G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {J J' : Matrix Λ Λ ℂ} (h : (pathSetup cd Λ M z m T c C).Base t H' g G J)
    (h' : (pathSetup cd Λ M z m T c C).Base t H' g' G' J') : g = g' := by
  have hMr : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hS0 : ∀ x y, 0 ≤ walkMatrix cd Λ x y := QD.Lib.Walk.walkMatrix_nonneg hcd0 hdeg
  have hS1 : ∀ x, ∑ y, walkMatrix cd Λ x y = 1 := QD.Lib.Walk.walkMatrix_row_sum
  have hSn : ‖cplx (walkMatrix cd Λ)‖ ≤ 1 := QD.Lib.Walk.norm_cplx_le_one_of_symm_stochastic _
    QD.Lib.Walk.walkMatrix_symm hS0 hS1
  have hε1 : (M : ℝ) ^ (-0.49 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hM) (by norm_num)
  have hb : 0 < 1 - t + z.im := by linarith
  have hlen : (pathSetup cd Λ M z m T c C).len t ^ 2 = (1 - t + z.im)⁻¹ := by
    rw [Setup.len_eq _ htT]
    exact height_sq hb
  have hm2 : ∀ g : Λ → ℂ, (∀ x, ‖g x - (pathSetup cd Λ M z m T c C).m‖ ≤ (pathSetup cd Λ M z m T c C).ε) →
      ‖g‖ ≤ 2 := norm_le_two hm1 hε1
  have hε0 : 0 ≤ (pathSetup cd Λ M z m T c C).ε := Real.rpow_nonneg hMr.le _
  exact Setup.Base.unique (pathSetup cd Λ M z m T c C) hM hSn hS0 hS1 hη0 hc hε0 hsmall hm2 (htT.trans hT1)
    (fun h0 => lt_of_le_of_lt htT (hTη h0)) hlen hb hH' h h'

/-- The good inputs of `pathGood` are closed and contain the start. -/
lemma good_path {cd : Cond} (hM : 0 < M) {z m : ℂ} (hm1 : ‖m‖ ≤ 1) (hη0 : 0 ≤ z.im) {T c C Cpr q CH Cpos Cmom Cop Cq H : ℝ}
    (hT0 : 0 ≤ T) (hT1 : T ≤ 1) (hTb : 0 < 1 - T + z.im) (hC : 0 < C) (hlenT : ∀ t ≤ T, heightLength (1 - t) z.im ≤ H)
    (hok0 : OkAt (walkMatrix cd Λ) Cpr q CH Cpos Cmom Cop z m 0 (0 : CubeDirection Λ M → ℝ) (fun _ => m))
    (hpb0 : PointBounds (walkMatrix cd Λ) Cpr q Cq C c z 0 (input (walkMatrix cd Λ) (0 : CubeDirection Λ M → ℝ))
      (fun _ => m)) :
    IsClosed ((pathSetup cd Λ M z m T c C).good (pathGood cd Λ M Cpr q CH Cpos Cmom Cop z m T)) ∧
      ((0 : ℝ), (0 : CubeDirection Λ M → ℝ)) ∈
        (pathSetup cd Λ M z m T c C).good (pathGood cd Λ M Cpr q CH Cpos Cmom Cop z m T) := by
  have hε1 : (M : ℝ) ^ (-0.49 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hM) (by norm_num)
  refine ⟨Setup.isClosed_good (pathSetup cd Λ M z m T c C) hTb hC.le H (fun t => hlenT _ (min_le_right t T))
    (norm_le_two hm1 hε1) _
    isClosed_closure, ⟨le_rfl, hT0⟩, fun _ => m, _, _, base_of_okAt hη0 hT1 hTb le_rfl hT0 hok0 hpb0⟩

/-- **The forcing run** for the data of the paper. -/
theorem run_bound (hCont : QD.M2Continuation.Stmt) (hMax : QD.M6MaximumClaim.Stmt) (hTr : QD.M6TraceClaim.Stmt)
    {cstar a b' : ℝ} (hcs : 0 < cstar) (hcs' : cstar ≤ 1 / 12) (ha : -2 < a) (hab : a ≤ b') (hb' : b' < 2) {n : ℕ}
    (hΛ : IsCubeOfSide Λ n) (cd : Cond) (hcd : ∀ x j, cstar ≤ cd x j) (hdeg : ∀ x, cd.degree x ≤ 1 / 2) (hM : 1 ≤ M)
    (l : Bool) {z m : ℂ} (hzre : z.re ∈ Icc a b') (hη0 : 0 ≤ z.im) (hη1 : z.im ≤ 1) (hm1 : ‖m‖ ≤ 1)
    {T H c C Cpr q CH Cpos Cmom Cop Cq : ℝ} (hT0 : 0 ≤ T) (hT1 : T ≤ 1) (hTb : 0 < 1 - T + z.im)
    (hTη : z.im = 0 → T < 1) (hlenT : ∀ t ≤ T, heightLength (1 - t) z.im ≤ H) {K : ℕ}
    (hKT : T ≤ (1 + z.im) * (1 - 4⁻¹ ^ K)) (hCpr : 1 ≤ Cpr) (hq : 1 ≤ q) (hc : 0 < c) (hC : 0 < C) (hCq : 0 < Cq)
    (hsmall : 4 * C ^ 2 / c * (M : ℝ) ^ (-0.49 : ℝ) < 1)
    (hpt : ∀ t, 0 ≤ t → t ≤ T → ∀ (v : CubeDirection Λ M → ℝ) g, OkAt (walkMatrix cd Λ) Cpr q CH Cpos Cmom Cop z m t v g →
      PointBounds (walkMatrix cd Λ) Cpr q Cq C c z t (input (walkMatrix cd Λ) v) g)
    (hok0 : OkAt (walkMatrix cd Λ) Cpr q CH Cpos Cmom Cop z m 0 (0 : CubeDirection Λ M → ℝ) (fun _ => m))
    {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W) (hW' : IsBrownianFamily P ℱ.rightCont W)
    (gp : ℝ≥0 → Ω → Λ → ℂ) (Live : ℝ≥0 → Ω → Prop)
    (hsol : ∀ ω s, Live s ω → (s : ℝ) ≤ T ∧ ∀ v ≤ s, OkAt (walkMatrix cd Λ) Cpr q CH Cpos Cmom Cop z m v
      (coords (Λ := Λ) W v ω) (gp v ω)) :
    P {ω | ¬ ∀ s, Live s ω → ForcingGood (cplx (walkMatrix cd Λ)) (fun u => pathX (walkMatrix cd Λ) z W gp l u ω) s
        fun x y => (4 * K * 2 ^ q * Cq * (M : ℝ) ^ (-0.52 : ℝ) +
          Cq * (Real.log 2 + 2 * Real.log (heightLength (1 - s) z.im)) / (M : ℝ) ^ 2) * prof z.im Cpr q x y s} ≤
      ENNReal.ofReal (K * Fintype.card Λ ^ 2 * (2 * Real.exp (-(((M : ℝ) ^ (0.48 : ℝ)) ^ 2) / 2))) := by
  have hM0 : 0 < M := hM
  have hcd0 : ∀ x j, 0 ≤ cd x j := fun x j => hcs.le.trans (hcd x j)
  have hCpq : 0 < Cpr * q := mul_pos (by linarith) (by linarith)
  have hTlt : T < 1 + z.im := by linarith
  obtain ⟨hclosed, hstart⟩ := good_path (Cq := Cq) hM0 hm1 hη0 hT0 hT1 hTb hC hlenT hok0 (hpt 0 le_rfl hT0 0 _ hok0)
  refine forcing_run hCont hMax hTr hcs hcs' ha hab hb' hΛ cd hcd hdeg hM l _ rfl hzre hη0 hη1 hT0 hT1 hTlt hTη hc hKT
    hCpr hq hCq hclosed hstart (fun p hp hpT hU x y => ?_)
    (fun t htT H' hH' g g' G G' J J' h h' => uniq_path hcd0 hdeg hM0 hm1 hη0 hT1 hTη hTb hc hsmall htT hH' h h')
    hW hW' gp Live (fun ω s hs => ⟨(hsol ω s hs).1, fun v hv => ?_⟩) (fun ω s hs v hv x y => ?_)
  · exact noise_on_goodUnknowns l hM0 hCpq hCq hTlt
      (fun t v g ht hk x y => ((hpt t ht.1 ht.2 v g hk).2 l x y).1) hp hU x y
  · have hvT : (v : ℝ) ≤ T := (NNReal.coe_le_coe.2 hv).trans (hsol ω s hs).1
    have hk := (hsol ω s hs).2 v hv
    exact ⟨_, _, base_of_okAt hη0 hT1 hTb v.coe_nonneg hvT hk (hpt v v.coe_nonneg hvT _ _ hk)⟩
  · have hvT : (v : ℝ) ≤ T := (NNReal.coe_le_coe.2 hv).trans (hsol ω s hs).1
    exact ((hpt v v.coe_nonneg hvT _ _ ((hsol ω s hs).2 v hv)).2 l x y).2

end QD.M6Repeated
