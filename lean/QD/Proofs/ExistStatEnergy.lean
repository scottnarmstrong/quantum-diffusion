module

public import QD.Statements.Exist.ExistStatEnergy
public import QD.Statements.M11.M11Inputs
public import QD.Statements.M1.Stability
public import QD.Statements.M11.EllipticClaim
public import QD.Lib.AdmissibleLength
public import QD.Lib.CubeBox
public import QD.Proofs.ExistStatEnergy.Kernel

/-!
# `B_J` acts on square integrable stationary fields (§16.3, proof of Proposition 16.1)

`QD.ExistStatEnergy.proof`, from Lemma 16.4, Proposition 5.1 and `EllipticClaim`. On the samples satisfying (C3), which have
full
measure, the rows of `B_J` have range `J^{101}` and bounded entries (`EllipticClaim`), and the upper solutions on the auxiliary
cubes are unique (Proposition 5.1), so the entries are measurable (`QD.Proofs.ExistStatEnergy.Kernel`). The translations
preserve
the law of the inputs (Lemma 16.4). Hence each row of `B_J F` is a finite sum of bounded entries times square integrable
fields.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix

namespace QD.ExistStatEnergy

variable {M : ℕ}

lemma measurable_inputShift (z : Site) : Measurable (inputShift z : Input M → Input M) := by
  refine Measurable.prodMk ?_ (Measurable.of_eval fun ι => ?_)
  · exact (show Measurable (translate z) from Measurable.of_eval fun x => measurable_pi_apply (x + z)).comp measurable_fst
  · exact (measurable_pi_apply (LatticeDirection.shift z ι)).comp measurable_snd

/-- On the inputs satisfying (C3), the matrix entries of `B_J` are measurable. -/
lemma aemeasurable_statKernel (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc12 : cstar ≤ 1 / 12)
    (hM : 0 < M) {E J : ℝ} (hJ : 1 ≤ J) {sol : UpperSolMap M}
    (hsol : IsUpperSolutionChoice (timeOf J) (auxParam E J) sol) {P : Measure (Input M)} {G : Set (Input M)}
    (hGm : MeasurableSet G) (hG : ∀ ω ∈ G, (∀ x i, cstar ≤ ω.1 x i) ∧ ∀ x, ω.1.degree x ≤ 1 / 2)
    (hGae : ∀ᵐ ω ∂P, ω ∈ G) (x : Site) (u : Option (Fin 3)) (y : Site) (v : Option (Fin 3)) :
    AEMeasurable (fun ω => statKernel sol E J ω x u y v) P := by
  have hJ0 : 0 < J := lt_of_lt_of_le one_pos hJ
  have hs0 : 0 ≤ timeOf J := sub_nonneg.2 (Real.rpow_le_one_of_one_le_of_nonpos hJ (by norm_num))
  have hs1 : timeOf J ≤ 1 := sub_le_self _ (Real.rpow_nonneg hJ0.le _)
  have hz : 0 < (auxParam E J).im := by
    have e : (auxParam E J).im = J ^ (-10 : ℝ) := by
      rw [auxParam, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add]
    rw [e]
    exact Real.rpow_pos_of_pos hJ0 _
  have hω : Measurable fun a : G => (a : Input M) := measurable_subtype_coe
  have haux : ∀ (p : Fin 3 → ℝ) (x y : auxCube J p),
      Measurable fun a : G => auxRemainder sol E J (a : Input M) (auxCube J p) x y := by
    intro p x y
    have hbox : IsBox (auxCube J p) := QD.Lib.CubeBox.isBox_of_isCubeOfSide (n := ⌈J ^ (100 : ℝ)⌉₊) ⟨_, rfl⟩
      (Nat.one_le_ceil_iff.2 (Real.rpow_pos_of_pos hJ0 _))
    have hex : ∀ a : G, ∃! g, IsUpperSolution
        (cubeInputOf (a : Input M).1 (a : Input M).2 (auxCube J p) (timeOf J))
        (walkMatrix (a : Input M).1 (auxCube J p)) (timeOf J) (auxParam E J) g := fun a =>
      (hstab cstar hc0 hc12 _ hbox _ (hG _ a.2).1 (hG _ a.2).2 M hM _ (isHermitian_cubeInput _ _ _) _ hs0 hs1).1 _ hz
    have hs : ∀ a : G, IsUpperSolution (cubeInputOf (a : Input M).1 (a : Input M).2 (auxCube J p) (timeOf J))
        (walkMatrix (a : Input M).1 (auxCube J p)) (timeOf J) (auxParam E J)
        (sol (a : Input M).1 (auxCube J p) (cubeInputOf (a : Input M).1 (a : Input M).2 (auxCube J p) (timeOf J))) :=
      fun a => hsol _ _ _ (hex a).exists
    exact measurable_auxRemainder hω _ hs (fun a g' hg' => (hex a).unique hg' (hs a)) x y
  have h := aemeasurable_restrict_of_measurable_subtype (μ := P) hGm
    (f := fun ω => statKernel sol E J ω x u y v) (measurable_statKernel hω haux x u y v)
  rwa [Measure.restrict_eq_self_of_ae_mem hGae] at h

/-- `QD.ExistStatEnergy.Stmt` from Lemma 16.4, Proposition 5.1 and `EllipticClaim`. -/
theorem proof : QD.M11Inputs.Stmt → QD.Stability.Stmt → QD.EllipticClaim.Stmt → QD.ExistStatEnergy.Stmt := by
  intro hIn hstab hEll cstar hc0 hc12 a b ha hab hb
  obtain ⟨Cpr₀, Cbulk₀, h1⟩ := hEll cstar hc0 hc12 a b ha hab hb
  obtain ⟨ν₀max, γ₂max, hν, hγ, Cemp₀, qStar₀, m₀, h2⟩ := h1 Cpr₀ Cbulk₀ le_rfl le_rfl
  refine ⟨ν₀max, γ₂max, hν, hγ, Cemp₀, qStar₀, m₀, fun p hp h3 h4 h5 h6 h7 h8 Cemp h9 h10 h11 h12 => ?_⟩
  intro B Rdep
  obtain ⟨CG₀, h13⟩ := h2 p hp h3 h4 h5 h6 h7 h8 Cemp h9 h10 h11 h12
  obtain ⟨C, M₀, h14⟩ := h13 CG₀ le_rfl
  refine ⟨max M₀ 1, fun μ hμ M hM E hE j => ?_⟩
  intro J P sol hsol F hF
  have hM0 : 0 < M := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hM)
  have hJ : 1 ≤ J := QD.Lib.AdmissibleLength.one_le_lengthJ hp M j
  have hell := (h14 M ((le_max_left _ _).trans hM) E hE j).1 sol hsol
  have hshift := (hIn μ cstar Rdep hμ M hM0).2.1
  obtain ⟨hPμ, -, -, -, -, -, hC3⟩ := hμ
  have hmp : ∀ z : Site, MeasurePreserving (inputShift z) P P := fun z => ⟨measurable_inputShift z, hshift z⟩
  -- the samples satisfying (C3)
  let G : Set (Input M) := {ω | (∀ x i, cstar ≤ ω.1 x i) ∧ ∀ x, ω.1.degree x ≤ 1 / 2}
  have hc : ∀ (x : Site) (i : Fin 3), Measurable fun ω : Input M => ω.1 x i := fun x i =>
    (measurable_pi_apply i).comp ((measurable_pi_apply x).comp measurable_fst)
  have hGm : MeasurableSet G := by
    have e : G = (⋂ x, ⋂ i, {ω : Input M | cstar ≤ ω.1 x i}) ∩ ⋂ x, {ω : Input M | ω.1.degree x ≤ 1 / 2} := by
      ext ω
      simp only [G, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [e]
    refine (MeasurableSet.iInter fun x => MeasurableSet.iInter fun i =>
      measurableSet_le measurable_const (hc x i)).inter (MeasurableSet.iInter fun x => ?_)
    refine measurableSet_le ?_ measurable_const
    unfold Cond.degree
    exact Finset.measurable_sum _ fun i _ => (hc _ _).add (hc _ _)
  have hGae : ∀ᵐ ω ∂P, ω ∈ G := Measure.quasiMeasurePreserving_fst.ae hC3
  -- the rows: finite range and bounded entries
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌈J ^ (101 : ℝ)⌉₊ := ⟨_, rfl⟩
  let N : Finset Site := Fintype.piFinset fun _ => Finset.Icc (-(n : ℤ)) n
  have hfar : ∀ ω ∈ G, ∀ (u : Option (Fin 3)) (y : Site) (v : Option (Fin 3)), y ∉ N →
      statKernel sol E J ω 0 u y v = 0 := by
    intro ω hω u y v hy
    refine (hell ω hω.1 hω.2).2.2.2.1 0 u y v ?_
    by_contra hle
    push Not at hle
    have h1 : supDist 0 y ≤ n := by
      rw [hn]
      exact_mod_cast hle.trans (Nat.le_ceil _)
    refine hy (Fintype.mem_piFinset.2 fun i => ?_)
    have h2 : ((0 : Site) i - y i).natAbs ≤ n :=
      (Finset.le_sup (f := fun i => ((0 : Site) i - y i).natAbs) (Finset.mem_univ i)).trans h1
    rw [Pi.zero_apply] at h2
    rw [Finset.mem_Icc]
    omega
  have hbdd : ∀ (u : Option (Fin 3)) (y : Site) (v : Option (Fin 3)),
      ∃ K : ℝ, ∀ ω ∈ G, ‖statKernel sol E J ω 0 u y v‖ ≤ K := by
    intro u y v
    have hFS : ∀ q : EdgeScalarField Site, (∀ x, x ≠ 0 → x ≠ y → q x = 0) →
        (Function.support fun x => ∑ c, q x c ^ 2).Finite := by
      intro q hq
      refine (Set.toFinite ({0, y} : Set Site)).subset fun x hx => ?_
      by_contra hxy
      rw [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hxy
      exact hx (by simp [hq x hxy.1 hxy.2])
    have hp : (Function.support fun x => ∑ c, (unitField 0 u + unitField y v) x c ^ 2).Finite :=
      hFS _ fun x h0 hy => by
        funext c
        simp [unitField, h0, hy]
    have hm : (Function.support fun x => ∑ c, (unitField 0 u - unitField y v) x c ^ 2).Finite :=
      hFS _ fun x h0 hy => by
        funext c
        simp [unitField, h0, hy]
    let f : EdgeScalarField Site → ℝ := fun q => √(∑ᶠ x : Site, ∑ c, q x c ^ 2)
    refine ⟨(2 * f (unitField 0 u + unitField y v) ^ 2 + 2 * f (unitField 0 u - unitField y v) ^ 2) / 4,
      fun ω hω => ?_⟩
    have hq := (hell ω hω.1 hω.2).2.1
    have h0 : ∀ q : EdgeScalarField Site, 0 ≤ cstar / 2 * f q ^ 2 := fun q =>
      mul_nonneg (by linarith) (sq_nonneg _)
    have hp1 := (h0 _).trans (hq _ hp).1
    have hm1 := (h0 _).trans (hq _ hm).1
    have hp2 := (hq _ hp).2
    have hm2 := (hq _ hm).2
    rw [Real.norm_eq_abs, statKernel, statFormB, polarize, abs_le]
    constructor <;> linarith
  -- the rows of `B_J F`
  have hB : ∀ u, MemLp (fun ω => statApply sol E J F ω u) 2 P := by
    intro u
    have hsum : MemLp (fun ω => ∑ y ∈ N, ∑ v, statKernel sol E J ω 0 u y v * F (inputShift y ω) v) 2 P := by
      refine memLp_finsetSum _ fun y _ => memLp_finsetSum _ fun v _ => ?_
      obtain ⟨K, hK⟩ := hbdd u y v
      have hFy : MemLp (fun ω => F (inputShift y ω) v) 2 P := (hF v).comp_measurePreserving (hmp y)
      have hKm := aemeasurable_statKernel hstab hc0 hc12 hM0 hJ hsol hGm (fun _ h => h) hGae 0 u y v
      refine MemLp.of_le_mul (c := K) hFy (hKm.aestronglyMeasurable.mul hFy.aestronglyMeasurable) ?_
      filter_upwards [hGae] with ω hω
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hK ω hω) (norm_nonneg _)
    refine hsum.ae_eq ?_
    filter_upwards [hGae] with ω hω
    refine (finsum_eq_sum_of_support_subset _ fun y hy => ?_).symm
    by_contra hyN
    exact hy (Finset.sum_eq_zero fun v _ => by rw [hfar ω hω u y v hyN, zero_mul])
  exact ⟨hB, integrable_finsetSum _ fun u _ => (hF u).integrable_mul (hB u)⟩

end QD.ExistStatEnergy
