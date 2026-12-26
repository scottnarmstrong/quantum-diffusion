module

public import QD.Proofs.M11Inputs.Noise
public import QD.Lib.WalkMeasurable
public import QD.Defs.M11.Inputs

/-!
# The law at time one is that of (H) given `c`

proof of Lemma 16.4: "The variance factors give the conditional law" and "the independence of the driving motions from
`c`".
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ComplexConjugate

namespace QD.M11Inputs

variable {M : ℕ}

/-- The lattice matrix of the Gaussian values `w`. -/
noncomputable def noiseMatrix (c : Cond) (w : LatticeDirection M → ℝ) : Mat M :=
  latticeBM c (fun ι (_ : ℝ≥0) (_ : Unit) => w ι) 0 ()

lemma rot_site (g : (Site × Fin M) × (Site × Fin M) → ℝ) (x : Site) (o : Fin M) :
    rot g (.inl (x, o)) = g ((x, o), (x, o)) := by
  simp [rot, dirEntry, entryPos]

lemma rot_off (g : (Site × Fin M) × (Site × Fin M) → ℝ) (x : Site) {o o' : Fin M} (h : o < o') (r : Bool) :
    rot g (.inr (.inl (⟨(x, o, o'), h⟩, r))) =
      (g ((x, o), (x, o')) + (if r then -1 else 1) * g ((x, o'), (x, o))) / √2 := by
  have hne : (x, o) ≠ (x, o') := fun e => h.ne (congrArg Prod.snd e)
  simp only [rot, dirEntry, entryPos, Prod.swap_prod_mk]
  exact ite_eq_right hne

lemma rot_bond (g : (Site × Fin M) × (Site × Fin M) → ℝ) (x : Site) (j : Fin 3) (o o' : Fin M) (r : Bool) :
    rot g (.inr (.inr ((x, j), o, o', r))) =
      (g ((x, o), (x + coordVec j, o')) + (if r then -1 else 1) * g ((x + coordVec j, o'), (x, o))) / √2 := by
  have hne : (x, o) ≠ (x + coordVec j, o') := fun e => ne_add_coordVec x j (congrArg Prod.fst e)
  simp only [rot, dirEntry, entryPos, Prod.swap_prod_mk]
  exact ite_eq_right hne

lemma hamOfNoise_conj (c : Cond) (g : (Site × Fin M) × (Site × Fin M) → ℝ) (a b : Site × Fin M) :
    conj (hamOfNoise M c g b a) = hamOfNoise M c g a b := by
  have h : entrySd M c b a = entrySd M c a b := by
    rw [entrySd, entrySd, QD.ModelExamples.walk_symm]
  simp only [hamOfNoise, h, map_mul, Complex.conj_ofReal, map_add, Complex.conj_I]
  push_cast
  ring

/-- An entry above the diagonal: the two rotated coordinates give the entry of `hamOfNoise`. -/
lemma entry_of_rot (c : Cond) (g : (Site × Fin M) × (Site × Fin M) → ℝ) (a b : Site × Fin M) :
    ((√(walk c a.1 b.1 / (2 * M)) : ℝ) : ℂ) *
        ((((g (a, b) + 1 * g (b, a)) / √2 : ℝ) : ℂ) + Complex.I * (((g (a, b) + -1 * g (b, a)) / √2 : ℝ) : ℂ)) =
      hamOfNoise M c g a b := by
  have hs : √(walk c a.1 b.1 / (2 * M)) = entrySd M c a b / √2 := by
    rw [entrySd, ← Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 2), div_div, mul_comm (M : ℝ)]
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2' : (√2 : ℝ) ≠ 0 := by positivity
  have key : ∀ s t : ℝ, s / √2 * (t / √2) = s / 2 * t := fun s t => by
    rw [div_mul_div_comm, ← sq, h2]
    ring
  rw [hs]
  refine Complex.ext ?_ ?_
  · rw [re_hamOfNoise_apply]
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero, add_zero, zero_add]
    rw [key]
    ring
  · rw [im_hamOfNoise_apply]
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, mul_zero, add_zero, zero_add]
    rw [key]
    ring

/-- The identity of the two constructions of the matrix: `latticeBM` of the rotated noise is `hamOfNoise`. -/
lemma noiseMatrix_rot (c : Cond) (g : (Site × Fin M) × (Site × Fin M) → ℝ) :
    noiseMatrix c (rot g) = hamOfNoise M c g := by
  funext a b
  obtain ⟨x, o⟩ := a
  obtain ⟨y, o'⟩ := b
  unfold noiseMatrix latticeBM
  simp only
  by_cases hxy : x = y
  · subst hxy
    rw [ite_eq_left rfl]
    by_cases ho : o = o'
    · subst ho
      rw [ite_eq_left rfl, rot_site]
      refine Complex.ext ?_ ?_
      · rw [re_hamOfNoise_apply, Complex.ofReal_re, entrySd]
        ring
      · rw [im_hamOfNoise_apply, Complex.ofReal_im, sub_self, mul_zero]
    rw [ite_eq_right ho]
    by_cases hlt : o < o'
    · rw [dite_eq_left hlt, rot_off g x hlt, rot_off g x hlt]
      exact entry_of_rot c g (x, o) (x, o')
    have hgt : o' < o := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm ho)
    rw [dite_eq_right hlt, dite_eq_left hgt, rot_off g x hgt, rot_off g x hgt, ← hamOfNoise_conj]
    exact congrArg conj (entry_of_rot c g (x, o') (x, o))
  · rw [ite_eq_right hxy]
    have hup : ∀ j : Fin 3, (if y = x + coordVec j then
          ((√(walk c x y / (2 * M)) : ℝ) : ℂ) * ((rot g (.inr (.inr ((x, j), o, o', false))) : ℂ) +
            Complex.I * (rot g (.inr (.inr ((x, j), o, o', true))) : ℂ))
        else 0) = if y = x + coordVec j then hamOfNoise M c g (x, o) (y, o') else 0 := fun j => by
      split_ifs with h
      · subst h
        rw [rot_bond, rot_bond]
        exact entry_of_rot c g (x, o) (x + coordVec j, o')
      · rfl
    have hdown : ∀ j : Fin 3, (if x = y + coordVec j then
          conj (((√(walk c y x / (2 * M)) : ℝ) : ℂ) * ((rot g (.inr (.inr ((y, j), o', o, false))) : ℂ) +
            Complex.I * (rot g (.inr (.inr ((y, j), o', o, true))) : ℂ)))
        else 0) = if x = y + coordVec j then hamOfNoise M c g (x, o) (y, o') else 0 := fun j => by
      split_ifs with h
      · subst h
        rw [rot_bond, rot_bond, ← hamOfNoise_conj]
        exact congrArg conj (entry_of_rot c g (y, o') (y + coordVec j, o))
      · rfl
    simp only [hup, hdown]
    by_cases h1 : ∃ j, y = x + coordVec j
    · obtain ⟨k, hk⟩ := h1
      rw [Finset.sum_eq_single k]
      · have : x ≠ y + coordVec k := fun h => ne_add_coordVec_add x k k (by rw [← hk]; exact h)
        rw [ite_eq_left hk, ite_eq_right this, add_zero]
      · intro j _ hj
        have e1 : y ≠ x + coordVec j := fun h =>
          hj (coordVec_eq_iff.1 (add_left_cancel (h.symm.trans hk)))
        have e2 : x ≠ y + coordVec j := fun h => ne_add_coordVec_add x k j (by rw [← hk]; exact h)
        rw [ite_eq_right e1, ite_eq_right e2, add_zero]
      · exact fun h => (h (Finset.mem_univ _)).elim
    by_cases h2 : ∃ j, x = y + coordVec j
    · obtain ⟨k, hk⟩ := h2
      rw [Finset.sum_eq_single k]
      · rw [ite_eq_right (fun h => h1 ⟨k, h⟩), ite_eq_left hk, zero_add]
      · intro j _ hj
        have e2 : x ≠ y + coordVec j := fun h =>
          hj (coordVec_eq_iff.1 (add_left_cancel (h.symm.trans hk)))
        rw [ite_eq_right (fun h => h1 ⟨j, h⟩), ite_eq_right e2, add_zero]
      · exact fun h => (h (Finset.mem_univ _)).elim
    have hw : walk c x y = 0 := by
      rw [walk, ite_eq_right hxy, Cond.bond]
      exact Finset.sum_eq_zero fun j _ => by
        rw [ite_eq_right (fun h => h1 ⟨j, h⟩), ite_eq_right (fun h => h2 ⟨j, h⟩), add_zero]
    have h0 : hamOfNoise M c g (x, o) (y, o') = 0 := by
      simp [hamOfNoise, entrySd, hw]
    rw [h0]
    simp

lemma measurable_noiseMatrix :
    Measurable fun p : Cond × (LatticeDirection M → ℝ) => noiseMatrix p.1 p.2 := by
  refine Measurable.of_eval fun a => Measurable.of_eval fun b => ?_
  have hw : ∀ x y : Site, Measurable fun p : Cond × (LatticeDirection M → ℝ) => walk p.1 x y := fun x y =>
    (QD.Lib.WalkMeasurable.measurable_walk x y).comp measurable_fst
  have hs : ∀ (x y : Site) (d : ℝ), Measurable fun p : Cond × (LatticeDirection M → ℝ) =>
      ((√(walk p.1 x y / d) : ℝ) : ℂ) := fun x y d =>
    Complex.measurable_ofReal.comp ((hw x y).div_const d).sqrt
  have hv : ∀ ι, Measurable fun p : Cond × (LatticeDirection M → ℝ) => ((p.2 ι : ℝ) : ℂ) := fun ι =>
    Complex.measurable_ofReal.comp ((measurable_pi_apply ι).comp measurable_snd)
  have hz : ∀ ι κ, Measurable fun p : Cond × (LatticeDirection M → ℝ) =>
      ((p.2 ι : ℝ) : ℂ) + Complex.I * ((p.2 κ : ℝ) : ℂ) := fun ι κ => (hv ι).add (measurable_const.mul (hv κ))
  have hconj : Measurable fun z : ℂ => conj z := Complex.continuous_conj.measurable
  unfold noiseMatrix latticeBM
  by_cases h1 : a.1 = b.1
  · simp only [ite_eq_left h1]
    by_cases h2 : a.2 = b.2
    · simp only [ite_eq_left h2]
      exact Complex.measurable_ofReal.comp
        (((hw _ _).div_const _).sqrt.mul ((measurable_pi_apply _).comp measurable_snd))
    simp only [ite_eq_right h2]
    by_cases h3 : a.2 < b.2
    · simp only [dite_eq_left h3]
      exact (hs _ _ _).mul (hz _ _)
    by_cases h4 : b.2 < a.2
    · simp only [dite_eq_right h3, dite_eq_left h4]
      exact hconj.comp ((hs _ _ _).mul (hz _ _))
    simp only [dite_eq_right h3, dite_eq_right h4]
    exact measurable_const
  simp only [ite_eq_right h1]
  refine Finset.measurable_sum _ fun j _ => Measurable.add ?_ ?_
  · exact Measurable.ite (MeasurableSet.const _) ((hs _ _ _).mul (hz _ _)) measurable_const
  · exact Measurable.ite (MeasurableSet.const _) (hconj.comp ((hs _ _ _).mul (hz _ _))) measurable_const

lemma measurable_noiseMatrix_right (c : Cond) : Measurable (noiseMatrix (M := M) c) :=
  Measurable.of_uncurry_left (f := noiseMatrix (M := M)) measurable_noiseMatrix

/-- The law (H) is the law of the lattice matrix of independent standard Gaussians. -/
lemma hamLaw_eq_map_noiseMatrix (hEx : QD.ExistHamLaw.Stmt) (hM : 1 ≤ M) (c : Cond) :
    hamLaw M c = (Measure.infinitePi fun _ : LatticeDirection M => gaussianReal 0 1).map (noiseMatrix c) := by
  have hrot : (Measure.infinitePi fun _ : (Site × Fin M) × (Site × Fin M) => gaussianReal 0 1).map rot =
      Measure.infinitePi fun _ : LatticeDirection M => gaussianReal 0 1 := by
    rw [← map_coords hEx hM, hamLaw, Measure.map_map measurable_coords (QD.ModelExamples.measurable_hamOfNoise M _)]
    exact congrArg (fun f => Measure.map f _) (funext fun g => (coords_hamOfNoise hM g).symm)
  rw [← hrot, Measure.map_map (measurable_noiseMatrix_right c) measurable_rot, hamLaw]
  exact congrArg (fun f => Measure.map f _) (funext fun g => (noiseMatrix_rot c g).symm)

/-- **The inputs at time `s`** have the law `inputLaw μ`: the motions are independent of `c`. -/
lemma map_field_noise {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} {c : Ω → Cond} {μ : Measure Cond} (hW : IsBrownianFamily P ℱ W)
    (hc : Measurable[ℱ 0] c) (hμ : P.map c = μ) {s : ℝ≥0} (hs : 0 < s) :
    P.map (fun ω => ((c ω, fun ι => W ι s ω / √(s : ℝ)) : Input M)) = inputLaw μ := by
  obtain ⟨hP, hB, hi, hm, hinc⟩ := hW
  have hcm : Measurable c := hc.mono (ℱ.le 0) le_rfl
  have hWm : ∀ ι t, Measurable (W ι t) := fun ι t => (hm ι t).mono (ℱ.le t) le_rfl
  let G : Ω → LatticeDirection M → ℝ := fun ω ι => (W ι (0 + s) ω - W ι 0 ω) / √(s : ℝ)
  have hGm : Measurable G := Measurable.of_eval fun ι => ((hWm ι _).sub (hWm ι _)).div_const _
  have h0 : ∀ᵐ ω ∂P, ∀ ι, W ι 0 ω = 0 := by
    refine ae_all_iff.2 fun ι => ?_
    have hlaw := ((hB ι).toIsPreBrownianReal.hasLaw_eval 0).map_eq
    rw [gaussianReal_zero_var] at hlaw
    have : ∀ᵐ x ∂P.map (W ι 0), x = 0 := by
      rw [hlaw, ae_dirac_eq]
      rfl
    exact ae_of_ae_map (hWm ι 0).aemeasurable this
  have hae : (fun ω => fun ι => W ι s ω / √(s : ℝ)) =ᵐ[P] G := by
    filter_upwards [h0] with ω hω
    funext ι
    simp only [G, zero_add, hω ι, sub_zero]
  have hind : IndepFun c G P := by
    refine IndepFun.symm ?_
    rw [IndepFun_iff_Indep]
    refine indep_of_indep_of_le (hinc 0) ?_ hc.comap_le
    have hφ : Measurable fun (p : LatticeDirection M → ℝ≥0 → ℝ) (ι : LatticeDirection M) => p ι s / √(s : ℝ) :=
      Measurable.of_eval fun ι => ((measurable_pi_apply s).comp (measurable_pi_apply ι)).div_const _
    have e : G = (fun (p : LatticeDirection M → ℝ≥0 → ℝ) ι => p ι s / √(s : ℝ)) ∘
        fun ω ι u => W ι (0 + u) ω - W ι 0 ω := rfl
    rw [e, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hφ.comap_le
  have hlawW : P.map (fun ω => fun ι => W ι s ω / √(s : ℝ)) =
      Measure.infinitePi fun _ : LatticeDirection M => gaussianReal 0 1 := by
    have hsm : ∀ ι : LatticeDirection M, Measurable fun ω => W ι s ω / √(s : ℝ) := fun ι => (hWm ι s).div_const _
    have hi' : iIndepFun (fun (ι : LatticeDirection M) ω => W ι s ω / √(s : ℝ)) P :=
      hi.comp (fun _ (f : ℝ≥0 → ℝ) => f s / √(s : ℝ)) fun _ => (measurable_pi_apply s).div_const _
    refine ((iIndepFun_iff_map_fun_eq_infinitePi_map hsm).1 hi').trans
      (congrArg Measure.infinitePi (funext fun ι => ?_))
    have hlaw := ((hB ι).toIsPreBrownianReal.hasLaw_eval s).map_eq
    have e : (fun ω => W ι s ω / √(s : ℝ)) = (fun y => y / √(s : ℝ)) ∘ W ι s := rfl
    rw [e, ← Measure.map_map (show Measurable fun y : ℝ => y / √(s : ℝ) by fun_prop) (hWm ι s), hlaw,
      gaussianReal_map_div_const, zero_div]
    congr 1
    refine NNReal.eq ?_
    rw [NNReal.coe_div, NNReal.coe_one]
    change (s : ℝ) / √(s : ℝ) ^ 2 = 1
    rw [Real.sq_sqrt s.coe_nonneg, div_self (NNReal.coe_ne_zero.2 hs.ne')]
  have hpair : (fun ω => ((c ω, fun ι => W ι s ω / √(s : ℝ)) : Input M)) =ᵐ[P] fun ω => (c ω, G ω) := by
    filter_upwards [hae] with ω hω
    rw [hω]
  rw [Measure.map_congr hpair,
    (indepFun_iff_map_prod_eq_prod_map_map hcm.aemeasurable hGm.aemeasurable).1 hind, hμ,
    ← Measure.map_congr hae, hlawW]
  rfl

/-- **The law at time one** is that of (H) given `c`. -/
lemma isConditionalHamiltonian_latticeBM (hEx : QD.ExistHamLaw.Stmt) (hM : 1 ≤ M) {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} {c : Ω → Cond}
    {μ : Measure Cond} [IsProbabilityMeasure μ] (hW : IsBrownianFamily P ℱ W) (hc : Measurable[ℱ 0] c)
    (hμ : P.map c = μ) : IsConditionalHamiltonian M P c (fun ω => latticeBM (c ω) W 1 ω) := by
  have hcm : Measurable c := hc.mono (ℱ.le 0) le_rfl
  have hWm : ∀ ι t, Measurable (W ι t) := fun ι t => (hW.2.2.2.1 ι t).mono (ℱ.le t) le_rfl
  let X : Ω → Input M := fun ω => (c ω, fun ι => W ι 1 ω / √((1 : ℝ≥0) : ℝ))
  have hXm : Measurable X := hcm.prodMk (Measurable.of_eval fun ι => (hWm ι 1).div_const _)
  have hlaw : P.map X = inputLaw μ := map_field_noise hW hc hμ one_pos
  have hH : (fun ω => latticeBM (c ω) W 1 ω) = (fun p : Input M => noiseMatrix p.1 p.2) ∘ X := by
    funext ω
    have e : (X ω).2 = fun ι => W ι 1 ω := by
      funext ι
      simp [X]
    change _ = noiseMatrix (c ω) (X ω).2
    rw [e]
    rfl
  refine ⟨hcm, hH ▸ measurable_noiseMatrix.comp hXm, fun A B hA hB => ?_⟩
  have hS : MeasurableSet (A ×ˢ Set.univ ∩ (fun p : Input M => noiseMatrix p.1 p.2) ⁻¹' B) :=
    (hA.prod MeasurableSet.univ).inter (measurable_noiseMatrix hB)
  have e : c ⁻¹' A ∩ (fun ω => latticeBM (c ω) W 1 ω) ⁻¹' B =
      X ⁻¹' (A ×ˢ Set.univ ∩ (fun p : Input M => noiseMatrix p.1 p.2) ⁻¹' B) := by
    rw [hH]
    ext ω
    simp [X]
  rw [e, ← Measure.map_apply hXm hS, hlaw, hμ, inputLaw, Measure.prod_apply hS, ← lintegral_indicator hA]
  refine lintegral_congr fun c' => ?_
  by_cases h : c' ∈ A
  · rw [Set.indicator_of_mem h, hamLaw_eq_map_noiseMatrix hEx hM, Measure.map_apply (measurable_noiseMatrix_right c') hB]
    congr 1
    ext w
    simp [h]
  · rw [Set.indicator_of_notMem h]
    refine measure_mono_null (fun w hw => ?_) measure_empty
    exact (h hw.1.1).elim

end QD.M11Inputs
