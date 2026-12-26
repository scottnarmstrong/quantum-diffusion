module

public import QD.Defs.Model.Examples
public import QD.Defs.M11.Inputs
public import QD.Lib.WalkMeasurable
public import QD.Lib.CubeLaw
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProductMeasure

/-!
# Library: the lattice matrix of independent standard Gaussians has the law (H)

§15 ("We realize `H` at time one by taking independent standard real Brownian motions for the
independent real coordinates in (H), multiplied by the corresponding standard deviations") and the proof of Lemma 16.4. The
coordinates
`w` of the lattice directions are obtained from the noise of `hamLaw` by a rotation in each entry, and the rotated noise is again a
family of independent standard Gaussians (orthonormal coefficient vectors). The declarations up to `map_field_noise` are moved
unchanged from the proof of Lemma 16.4; `map_rot` and `hamLaw_eq_map_noise` are the general forms without its input
`ExistHamLaw`, shared with Proposition 1.1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ComplexConjugate

namespace QD.Lib.LatticeNoise

variable {M : ℕ}

/-- The entries of the matrix which carry a direction: diagonal, strictly upper in a site block, bond block. -/
abbrev Entry (M : ℕ) : Type :=
  (Site × Fin M) ⊕ {p : Site × Fin M × Fin M // p.2.1 < p.2.2} ⊕ ((Site × Fin 3) × Fin M × Fin M)

/-- The ordered pair of indices of an entry. -/
def entryPos : Entry M → (Site × Fin M) × (Site × Fin M)
  | .inl a => (a, a)
  | .inr (.inl p) => ((p.1.1, p.1.2.1), (p.1.1, p.1.2.2))
  | .inr (.inr (b, o, o')) => ((b.1, o), (b.1 + coordVec b.2, o'))

/-- The entry of a direction, and whether it is the imaginary part. -/
def dirEntry : LatticeDirection M → Entry M × Bool
  | .inl a => (.inl a, false)
  | .inr (.inl (p, r)) => (.inr (.inl p), r)
  | .inr (.inr (b, o, o', r)) => (.inr (.inr (b, o, o')), r)

lemma dirEntry_injective : Function.Injective (dirEntry (M := M)) := by
  rintro (a | ⟨p, r⟩ | ⟨b, o, o', r⟩) (a' | ⟨p', r'⟩ | ⟨b', c, c', r'⟩) h <;>
    simp only [dirEntry, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, false_and] at h
  · rw [h.1]
  · rw [h.1, h.2]
  · obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := h
    rfl

lemma coordVec_eq_iff {i j : Fin 3} : coordVec i = coordVec j ↔ i = j := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  by_contra hne
  have := congrFun h i
  simp [coordVec, hne] at this

lemma ne_add_coordVec (x : Site) (j : Fin 3) : x ≠ x + coordVec j := by
  intro h
  have := congrFun h j
  simp [coordVec] at this

lemma ne_add_coordVec_add (x : Site) (i j : Fin 3) : x ≠ x + coordVec i + coordVec j := by
  intro h
  have := congrFun h i
  simp only [coordVec, Pi.add_apply, Pi.single_apply, ite_true] at this
  split_ifs at this <;> omega

lemma entryPos_cases (e : Entry M) :
    (entryPos e).1 = (entryPos e).2 ∨
      ((entryPos e).1.1 = (entryPos e).2.1 ∧ (entryPos e).1.2 < (entryPos e).2.2) ∨
      ∃ j, (entryPos e).2.1 = (entryPos e).1.1 + coordVec j := by
  rcases e with a | p | ⟨b, o, o'⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨rfl, p.2⟩)
  · exact Or.inr (Or.inr ⟨b.2, rfl⟩)

lemma entryPos_injective : Function.Injective (entryPos (M := M)) := by
  rintro (a | p | ⟨b, o, o'⟩) (a' | p' | ⟨b', c, c'⟩) h <;> simp only [entryPos, Prod.ext_iff] at h
  · rw [Prod.ext h.1.1 h.1.2]
  · have := p'.2
    rw [← h.1.2, ← h.2.2] at this
    exact (lt_irrefl _ this).elim
  · exact (ne_add_coordVec b'.1 b'.2 (h.1.1.symm.trans h.2.1)).elim
  · have := p.2
    rw [h.1.2, h.2.2] at this
    exact (lt_irrefl _ this).elim
  · have e : p = p' := Subtype.ext (Prod.ext h.1.1 (Prod.ext h.1.2 h.2.2))
    rw [e]
  · exact (ne_add_coordVec b'.1 b'.2 (h.1.1.symm.trans h.2.1)).elim
  · exact (ne_add_coordVec b.1 b.2 (h.1.1.trans h.2.1.symm)).elim
  · exact (ne_add_coordVec b.1 b.2 (h.1.1.trans h.2.1.symm)).elim
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    rw [h1] at h3
    have e : b = b' := Prod.ext h1 (coordVec_eq_iff.1 (add_left_cancel h3))
    rw [e, h2, h4]

/-- No two different entries are transposes of each other. -/
lemma entryPos_swap {e e' : Entry M} (h : entryPos e' = (entryPos e).swap) : entryPos e = entryPos e' := by
  have h1 : (entryPos e').1 = (entryPos e).2 := by rw [h, Prod.fst_swap]
  have h2 : (entryPos e').2 = (entryPos e).1 := by rw [h, Prod.snd_swap]
  have key : (entryPos e).1 = (entryPos e).2 → entryPos e = entryPos e' := fun hd =>
    Prod.ext (hd.trans h1.symm) (hd.symm.trans h2.symm)
  rcases entryPos_cases e with hd | ⟨hs, hlt⟩ | ⟨j, hj⟩
  · exact key hd
  · rcases entryPos_cases e' with hd' | ⟨-, hlt'⟩ | ⟨k, hk⟩
    · exact key (h2.symm.trans (hd'.symm.trans h1))
    · rw [h1, h2] at hlt'
      exact (lt_asymm hlt hlt').elim
    · rw [h1, h2, ← hs] at hk
      exact (ne_add_coordVec _ _ hk).elim
  · rcases entryPos_cases e' with hd' | ⟨hs', -⟩ | ⟨k, hk⟩
    · exact key (h2.symm.trans (hd'.symm.trans h1))
    · rw [h1, h2, hj] at hs'
      exact (ne_add_coordVec _ _ hs'.symm).elim
    · rw [h1, h2, hj] at hk
      exact (ne_add_coordVec_add _ _ _ hk).elim

/-- The coordinates of the noise of `hamLaw`: a rotation in each entry. -/
noncomputable def rot (g : (Site × Fin M) × (Site × Fin M) → ℝ) (ι : LatticeDirection M) : ℝ :=
  if (entryPos (dirEntry ι).1).1 = (entryPos (dirEntry ι).1).2 then g (entryPos (dirEntry ι).1)
  else (g (entryPos (dirEntry ι).1) + (if (dirEntry ι).2 then -1 else 1) * g (entryPos (dirEntry ι).1).swap) / √2

lemma measurable_rot : Measurable (rot (M := M)) := by
  refine Measurable.of_eval fun ι => ?_
  unfold rot
  split_ifs <;> fun_prop

lemma re_hamOfNoise_apply (c : Cond) (g : (Site × Fin M) × (Site × Fin M) → ℝ) (a b : Site × Fin M) :
    (hamOfNoise M c g a b).re = entrySd M c a b / 2 * (g (a, b) + g (b, a)) := by
  simp [hamOfNoise]

lemma im_hamOfNoise_apply (c : Cond) (g : (Site × Fin M) × (Site × Fin M) → ℝ) (a b : Site × Fin M) :
    (hamOfNoise M c g a b).im = entrySd M c a b / 2 * (g (a, b) - g (b, a)) := by
  simp [hamOfNoise]

lemma dirEntry_diag (ι : LatticeDirection M) (h : (entryPos (dirEntry ι).1).1 = (entryPos (dirEntry ι).1).2) :
    (dirEntry ι).2 = false := by
  rcases ι with a | ⟨p, r⟩ | ⟨b, o, o', r⟩
  · rfl
  · exact (p.2.ne (congrArg Prod.snd h)).elim
  · exact (ne_add_coordVec b.1 b.2 (congrArg Prod.fst h)).elim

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

/-- The coefficients of the rotated coordinate `ι` along the noise of the ordered pairs in `J`. -/
noncomputable def rotRow (J : Finset ((Site × Fin M) × (Site × Fin M))) (ι : LatticeDirection M)
    (h1 : entryPos (dirEntry ι).1 ∈ J) (h2 : (entryPos (dirEntry ι).1).swap ∈ J) : EuclideanSpace ℝ J :=
  if (entryPos (dirEntry ι).1).1 = (entryPos (dirEntry ι).1).2 then EuclideanSpace.single ⟨_, h1⟩ 1
  else (√2)⁻¹ • (EuclideanSpace.single ⟨_, h1⟩ 1 +
    (if (dirEntry ι).2 then (-1 : ℝ) else 1) • EuclideanSpace.single ⟨_, h2⟩ 1)

lemma inner_rotRow {J : Finset ((Site × Fin M) × (Site × Fin M))} (ι : LatticeDirection M)
    (h1 : entryPos (dirEntry ι).1 ∈ J) (h2 : (entryPos (dirEntry ι).1).swap ∈ J)
    (g : (Site × Fin M) × (Site × Fin M) → ℝ) :
    inner ℝ (rotRow J ι h1 h2) (WithLp.toLp 2 fun p : J => g p) = rot g ι := by
  unfold rotRow rot
  split_ifs <;>
    simp only [inner_smul_left, inner_add_left, EuclideanSpace.inner_single_left, map_one, one_mul, map_neg,
      RCLike.conj_to_real] <;> ring

lemma orthonormal_rotRow (s : Finset (LatticeDirection M)) (J : Finset ((Site × Fin M) × (Site × Fin M)))
    (h1 : ∀ ι : s, entryPos (dirEntry ι.1).1 ∈ J) (h2 : ∀ ι : s, (entryPos (dirEntry ι.1).1).swap ∈ J) :
    Orthonormal ℝ fun ι : s => rotRow J ι.1 (h1 ι) (h2 ι) := by
  classical
  rw [orthonormal_iff_ite]
  intro ι κ
  have key : inner ℝ (rotRow J ι.1 (h1 ι) (h2 ι)) (rotRow J κ.1 (h1 κ) (h2 κ)) =
      rot (fun p => if hp : p ∈ J then rotRow J κ.1 (h1 κ) (h2 κ) ⟨p, hp⟩ else 0) ι.1 := by
    rw [← inner_rotRow ι.1 (h1 ι) (h2 ι)]
    congr 1
    refine PiLp.ext fun p => ?_
    change _ = dite _ _ _
    rw [dite_eq_left p.2]
  rw [key]
  have hval : ∀ p : (Site × Fin M) × (Site × Fin M),
      (if hp : p ∈ J then rotRow J κ.1 (h1 κ) (h2 κ) ⟨p, hp⟩ else 0) =
        if (entryPos (dirEntry κ.1).1).1 = (entryPos (dirEntry κ.1).1).2 then
          (if p = entryPos (dirEntry κ.1).1 then 1 else 0)
        else (√2)⁻¹ * ((if p = entryPos (dirEntry κ.1).1 then 1 else 0) +
          (if (dirEntry κ.1).2 then (-1 : ℝ) else 1) * (if p = (entryPos (dirEntry κ.1).1).swap then 1 else 0)) := by
    intro p
    by_cases hp : p ∈ J
    · rw [dite_eq_left hp]
      unfold rotRow
      by_cases hd : (entryPos (dirEntry κ.1).1).1 = (entryPos (dirEntry κ.1).1).2
      · rw [ite_eq_left hd, ite_eq_left hd]
        simp only [PiLp.single_apply, Subtype.ext_iff]
      · rw [ite_eq_right hd, ite_eq_right hd]
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, Subtype.ext_iff, smul_eq_mul]
    · have e1 : p ≠ entryPos (dirEntry κ.1).1 := fun e => hp (e ▸ h1 κ)
      have e2 : p ≠ (entryPos (dirEntry κ.1).1).swap := fun e => hp (e ▸ h2 κ)
      rw [dite_eq_right hp]
      simp [e1, e2]
  have h2s : (√2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h2s' : (√2 : ℝ) ≠ 0 := by positivity
  have hne : ∀ q : (Site × Fin M) × (Site × Fin M), q.1 ≠ q.2 → q ≠ q.swap := fun q hq e =>
    hq (congrArg Prod.fst e)
  unfold rot
  simp only [hval]
  by_cases hpos : entryPos (dirEntry ι.1).1 = entryPos (dirEntry κ.1).1
  · have he : (dirEntry ι.1).1 = (dirEntry κ.1).1 := entryPos_injective hpos
    have hflag : ι = κ ↔ (dirEntry ι.1).2 = (dirEntry κ.1).2 :=
      ⟨fun h => by rw [h], fun h => Subtype.ext (dirEntry_injective (Prod.ext he h))⟩
    by_cases hd : (entryPos (dirEntry κ.1).1).1 = (entryPos (dirEntry κ.1).1).2
    · have hι : ι = κ := hflag.2 (by
        rw [dirEntry_diag ι.1 (hpos ▸ hd), dirEntry_diag κ.1 hd])
      simp [hd, hι]
    · have hq := hne _ hd
      simp only [hpos, ite_eq_right hd, ite_true, ite_eq_right hq, ite_eq_right hq.symm, hflag]
      cases (dirEntry ι.1).2 <;> cases (dirEntry κ.1).2 <;>
        simp only [Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false] <;> field_simp <;>
        rw [sq, h2s] <;> norm_num
  · have hι : ι ≠ κ := fun h => hpos (by rw [h])
    have hsw : entryPos (dirEntry ι.1).1 ≠ (entryPos (dirEntry κ.1).1).swap := fun h =>
      hpos (entryPos_swap (e := (dirEntry κ.1).1) h).symm
    have hsw' : (entryPos (dirEntry ι.1).1).swap ≠ entryPos (dirEntry κ.1).1 := fun h =>
      hsw (by rw [← h, Prod.swap_swap])
    have hsw'' : (entryPos (dirEntry ι.1).1).swap ≠ (entryPos (dirEntry κ.1).1).swap := fun h =>
      hpos (Prod.swap_injective h)
    simp [hpos, hsw, hsw', hsw'', hι]

/-- **The rotated noise is a family of independent standard Gaussians**, indexed by the lattice directions. -/
lemma map_rot : (Measure.infinitePi fun _ : (Site × Fin M) × (Site × Fin M) => gaussianReal 0 1).map rot =
    Measure.infinitePi fun _ : LatticeDirection M => gaussianReal 0 1 := by
  classical
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  set J : Finset ((Site × Fin M) × (Site × Fin M)) :=
    s.image (fun ι => entryPos (dirEntry ι).1) ∪ s.image (fun ι => (entryPos (dirEntry ι).1).swap) with hJ
  have h1 : ∀ ι : s, entryPos (dirEntry ι.1).1 ∈ J := fun ι =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ ι.2)
  have h2 : ∀ ι : s, (entryPos (dirEntry ι.1).1).swap ∈ J := fun ι =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem (fun ι => (entryPos (dirEntry ι).1).swap) ι.2)
  set e : s → EuclideanSpace ℝ J := fun ι => rotRow J ι.1 (h1 ι) (h2 ι) with he
  -- the law of the finitely many rotated coordinates
  set φ : (J → ℝ) → s → ℝ := fun v ι => inner ℝ (e ι) (WithLp.toLp 2 v) with hφ
  have hφm : Measurable φ := Measurable.of_eval fun ι =>
    (Continuous.inner continuous_const (PiLp.continuous_toLp 2 _)).measurable
  have hlaw : (Measure.pi fun _ : J => gaussianReal 0 1).map φ = Measure.pi fun _ : s => gaussianReal 0 1 := by
    have h := QD.Lib.CubeLaw.map_stdGaussian_inner e (orthonormal_rotRow s J h1 h2)
    rw [← map_pi_eq_stdGaussian, ← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)] at h
    have h' := congrArg (Measure.map (WithLp.ofLp : EuclideanSpace ℝ s → s → ℝ)) h
    rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)] at h'
    have e2 : ((WithLp.ofLp : EuclideanSpace ℝ s → _) ∘ WithLp.toLp 2) = id := rfl
    rw [e2, Measure.map_id] at h'
    exact h'
  have hcomp : (fun (g : (Site × Fin M) × (Site × Fin M) → ℝ) (ι : s) => rot g ι.1) = φ ∘ J.restrict := by
    funext g ι
    exact (inner_rotRow ι.1 (h1 ι) (h2 ι) g).symm
  have hpre : rot ⁻¹' Set.pi (s : Set (LatticeDirection M)) t =
      (fun (g : (Site × Fin M) × (Site × Fin M) → ℝ) (ι : s) => rot g ι.1) ⁻¹' Set.pi Set.univ fun ι : s => t ι.1 := by
    ext g
    simp
  have hset : MeasurableSet (Set.pi Set.univ fun ι : s => t ι.1) := MeasurableSet.univ_pi fun ι => ht _
  rw [Measure.map_apply measurable_rot (MeasurableSet.pi s.countable_toSet fun i _ => ht i), hpre, hcomp,
    Set.preimage_comp, ← Measure.map_apply (Finset.measurable_restrict J) (hφm hset), Measure.infinitePi_map_restrict,
    ← Measure.map_apply hφm hset, hlaw, Measure.pi_pi]
  exact Finset.prod_coe_sort s fun i => gaussianReal 0 1 (t i)

/-- **The law (H) is the law of the lattice matrix of independent standard Gaussians** (§15). -/
lemma hamLaw_eq_map_noise (M : ℕ) (c : Cond) :
    hamLaw M c = (Measure.infinitePi fun _ : LatticeDirection M => gaussianReal 0 1).map (noiseMatrix c) := by
  rw [← map_rot, Measure.map_map (measurable_noiseMatrix_right c) measurable_rot, hamLaw]
  exact congrArg (fun f => Measure.map f _) (funext fun g => (noiseMatrix_rot c g).symm)

end QD.Lib.LatticeNoise
