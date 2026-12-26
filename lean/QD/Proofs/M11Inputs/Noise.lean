module

public import QD.Statements.Exist.ExistHamLaw
public import QD.Defs.Model.Examples
public import QD.Defs.M10.Coupling
public import Mathlib.Probability.Independence.InfinitePi

/-!
# The lattice matrix of independent standard Gaussians has the law (H)

For proof of Lemma 16.4 ("The variance factors give the conditional law"): if `w` is a family of independent standard
Gaussians indexed by the lattice directions, then `latticeBM c w` has the law `hamLaw M c`. The coordinates `w` are obtained from the
noise of `hamLaw` by a rotation in each entry; their joint law is read from `ExistHamLaw` at the constant field `1/12`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ComplexConjugate

namespace QD.M11Inputs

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

/-- The constant field `1/12`, at which every entry carrying a direction has a positive variance. -/
noncomputable abbrev refField : Cond :=
  constCond (1 / 12)

lemma refField_degree (x : Site) : refField.degree x = 1 / 2 := by
  simp only [Cond.degree, constCond, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

lemma walk_refField_pos (e : Entry M) : 0 < walk refField (entryPos e).1.1 (entryPos e).2.1 := by
  have hdiag : ∀ x : Site, 0 < walk refField x x := fun x => by
    simp only [walk, ite_true, refField_degree]
    norm_num
  rcases entryPos_cases e with hd | ⟨hs, -⟩ | ⟨j, hj⟩
  · rw [hd]
    exact hdiag _
  · rw [hs]
    exact hdiag _
  · rw [hj, walk, ite_eq_right (ne_add_coordVec _ _), Cond.bond]
    have hnn : ∀ k : Fin 3, 0 ≤
        (if (entryPos e).1.1 + coordVec j = (entryPos e).1.1 + coordVec k then refField (entryPos e).1.1 k else 0) +
          (if (entryPos e).1.1 = (entryPos e).1.1 + coordVec j + coordVec k then
            refField ((entryPos e).1.1 + coordVec j) k else 0) := fun k => by
      refine add_nonneg ?_ ?_ <;> split_ifs <;> norm_num [constCond]
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun k _ => hnn k) (Finset.mem_univ j))
    rw [ite_eq_left rfl, ite_eq_right (ne_add_coordVec_add _ _ _)]
    norm_num [constCond]

/-- The standard deviation of the part of the entry `e` of the reference matrix. -/
noncomputable def partSd (e : Entry M) : ℝ :=
  if (entryPos e).1 = (entryPos e).2 then entrySd M refField (entryPos e).1 (entryPos e).2
  else entrySd M refField (entryPos e).1 (entryPos e).2 / √2

/-- The standardized real or imaginary part of the entry `e`; `0` for the imaginary part of a diagonal entry. -/
noncomputable def stdPart (e : Entry M) (z : ℂ) (r : Bool) : ℝ :=
  if r then (if (entryPos e).1 = (entryPos e).2 then 0 else z.im / partSd e) else z.re / partSd e

lemma measurable_stdPart (e : Entry M) (r : Bool) : Measurable fun z => stdPart e z r := by
  unfold stdPart
  split_ifs <;> fun_prop

/-- The standardized coordinates of a matrix. -/
noncomputable def coords (H : Mat M) (ι : LatticeDirection M) : ℝ :=
  stdPart (dirEntry ι).1 (H (entryPos (dirEntry ι).1).1 (entryPos (dirEntry ι).1).2) (dirEntry ι).2

/-- The coordinates of the noise of `hamLaw`: a rotation in each entry. -/
noncomputable def rot (g : (Site × Fin M) × (Site × Fin M) → ℝ) (ι : LatticeDirection M) : ℝ :=
  if (entryPos (dirEntry ι).1).1 = (entryPos (dirEntry ι).1).2 then g (entryPos (dirEntry ι).1)
  else (g (entryPos (dirEntry ι).1) + (if (dirEntry ι).2 then -1 else 1) * g (entryPos (dirEntry ι).1).swap) / √2

lemma measurable_rot : Measurable (rot (M := M)) := by
  refine Measurable.of_eval fun ι => ?_
  unfold rot
  split_ifs <;> fun_prop

lemma measurable_coords : Measurable (coords (M := M)) :=
  Measurable.of_eval fun _ => (measurable_stdPart _ _).comp ((measurable_pi_apply _).comp (measurable_pi_apply _))

lemma re_hamOfNoise_apply (c : Cond) (g : (Site × Fin M) × (Site × Fin M) → ℝ) (a b : Site × Fin M) :
    (hamOfNoise M c g a b).re = entrySd M c a b / 2 * (g (a, b) + g (b, a)) := by
  simp [hamOfNoise]

lemma im_hamOfNoise_apply (c : Cond) (g : (Site × Fin M) × (Site × Fin M) → ℝ) (a b : Site × Fin M) :
    (hamOfNoise M c g a b).im = entrySd M c a b / 2 * (g (a, b) - g (b, a)) := by
  simp [hamOfNoise]

lemma entrySd_refField_pos (hM : 1 ≤ M) (e : Entry M) : 0 < entrySd M refField (entryPos e).1 (entryPos e).2 :=
  Real.sqrt_pos.2 (div_pos (walk_refField_pos e) (Nat.cast_pos.2 hM))

lemma dirEntry_diag (ι : LatticeDirection M) (h : (entryPos (dirEntry ι).1).1 = (entryPos (dirEntry ι).1).2) :
    (dirEntry ι).2 = false := by
  rcases ι with a | ⟨p, r⟩ | ⟨b, o, o', r⟩
  · rfl
  · exact (p.2.ne (congrArg Prod.snd h)).elim
  · exact (ne_add_coordVec b.1 b.2 (congrArg Prod.fst h)).elim

lemma coords_hamOfNoise (hM : 1 ≤ M) (g : (Site × Fin M) × (Site × Fin M) → ℝ) :
    coords (hamOfNoise M refField g) = rot g := by
  funext ι
  have hdiag := dirEntry_diag ι
  have hσ := (entrySd_refField_pos hM (dirEntry ι).1).ne'
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2' : (√2 : ℝ) ≠ 0 := by positivity
  unfold coords rot stdPart partSd
  generalize entryPos (dirEntry ι).1 = q at hdiag hσ ⊢
  obtain ⟨a, b⟩ := q
  by_cases hd : a = b
  · subst hd
    simp only [hdiag rfl, Bool.false_eq_true, ite_false, ite_true, re_hamOfNoise_apply]
    field_simp
    ring
  · simp only [ite_eq_right hd, Prod.swap_prod_mk]
    split_ifs
    · rw [im_hamOfNoise_apply]
      field_simp
      rw [h2]
      ring
    · rw [re_hamOfNoise_apply]
      field_simp
      rw [h2]
      ring

/-- Two variables indexed by `Bool` are independent as a family if they are independent. -/
lemma iIndepFun_bool {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X : Bool → Ω → ℝ}
    (h : IndepFun (X false) (X true) P) : iIndepFun X P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  have hS : ∀ S : Finset Bool, S = ∅ ∨ S = {false} ∨ S = {true} ∨ S = {false, true} := by decide
  rcases hS S with rfl | rfl | rfl | rfl
  · simp
  · simp
  · simp
  · rw [Finset.prod_pair Bool.false_ne_true, Finset.set_biInter_insert, Finset.set_biInter_singleton]
    exact h.measure_inter_preimage_eq_mul _ _ (hsets false (by simp)) (hsets true (by simp))

/-- The coordinates of the reference matrix are independent standard Gaussians. -/
lemma map_coords (hEx : QD.ExistHamLaw.Stmt) (hM : 1 ≤ M) :
    (hamLaw M refField).map coords = Measure.infinitePi fun _ : LatticeDirection M => gaussianReal 0 1 := by
  obtain ⟨hP, -, h2, h3, h4, -⟩ := hEx.1 (1 / 12) (by norm_num) le_rfl refField (fun _ _ => le_rfl)
    (fun x => (refField_degree x).le) M hM
  have hent : ∀ a b : Site × Fin M, Measurable fun H : Mat M => H a b := fun a b =>
    (measurable_pi_apply b).comp (measurable_pi_apply a)
  have hblocks : iIndepFun (fun (e : Entry M) (H : Mat M) => H (entryPos e).1 (entryPos e).2) (hamLaw M refField) := by
    have hU := h4 (Set.range entryPos) (by
      rintro _ ⟨e, rfl⟩ _ ⟨e', rfl⟩ h
      exact entryPos_swap h)
    exact hU.precomp (g := fun e => ⟨entryPos e, e, rfl⟩) fun e e' h => entryPos_injective (congrArg Subtype.val h)
  have hwithin : ∀ e : Entry M, iIndepFun (fun r (H : Mat M) => stdPart e (H (entryPos e).1 (entryPos e).2) r)
      (hamLaw M refField) := by
    intro e
    refine iIndepFun_bool ?_
    by_cases hd : (entryPos e).1 = (entryPos e).2
    · simp only [stdPart, ite_eq_left hd, ite_true]
      exact indepFun_const_right _ 0
    · simp only [stdPart, ite_eq_right hd, ite_true, Bool.false_eq_true, ite_false]
      exact (h3 _ _ hd).2.2.comp (measurable_id.div_const (partSd e)) (measurable_id.div_const (partSd e))
  have hsigma := iIndepFun_uncurry (P := hamLaw M refField)
    (X := fun (e : Entry M) (r : Bool) (H : Mat M) => stdPart e (H (entryPos e).1 (entryPos e).2) r)
    (fun e r => (measurable_stdPart e r).comp (hent _ _))
    (hblocks.comp (fun e z r => stdPart e z r) fun e => Measurable.of_eval fun r => measurable_stdPart e r) hwithin
  have hind : iIndepFun (fun (ι : LatticeDirection M) (H : Mat M) => coords H ι) (hamLaw M refField) :=
    hsigma.precomp (g := fun ι => ⟨(dirEntry ι).1, (dirEntry ι).2⟩) fun ι ι' h => by
      obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 h
      exact dirEntry_injective (Prod.ext h1 (eq_of_heq h2))
  have hmeas : ∀ ι : LatticeDirection M, Measurable fun H : Mat M => coords H ι := fun ι =>
    (measurable_pi_apply ι).comp measurable_coords
  refine ((iIndepFun_iff_map_fun_eq_infinitePi_map hmeas).1 hind).trans
    (congrArg Measure.infinitePi (funext fun ι => ?_))
  have hscale : ∀ (f : Mat M → ℝ), Measurable f → ∀ (v : ℝ≥0) (t : ℝ),
      (hamLaw M refField).map f = gaussianReal 0 v → t ≠ 0 → (v : ℝ) = t ^ 2 →
      (hamLaw M refField).map (fun H => f H / t) = gaussianReal 0 1 := by
    intro f hf v t hlaw ht hv
    have e : (fun H => f H / t) = (fun y => y / t) ∘ f := rfl
    rw [e, ← Measure.map_map (show Measurable fun y : ℝ => y / t by fun_prop) hf, hlaw, gaussianReal_map_div_const, zero_div]
    congr 1
    refine NNReal.eq ?_
    rw [NNReal.coe_div, NNReal.coe_one]
    change (v : ℝ) / t ^ 2 = 1
    rw [hv, div_self (pow_ne_zero 2 ht)]
  have hdiag := dirEntry_diag ι
  have hσ := entrySd_refField_pos hM (dirEntry ι).1
  have hpos := walk_refField_pos (dirEntry ι).1
  unfold coords stdPart partSd
  generalize entryPos (dirEntry ι).1 = q at hdiag hσ hpos ⊢
  obtain ⟨a, b⟩ := q
  have hw : (0 : ℝ) ≤ walk refField a.1 b.1 / M := div_nonneg hpos.le (Nat.cast_nonneg M)
  have hsq : entrySd M refField a b ^ 2 = walk refField a.1 b.1 / M := Real.sq_sqrt hw
  by_cases hd : a = b
  · subst hd
    simp only [hdiag rfl, Bool.false_eq_true, ite_false, ite_true]
    refine hscale _ (Complex.measurable_re.comp (hent _ _)) _ _ (h2 a).2 hσ.ne' ?_
    rw [hsq, Real.coe_toNNReal _ hw]
  · simp only [ite_eq_right hd]
    have hlaw := h3 a b hd
    have hv : ((Real.toNNReal (walk refField a.1 b.1 / (2 * M)) : ℝ≥0) : ℝ) = (entrySd M refField a b / √2) ^ 2 := by
      rw [div_pow, hsq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        Real.coe_toNNReal _ (div_nonneg hpos.le (by positivity))]
      ring
    have ht : entrySd M refField a b / √2 ≠ 0 := (div_pos hσ (by positivity)).ne'
    split_ifs
    · exact hscale _ (Complex.measurable_im.comp (hent _ _)) _ _ hlaw.2.1 ht hv
    · exact hscale _ (Complex.measurable_re.comp (hent _ _)) _ _ hlaw.1 ht hv

end QD.M11Inputs
