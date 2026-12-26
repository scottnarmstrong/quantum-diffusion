module

public import QD.Lib.M11CorrectorFields.Agree
public import Mathlib.Algebra.BigOperators.Finprod

/-!
# Library: the range and the input radius of the rows of `B_J` on every sample (§16.3)

"A path used in the reconstruction lies within distance `CJ^{1.1}` of both its end boxes. Thus a row at `x` has range and input
radius at most `J^{101}`." The range holds on every sample (`statKernel_range`); the input radius holds on every sample when the
choice of upper solutions is local in the conductances (`statKernel_local`), and so does the input radius of the masses. Hence
`B_J` maps a field of input radius `r` to a field of input radius `r + 2⌈J^{101}⌉` (`hasInputRadius_statApply`).
-/

@[expose] public section

namespace QD.Lib.M11CorrectorFields

open QD.Lib.MeansSeen QD.Lib.ReconLinear QD.Lib.StatField

variable {M : ℕ} {J E : ℝ} {sol : UpperSolMap M} {ω ω' : Input M}

/-! ### Terms which see one of the two fields of a polarization -/

/-- The two sides of the polarization agree on a term which does not see one of the two fields. -/
lemma term_polar_unseen {boxes : Site → Finset Site} {R : Site → Site → ℝ} {p q : EdgeScalarField Site} {m m' : Site}
    (h : Unseen boxes m m' p ∨ Unseen boxes m m' q) :
    meansTerm J boxes R (p + q) m m' = meansTerm J boxes R (p - q) m m' := by
  rcases h with h | h
  · rw [term_add_unseen h, sub_eq_add_neg, term_add_unseen h, term_neg]
  · rw [add_comm, term_add_unseen h, term_sub_comm, show q - p = q + -p from sub_eq_add_neg _ _,
      term_add_unseen h, term_neg]

lemma unit_unseen {t m m' x : Site} {L : ℕ} (a : Option (Fin 3))
    (h : ∀ c, Btw m m' c → x ∉ latticeBox t L c) : Unseen (latticeBox t L) m m' (unitField x a) :=
  fun c hc u hu => funext fun b => by
    change (if u = x ∧ b = a then (1 : ℝ) else 0) = 0
    exact ite_eq_right fun e : u = x ∧ b = a => h c hc (e.1 ▸ hu)

/-- The centre of the cube of a pair of boxes which sees the unit field at `x` is within `4J²` of `x`. -/
lemma near_of_seen (hJ : 18 ≤ J) {t m m' x : Site} {a : Option (Fin 3)} (hfar : ¬J ^ (0.1 : ℝ) < (supDist m' m : ℝ))
    (hs : ¬Unseen (latticeBox t ⌈J⌉₊) m m' (unitField x a)) (i : Fin 3) :
    |(t i : ℝ) + ⌈J⌉₊ * (((m i : ℝ) + m' i) / 2) + ((⌈J⌉₊ : ℝ) - 1) / 2 - x i| ≤ 4 * J ^ 2 := by
  by_contra hfail
  refine hs (unit_unseen a fun c hc hmem => hfail ?_)
  rw [abs_sub_comm]
  exact (near_centre hmem hc (not_lt.1 hfar) i).trans (length_facts hJ).1

/-! ### The two parts of the quadratic form -/

/-- The form of `diag(c, 1)`. -/
noncomputable def diagPart (c : Cond) (q : EdgeScalarField Site) : ℝ :=
  ∑ᶠ x : Site, ((∑ i : Fin 3, c x i * q x (some i) ^ 2) + q x none ^ 2)

/-- The sum over the pairs of boxes of the partition translated by `t`. -/
noncomputable def pairPart (sol : UpperSolMap M) (E J : ℝ) (ω : Input M) (t : Site) (q : EdgeScalarField Site) : ℝ :=
  ∑ᶠ mm' : Site × Site, meansTerm J (latticeBox t ⌈J⌉₊) (statBlock sol E J ω t mm'.1 mm'.2) q mm'.1 mm'.2

lemma statQuadB_eq (q : EdgeScalarField Site) :
    statQuadB sol E J ω q = diagPart ω.1 q + J ^ (-2 : ℝ) * ((⌈J⌉₊ : ℝ) ^ 3)⁻¹ *
      ∑ t ∈ partitionTranslates ⌈J⌉₊, pairPart sol E J ω t q :=
  rfl

lemma unitField_eq_zero {x u : Site} (h : u ≠ x) (a c : Option (Fin 3)) : unitField x a u c = 0 :=
  ite_eq_right fun e : u = x ∧ c = a => h e.1

/-- The polarization of the diagonal form at two unit fields is read at the first site. -/
lemma diagPart_polar (c : Cond) (x y : Site) (a b : Option (Fin 3)) :
    diagPart c (unitField x a + unitField y b) - diagPart c (unitField x a - unitField y b) =
      4 * ((∑ i : Fin 3, c x i * (unitField x a x (some i) * unitField y b x (some i))) +
        unitField x a x none * unitField y b x none) := by
  set p := unitField x a
  set p' := unitField y b
  set f : EdgeScalarField Site → Site → ℝ := fun q u => (∑ i : Fin 3, c u i * q u (some i) ^ 2) + q u none ^ 2
  have hsupp : ∀ q, (q = p + p' ∨ q = p - p') → (Function.support (f q)).Finite := by
    intro q hq
    refine (({x, y} : Finset Site) : Set Site).toFinite.subset fun u hu => ?_
    by_contra hxy
    rw [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hxy
    refine hu ?_
    have h1 : ∀ d, p u d = 0 := unitField_eq_zero hxy.1 a
    have h2 : ∀ d, p' u d = 0 := unitField_eq_zero hxy.2 b
    rcases hq with rfl | rfl <;> simp [f, h1, h2]
  change ∑ᶠ u, f (p + p') u - ∑ᶠ u, f (p - p') u = _
  rw [← finsum_sub_distrib (hsupp _ (Or.inl rfl)) (hsupp _ (Or.inr rfl))]
  rw [finsum_eq_single _ x fun u hu => ?_]
  · simp only [f, Pi.add_apply, Pi.sub_apply, Fin.sum_univ_three]
    ring
  · have h1 : ∀ d, p u d = 0 := unitField_eq_zero hu a
    simp [f, h1]

/-- The polarization of the sum over the pairs of boxes is a finite sum over a set of pairs which does not depend on the inputs. -/
lemma pairPart_polar (J : ℝ) (t : Site) (S : Finset Site) :
    ∃ G : Finset (Site × Site), ∀ (sol : UpperSolMap M) (E : ℝ) (ω : Input M) (p p' : EdgeScalarField Site),
      (∀ x ∉ S, ∀ a, p x a = 0) → (∀ x ∉ S, ∀ a, p' x a = 0) →
      pairPart sol E J ω t (p + p') - pairPart sol E J ω t (p - p') =
        ∑ mm ∈ G, (meansTerm J (latticeBox t ⌈J⌉₊) (statBlock sol E J ω t mm.1 mm.2) (p + p') mm.1 mm.2 -
          meansTerm J (latticeBox t ⌈J⌉₊) (statBlock sol E J ω t mm.1 mm.2) (p - p') mm.1 mm.2) := by
  obtain ⟨F, K, hFK⟩ := exists_seen (M := M) J t ⌈J⌉₊ S
  refine ⟨(F ×ˢ K).image fun a => (a.1, a.1 + a.2), fun sol E ω p p' hp hp' => ?_⟩
  have hsub : ∀ q : EdgeScalarField Site, (∀ x ∉ S, ∀ a, q x a = 0) →
      pairPart sol E J ω t q = ∑ mm ∈ (F ×ˢ K).image (fun a => (a.1, a.1 + a.2)),
        meansTerm J (latticeBox t ⌈J⌉₊) (statBlock sol E J ω t mm.1 mm.2) q mm.1 mm.2 := by
    intro q hq
    refine finsum_eq_sum_of_support_subset _ fun mm hmm => ?_
    rw [Function.mem_support] at hmm
    have h1 : mm.1 ∈ F ∧ mm.2 - mm.1 ∈ K := by
      by_contra hc
      exact hmm (hFK sol E ω q hq _ _ (not_and_or.1 hc))
    rw [Finset.coe_image]
    exact ⟨(mm.1, mm.2 - mm.1), Finset.mem_coe.2 (Finset.mem_product.2 h1), Prod.ext rfl (add_sub_cancel _ _)⟩
  have hadd : ∀ x ∉ S, ∀ a, (p + p') x a = 0 := fun x hx a => by simp [hp x hx a, hp' x hx a]
  have hsub' : ∀ x ∉ S, ∀ a, (p - p') x a = 0 := fun x hx a => by simp [hp x hx a, hp' x hx a]
  rw [hsub _ hadd, hsub _ hsub', ← Finset.sum_sub_distrib]

lemma unitField_supp (x y : Site) (a : Option (Fin 3)) : ∀ u ∉ ({x, y} : Finset Site), ∀ d, unitField x a u d = 0 :=
  fun u hu d => unitField_eq_zero (fun e => hu (by simp [e])) a d

lemma unitField_supp' (x y : Site) (b : Option (Fin 3)) : ∀ u ∉ ({x, y} : Finset Site), ∀ d, unitField y b u d = 0 :=
  fun u hu d => unitField_eq_zero (fun e => hu (by simp [e])) b d

lemma statKernel_eq_polar (x : Site) (a : Option (Fin 3)) (y : Site) (b : Option (Fin 3)) :
    statKernel sol E J ω x a y b = (statQuadB sol E J ω (unitField x a + unitField y b) -
      statQuadB sol E J ω (unitField x a - unitField y b)) / 4 :=
  rfl

/-! ### The range -/

/-- **The rows of `B_J` have range `J^{101}` on every sample.** -/
theorem statKernel_range (hJ : 18 ≤ J) (x : Site) (a : Option (Fin 3)) (y : Site) (b : Option (Fin 3))
    (hxy : J ^ (101 : ℝ) < (supDist x y : ℝ)) : statKernel sol E J ω x a y b = 0 := by
  have hne : x ≠ y := by
    rintro rfl
    have h0 : supDist x x = 0 := by simp [supDist]
    rw [h0, Nat.cast_zero] at hxy
    exact absurd hxy (not_lt.2 (Real.rpow_nonneg (le_trans (by norm_num) hJ) _))
  have h1 : diagPart ω.1 (unitField x a + unitField y b) - diagPart ω.1 (unitField x a - unitField y b) = 0 := by
    rw [diagPart_polar]
    have h : ∀ d, unitField y b x d = 0 := unitField_eq_zero hne b
    simp [h]
  have h2 : ∀ t, pairPart sol E J ω t (unitField x a + unitField y b) -
      pairPart sol E J ω t (unitField x a - unitField y b) = 0 := by
    intro t
    obtain ⟨G, hG⟩ := pairPart_polar (M := M) J t {x, y}
    rw [hG sol E ω _ _ (unitField_supp x y a) (unitField_supp' x y b)]
    refine Finset.sum_eq_zero fun mm _ => ?_
    by_cases hfar : J ^ (0.1 : ℝ) < (supDist mm.2 mm.1 : ℝ)
    · rw [block_far hfar, term_zero_block, term_zero_block, sub_self]
    by_cases hs : Unseen (latticeBox t ⌈J⌉₊) mm.1 mm.2 (unitField x a) ∨
        Unseen (latticeBox t ⌈J⌉₊) mm.1 mm.2 (unitField y b)
    · rw [term_polar_unseen hs, sub_self]
    rw [not_or] at hs
    have hb : ∀ i, (((x i - y i).natAbs : ℕ) : ℝ) ≤ 8 * J ^ 2 := by
      intro i
      obtain ⟨a1, a2⟩ := abs_le.1 (near_of_seen hJ hfar hs.1 i)
      obtain ⟨b1, b2⟩ := abs_le.1 (near_of_seen hJ hfar hs.2 i)
      rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub, abs_le]
      constructor <;> linarith only [a1, a2, b1, b2]
    have hsup : (supDist x y : ℝ) ≤ 8 * J ^ 2 := by
      obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => (x i - y i).natAbs
      unfold supDist
      rw [hi]
      exact hb i
    exact absurd hxy (not_lt.2 (hsup.trans (length_facts hJ).2.1))
  rw [statKernel_eq_polar, statQuadB_eq, statQuadB_eq]
  have h3 : ∑ t ∈ partitionTranslates ⌈J⌉₊, pairPart sol E J ω t (unitField x a + unitField y b) -
      ∑ t ∈ partitionTranslates ⌈J⌉₊, pairPart sol E J ω t (unitField x a - unitField y b) = 0 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_eq_zero fun t _ => h2 t
  have h4 : diagPart ω.1 (unitField x a + unitField y b) + J ^ (-2 : ℝ) * ((⌈J⌉₊ : ℝ) ^ 3)⁻¹ *
      ∑ t ∈ partitionTranslates ⌈J⌉₊, pairPart sol E J ω t (unitField x a + unitField y b) -
      (diagPart ω.1 (unitField x a - unitField y b) + J ^ (-2 : ℝ) * ((⌈J⌉₊ : ℝ) ^ 3)⁻¹ *
      ∑ t ∈ partitionTranslates ⌈J⌉₊, pairPart sol E J ω t (unitField x a - unitField y b)) = 0 := by
    linear_combination h1 + J ^ (-2 : ℝ) * ((⌈J⌉₊ : ℝ) ^ 3)⁻¹ * h3
  rw [h4, zero_div]

/-! ### The input radius -/

/-- **The rows of `B_J` at `x` have input radius `J^{101}` on every sample**, for a choice of upper solutions which is local in the
conductances. -/
theorem statKernel_local (hJ : 18 ≤ J) (hsol : SolLocal sol) {x : Site} (h : InputsAgreeNear (J ^ (101 : ℝ)) x ω ω')
    (a : Option (Fin 3)) (y : Site) (b : Option (Fin 3)) :
    statKernel sol E J ω x a y b = statKernel sol E J ω' x a y b := by
  have hJ0 : (0 : ℝ) ≤ J := le_trans (by norm_num) hJ
  have hcx : ∀ i, ω.1 x i = ω'.1 x i := fun i => h.1 x i (Or.inl (by
    rw [sub_self, siteNorm_zero]
    exact Real.rpow_nonneg hJ0 _))
  have h1 : diagPart ω.1 (unitField x a + unitField y b) - diagPart ω.1 (unitField x a - unitField y b) =
      diagPart ω'.1 (unitField x a + unitField y b) - diagPart ω'.1 (unitField x a - unitField y b) := by
    rw [diagPart_polar, diagPart_polar]
    simp only [hcx]
  have h2 : ∀ t, pairPart sol E J ω t (unitField x a + unitField y b) -
      pairPart sol E J ω t (unitField x a - unitField y b) =
      pairPart sol E J ω' t (unitField x a + unitField y b) -
      pairPart sol E J ω' t (unitField x a - unitField y b) := by
    intro t
    obtain ⟨G, hG⟩ := pairPart_polar (M := M) J t {x, y}
    rw [hG sol E ω _ _ (unitField_supp x y a) (unitField_supp' x y b),
      hG sol E ω' _ _ (unitField_supp x y a) (unitField_supp' x y b)]
    refine Finset.sum_congr rfl fun mm _ => ?_
    by_cases hfar : J ^ (0.1 : ℝ) < (supDist mm.2 mm.1 : ℝ)
    · rw [block_far (ω := ω) hfar, block_far (ω := ω') hfar]
    by_cases hs : Unseen (latticeBox t ⌈J⌉₊) mm.1 mm.2 (unitField x a)
    · rw [term_polar_unseen (Or.inl hs), term_polar_unseen (Or.inl hs), sub_self, sub_self]
    rw [statBlock_eq hsol (InputsAgreeNear.agreeOn_auxCube hJ h (near_of_seen hJ hfar hs))]
  rw [statKernel_eq_polar, statKernel_eq_polar, statQuadB_eq, statQuadB_eq, statQuadB_eq, statQuadB_eq]
  have h3 := Finset.sum_congr rfl fun t (_ : t ∈ partitionTranslates ⌈J⌉₊) => h2 t
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at h3
  linear_combination (1 / 4 : ℝ) * h1 + (1 / 4 : ℝ) * J ^ (-2 : ℝ) * ((⌈J⌉₊ : ℝ) ^ 3)⁻¹ * h3

/-- **The masses have input radius `J^{101}` on every sample**, for a choice of upper solutions which is local in the
conductances. -/
theorem hasInputRadius_auxMass (hJ : 18 ≤ J) (hsol : SolLocal sol) :
    HasInputRadius (J ^ (101 : ℝ)) fun ω : Input M => auxMass sol E J ω 0 := fun ω ω' h =>
  AgreeOn.auxMass hsol (InputsAgreeNear.agreeOn_auxCube hJ h fun i => by simp; positivity)

/-- The range `⌈J^{101}⌉` of the rows. -/
noncomputable def rowRange (J : ℝ) : ℕ :=
  ⌈J ^ (101 : ℝ)⌉₊

lemma statKernel_range_nat (hJ : 18 ≤ J) (ω : Input M) :
    ∀ x a y b, rowRange J < supDist x y → statKernel sol E J ω x a y b = 0 := fun x a y b h =>
  statKernel_range hJ x a y b (lt_of_le_of_lt (Nat.le_ceil _) (by unfold rowRange at h; exact_mod_cast h))

/-- **`B_J` maps a field of input radius `r` to a field of input radius `r + 2⌈J^{101}⌉`.** -/
theorem hasInputRadius_statApply (hJ : 18 ≤ J) (hsol : SolLocal sol) {r : ℝ} (hr : 0 ≤ r)
    {F : Input M → Option (Fin 3) → ℝ} (hF : HasInputRadius r F) :
    HasInputRadius (r + 2 * rowRange J) (statApply sol E J F) := by
  intro ω ω' h
  funext a
  rw [statApply_eq_sum sol E J (statKernel_range_nat hJ ω), statApply_eq_sum sol E J (statKernel_range_nat hJ ω')]
  refine Finset.sum_congr rfl fun y hy => Finset.sum_congr rfl fun b _ => ?_
  have hN : J ^ (101 : ℝ) ≤ r + 2 * rowRange J := by
    have := Nat.le_ceil (J ^ (101 : ℝ))
    unfold rowRange
    linarith
  rw [statKernel_local hJ hsol (InputsAgreeNear.mono h hN) a y b]
  have hy' : r + Site.norm y ≤ r + 2 * rowRange J := by
    have := siteNorm_le_of_mem_sbox hy
    linarith
  rw [hF _ _ (InputsAgreeNear.shift y (InputsAgreeNear.mono h hy'))]

end QD.Lib.M11CorrectorFields
