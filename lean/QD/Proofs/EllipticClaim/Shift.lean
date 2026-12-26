module

public import QD.Defs.M11.Recon
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# `EllipticClaim`: translation of the reconstructed data (§16.3)

"Translation permutes the partitions and commutes with the orientation": the potential of a region, the differences of means,
the paths of boxes and the terms of (16.13) commute with translations.
-/

public section

open scoped InnerProductSpace

namespace QD.EllipticClaim

/-! ### The potential of the projection, by its two orthogonality conditions -/

private lemma inner_eq_sum {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    ⟪WithLp.toLp 2 a, WithLp.toLp 2 b⟫_ℝ = ∑ i, a i * b i := by
  rw [EuclideanSpace.inner_toLp_toLp]
  simp only [dotProduct, star_trivial]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private lemma grad_toLp (R : Finset Site) (ψ : R → ℝ) :
    regionGrad R (WithLp.toLp 2 ψ) = WithLp.toLp 2 (regionGradFun R ψ) := rfl

private lemma potential_spec (R : Finset Site) (p : BondIndex R → ℝ) :
    (∀ ψ : R → ℝ, regionGradFun R ψ = 0 → ∑ x, ψ x * regionPotential R p x = 0) ∧
      ∀ ψ : R → ℝ, ∑ b, regionGradFun R ψ b * (regionGradFun R (regionPotential R p) b - p b) = 0 := by
  set w := (LinearMap.range (regionGradPerp R)).orthogonalProjectionOnto (WithLp.toLp 2 p) with hw
  set y := (LinearEquiv.ofInjective (regionGradPerp R) (regionGradPerp_injective R)).symm w with hy
  have hpot : regionPotential R p = WithLp.ofLp (y : EuclideanSpace ℝ R) := rfl
  have hgrad : regionGrad R (y : EuclideanSpace ℝ R) = (w : EuclideanSpace ℝ (BondIndex R)) := by
    have h := congrArg Subtype.val
      ((LinearEquiv.ofInjective (regionGradPerp R) (regionGradPerp_injective R)).apply_symm_apply w)
    exact h
  constructor
  · intro ψ hψ
    have hker : WithLp.toLp 2 ψ ∈ LinearMap.ker (regionGrad R) := by
      rw [LinearMap.mem_ker, grad_toLp, hψ, WithLp.toLp_zero]
    have h := Submodule.inner_right_of_mem_orthogonal hker y.2
    rw [hpot, ← inner_eq_sum]
    exact h
  · intro ψ
    have hmem : regionGrad R (WithLp.toLp 2 ψ) ∈ LinearMap.range (regionGradPerp R) := by
      obtain ⟨a, ha, b, hb, hab⟩ := (LinearMap.ker (regionGrad R)).exists_add_mem_mem_orthogonal (WithLp.toLp 2 ψ)
      refine ⟨⟨b, hb⟩, ?_⟩
      change regionGrad R b = regionGrad R (WithLp.toLp 2 ψ)
      rw [hab, map_add, LinearMap.mem_ker.1 ha, zero_add]
    have h := Submodule.starProjection_inner_eq_zero (K := LinearMap.range (regionGradPerp R)) (WithLp.toLp 2 p)
      _ hmem
    rw [Submodule.starProjection_apply, ← hw, ← hgrad, real_inner_comm, grad_toLp, inner_sub_right] at h
    have h' : ⟪WithLp.toLp 2 (regionGradFun R ψ), regionGrad R (y : EuclideanSpace ℝ R)⟫_ℝ =
        ∑ b, regionGradFun R ψ b * regionGradFun R (regionPotential R p) b := by
      have e : regionGrad R (y : EuclideanSpace ℝ R) = WithLp.toLp 2 (regionGradFun R (regionPotential R p)) := rfl
      rw [e, inner_eq_sum]
    rw [h', inner_eq_sum] at h
    simp only [mul_sub, Finset.sum_sub_distrib]
    linarith only [h]

private lemma potential_eq (R : Finset Site) (p : BondIndex R → ℝ) (φ : R → ℝ)
    (h1 : ∀ ψ : R → ℝ, regionGradFun R ψ = 0 → ∑ x, ψ x * φ x = 0)
    (h2 : ∀ ψ : R → ℝ, ∑ b, regionGradFun R ψ b * (regionGradFun R φ b - p b) = 0) : regionPotential R p = φ := by
  obtain ⟨g1, g2⟩ := potential_spec R p
  set d := regionPotential R p - φ with hd
  have hgrad : regionGradFun R d = 0 := by
    have h : ∑ b, regionGradFun R d b * regionGradFun R d b = 0 := by
      have e : ∀ b, regionGradFun R d b * regionGradFun R d b =
          regionGradFun R d b * (regionGradFun R (regionPotential R p) b - p b) -
            regionGradFun R d b * (regionGradFun R φ b - p b) := fun b => by
        have : regionGradFun R d b = regionGradFun R (regionPotential R p) b - regionGradFun R φ b := by
          rw [hd, map_sub, Pi.sub_apply]
        rw [this]
        ring
      simp only [e, Finset.sum_sub_distrib, g2 d, h2 d, sub_zero]
    funext b
    exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _).1 h b (Finset.mem_univ b))
  have h : ∑ x, d x * d x = 0 := by
    have e : ∀ x, d x * d x = d x * regionPotential R p x - d x * φ x := fun x => by
      rw [← mul_sub]
      rfl
    simp only [e, Finset.sum_sub_distrib, g1 d hgrad, h1 d hgrad, sub_zero]
  refine sub_eq_zero.1 (funext fun x => ?_)
  exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _).1 h x (Finset.mem_univ x))

/-! ### Translated regions -/

/-- `A'` is the translate of the region `A` by `z`. -/
@[expose] def Shift (z : Site) (A A' : Finset Site) : Prop :=
  ∀ x, x + z ∈ A' ↔ x ∈ A

variable {z : Site} {A A' B B' : Finset Site}

/-- The bijection of a region with its translate. -/
@[expose] def shiftEquiv (h : Shift z A A') : A ≃ A' where
  toFun x := ⟨x.1 + z, (h x.1).2 x.2⟩
  invFun y := ⟨y.1 - z, (h _).1 (by rw [sub_add_cancel]; exact y.2)⟩
  left_inv x := Subtype.ext (add_sub_cancel_right _ _)
  right_inv y := Subtype.ext (sub_add_cancel _ _)

@[simp] lemma shiftEquiv_val (h : Shift z A A') (x : A) : (shiftEquiv h x).1 = x.1 + z := rfl

/-- The bijection of the internal bonds of a region with those of its translate. -/
@[expose] def shiftBond (h : Shift z A A') : BondIndex A ≃ BondIndex A' where
  toFun b := ⟨(shiftEquiv h b.1.1, b.1.2), by
    change b.1.1.1 + z + coordVec b.1.2 ∈ A'
    rw [add_right_comm]
    exact (h _).2 b.2⟩
  invFun b := ⟨((shiftEquiv h).symm b.1.1, b.1.2), by
    change b.1.1.1 - z + coordVec b.1.2 ∈ A
    refine (h _).1 ?_
    rw [sub_add_eq_add_sub, sub_add_cancel]
    exact b.2⟩
  left_inv b := Subtype.ext (Prod.ext ((shiftEquiv h).symm_apply_apply _) rfl)
  right_inv b := Subtype.ext (Prod.ext ((shiftEquiv h).apply_symm_apply _) rfl)

lemma shiftBond_upper (h : Shift z A A') (b : BondIndex A) : (shiftBond h b).upper = shiftEquiv h b.upper :=
  Subtype.ext (add_right_comm b.1.1.1 z (coordVec b.1.2))

lemma Shift.union (h : Shift z A A') (h' : Shift z B B') : Shift z (A ∪ B) (A' ∪ B') := fun x => by
  rw [Finset.mem_union, Finset.mem_union, h x, h' x]

lemma Shift.eq_map (h : Shift z A A') : A' = A.map (Equiv.addRight z).toEmbedding := by
  ext y
  rw [Finset.mem_map_equiv, ← h, Equiv.addRight_symm_apply, neg_add_cancel_right]

lemma Shift.card (h : Shift z A A') : A'.card = A.card := by
  rw [h.eq_map, Finset.card_map]

private lemma potential_shift (h : Shift z A A') (r : BondIndex A → ℝ) (r' : BondIndex A' → ℝ)
    (hr : ∀ b, r' (shiftBond h b) = r b) (x : A) : regionPotential A' r' (shiftEquiv h x) = regionPotential A r x := by
  have hg : ∀ (ψ : A' → ℝ) b, regionGradFun A' ψ (shiftBond h b) = regionGradFun A (ψ ∘ shiftEquiv h) b := fun ψ b => by
    change ψ (shiftBond h b).upper - ψ (shiftEquiv h b.1.1) = ψ (shiftEquiv h b.upper) - ψ (shiftEquiv h b.1.1)
    rw [shiftBond_upper]
  have key : regionPotential A' r' = regionPotential A r ∘ (shiftEquiv h).symm := by
    have hc : (regionPotential A r ∘ (shiftEquiv h).symm) ∘ shiftEquiv h = regionPotential A r :=
      funext fun u => congrArg (regionPotential A r) ((shiftEquiv h).symm_apply_apply u)
    refine potential_eq A' r' _ (fun ψ hψ => ?_) fun ψ => ?_
    · have h0 : regionGradFun A (ψ ∘ shiftEquiv h) = 0 := funext fun b => by
        rw [← hg, hψ]
        rfl
      have h1 := (potential_spec A r).1 _ h0
      rw [← (shiftEquiv h).sum_comp]
      simpa [Function.comp_def] using h1
    · have h1 := (potential_spec A r).2 (ψ ∘ shiftEquiv h)
      rw [← (shiftBond h).sum_comp]
      simpa only [hg, hr, hc] using h1
  rw [key]
  exact congrArg (regionPotential A r) ((shiftEquiv h).symm_apply_apply x)

/-- The field translated by `z`, `p(· - z)`. -/
@[expose] def shiftField (z : Site) (p : EdgeScalarField Site) : EdgeScalarField Site :=
  fun u => p (u - z)

lemma shiftField_apply (p : EdgeScalarField Site) (u : Site) : shiftField z p (u + z) = p u :=
  congrArg p (add_sub_cancel_right _ _)

private lemma potential_field (h : Shift z A A') (p : EdgeScalarField Site) (x : A) :
    regionPotential A' (edgeValues A' (shiftField z p)) (shiftEquiv h x) = regionPotential A (edgeValues A p) x :=
  potential_shift h _ _ (fun b => congrFun (shiftField_apply p b.1.1.1) (some b.1.2)) x

lemma reconU_shift (h : Shift z A A') (J : ℝ) (p : EdgeScalarField Site) (x : Site) :
    reconU J A' (shiftField z p) (x + z) = reconU J A p x := by
  unfold reconU
  by_cases hx : x ∈ A
  · have h1 := potential_field h p ⟨x, hx⟩
    rw [dite_eq_left ((h x).2 hx), dite_eq_left hx, shiftField_apply]
    exact congrArg (· + J * p x none) h1
  · rw [dite_eq_right (mt (h x).1 hx), dite_eq_right hx]

private lemma boxMean_shift {C C' Q Q' : Finset Site} (hC : Shift z C C') (hQ : Shift z Q Q') (f : C → ℝ) (f' : C' → ℝ)
    (hf : ∀ x, f' (shiftEquiv hC x) = f x) : boxMean Q' f' = boxMean Q f := by
  unfold boxMean
  rw [hQ.card, Finset.sum_filter, Finset.sum_filter, ← (shiftEquiv hC).sum_comp]
  refine congrArg (· / (Q.card : ℝ)) (Finset.sum_congr rfl fun x _ => ?_)
  rw [hf]
  exact if_congr (hQ x.1) rfl rfl

private lemma adjacentB_shift (h : Shift z A A') (h' : Shift z B B') (p : EdgeScalarField Site) :
    adjacentB A' B' (shiftField z p) = adjacentB A B p := by
  unfold adjacentB
  have hf := potential_field (h.union h') p
  rw [boxMean_shift (h.union h') h' _ _ hf, boxMean_shift (h.union h') h _ _ hf]

private lemma pathB_shift {boxes boxes' : Site → Finset Site} {n : Site} (h : ∀ c, Shift z (boxes c) (boxes' (c + n)))
    (p : EdgeScalarField Site) (l : List Site) :
    pathB boxes' (shiftField z p) (l.map (· + n)) = pathB boxes p l := by
  unfold pathB
  rw [← List.map_tail, List.zip_map, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun e _ => adjacentB_shift (h e.1) (h e.2) p)

private lemma stepValues_add (a b n : ℤ) : stepValues (a + n) (b + n) = (stepValues a b).map (· + n) := by
  unfold stepValues
  rw [show b + n - (a + n) = b - a by ring, show a + n - (b + n) = a - b by ring]
  simp only [List.pure_def, List.bind_eq_flatMap, ← List.map_eq_flatMap, add_le_add_iff_right]
  split_ifs
  all_goals
    simp only [List.map_map]
    refine List.map_congr_left fun s _ => ?_
    simp only [Function.comp_apply]
    ring

private lemma boxPath_add (m m' n : Site) : boxPath (m + n) (m' + n) = (boxPath m m').map (· + n) := by
  have e0 : ∀ a b c : ℤ, (![a, b, c] : Site) + n = ![a + n 0, b + n 1, c + n 2] := fun a b c => by
    funext i
    fin_cases i <;> rfl
  unfold boxPath
  simp only [Pi.add_apply, stepValues_add, List.map_cons, List.map_append, List.map_map, List.cons_append,
    Function.comp_def, e0]

lemma lexLT_add (m m' n : Site) : LexLT (m + n) (m' + n) ↔ LexLT m m' := by
  unfold LexLT
  simp only [Pi.add_apply, add_lt_add_iff_right, add_left_inj]

private lemma reconB_shift {boxes boxes' : Site → Finset Site} {n : Site} (h : ∀ c, Shift z (boxes c) (boxes' (c + n)))
    (p : EdgeScalarField Site) (m m' : Site) :
    reconB boxes' (shiftField z p) (m + n) (m' + n) = reconB boxes p m m' := by
  unfold reconB
  simp only [add_left_inj, lexLT_add, boxPath_add, ← List.map_reverse, pathB_shift h]

/-- A term of (16.13) commutes with translations. -/
lemma term_shift {boxes boxes' : Site → Finset Site} {n : Site} (h : ∀ c, Shift z (boxes c) (boxes' (c + n)))
    (J : ℝ) (R R' : Site → Site → ℝ) (p : EdgeScalarField Site) (m m' : Site)
    (hR : ∀ x ∈ boxes m, ∀ y ∈ boxes m', R' (x + z) (y + z) = R x y) :
    meansTerm J boxes' R' (shiftField z p) (m + n) (m' + n) = meansTerm J boxes R p m m' := by
  have e : ∀ F : Site → Site → ℝ, ∑ x ∈ boxes' (m + n), ∑ y ∈ boxes' (m' + n), F x y =
      ∑ x ∈ boxes m, ∑ y ∈ boxes m', F (x + z) (y + z) := fun F => by
    rw [(h m).eq_map, (h m').eq_map, Finset.sum_map]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_map _ _ _
  unfold meansTerm
  rw [reconB_shift h, e, e, e]
  have h1 : ∑ x ∈ boxes m, ∑ y ∈ boxes m', reconU J (boxes' (m + n)) (shiftField z p) (x + z) * R' (x + z) (y + z) *
        reconU J (boxes' (m' + n)) (shiftField z p) (y + z) =
      ∑ x ∈ boxes m, ∑ y ∈ boxes m', reconU J (boxes m) p x * R x y * reconU J (boxes m') p y :=
    Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => by
      rw [reconU_shift (h m), reconU_shift (h m'), hR x hx y hy]
  have h2 : ∑ x ∈ boxes m, ∑ y ∈ boxes m', reconU J (boxes' (m + n)) (shiftField z p) (x + z) * R' (x + z) (y + z) =
      ∑ x ∈ boxes m, ∑ y ∈ boxes m', reconU J (boxes m) p x * R x y :=
    Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => by rw [reconU_shift (h m), hR x hx y hy]
  have h3 : ∑ x ∈ boxes m, ∑ y ∈ boxes m', R' (x + z) (y + z) = ∑ x ∈ boxes m, ∑ y ∈ boxes m', R x y :=
    Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => hR x hx y hy
  rw [h1, h2, h3]

end QD.EllipticClaim
