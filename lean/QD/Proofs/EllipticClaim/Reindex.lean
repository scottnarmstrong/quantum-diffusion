module

public import QD.Defs.M11.Forms
public import QD.Proofs.EllipticClaim.Shift
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# `EllipticClaim`: the objects of an auxiliary cube under a translation of the inputs (§16.3)

The walk, the cube matrix, the shifted resolvent, the remainder `𝓡` and the mass of a cube are carried to those of the translated
cube. With `z = 0` the same statements say that they depend only on the inputs of the cube.
-/

public section

open scoped Matrix

namespace QD.EllipticClaim

/-! ### Reindexed matrices -/

section Reindex

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] {M : ℕ} (e : α ≃ β)

/-- The bijection of the orbital indices induced by a bijection of the sites. -/
@[expose] def orb (M : ℕ) (e : α ≃ β) : α × Fin M ≃ β × Fin M :=
  e.prodCongr (Equiv.refl _)

lemma shiftedArg_reindex (H : Matrix (β × Fin M) (β × Fin M) ℂ) (S : Matrix β β ℝ) (s : ℝ) (z : ℂ) (g : β → ℂ) :
    shiftedArg (H.submatrix (orb M e) (orb M e)) (S.submatrix e e) s z (g ∘ e) =
      (shiftedArg H S s z g).submatrix (orb M e) (orb M e) := by
  have h1 : cplx (S.submatrix e e) *ᵥ (g ∘ e) = (cplx S *ᵥ g) ∘ e := by
    have h : cplx (S.submatrix e e) = (cplx S).submatrix e e := rfl
    rw [h, Matrix.submatrix_mulVec_equiv, Function.comp_assoc, e.self_comp_symm, Function.comp_id]
  have h2 : orbDiag (M := M) ((cplx S *ᵥ g) ∘ e) = (orbDiag (cplx S *ᵥ g)).submatrix (orb M e) (orb M e) :=
    (Matrix.submatrix_diagonal_equiv (fun p : β × Fin M => (cplx S *ᵥ g) p.1) (orb M e)).symm
  unfold shiftedArg
  rw [h1, h2, Matrix.submatrix_sub, Matrix.submatrix_sub]
  change _ = H.submatrix (orb M e) (orb M e) - z • (1 : Matrix (β × Fin M) (β × Fin M) ℂ).submatrix (orb M e) (orb M e) -
    ((1 - s : ℝ) : ℂ) • (orbDiag (cplx S *ᵥ g)).submatrix (orb M e) (orb M e)
  rw [Matrix.submatrix_one_equiv]

lemma shiftedResolvent_reindex (H : Matrix (β × Fin M) (β × Fin M) ℂ) (S : Matrix β β ℝ) (s : ℝ) (z : ℂ) (g : β → ℂ) :
    shiftedResolvent (H.submatrix (orb M e) (orb M e)) (S.submatrix e e) s z (g ∘ e) =
      (shiftedResolvent H S s z g).submatrix (orb M e) (orb M e) := by
  unfold shiftedResolvent
  rw [shiftedArg_reindex, Matrix.inv_submatrix_equiv]

lemma isUpperSolution_reindex (H : Matrix (β × Fin M) (β × Fin M) ℂ) (S : Matrix β β ℝ) (s : ℝ) (z : ℂ) (g : β → ℂ)
    (h : IsUpperSolution H S s z g) :
    IsUpperSolution (H.submatrix (orb M e) (orb M e)) (S.submatrix e e) s z (g ∘ e) := by
  refine ⟨h.1, ⟨?_, fun x => ?_⟩, fun x => h.2.2 (e x)⟩
  · rw [shiftedArg_reindex, Matrix.isUnit_submatrix_equiv]
    exact h.2.1.1
  · rw [shiftedResolvent_reindex]
    exact h.2.1.2 (e x)

lemma transfer_reindex (S : Matrix β β ℝ) (τ : ℝ) (X : Matrix β β ℂ) :
    transfer (S.submatrix e e) τ (X.submatrix e e) = (transfer S τ X).submatrix e e := by
  have h : cplx (S.submatrix e e) = (cplx S).submatrix e e := rfl
  have h1 : (1 : Matrix α α ℂ) = (1 : Matrix β β ℂ).submatrix e e := (Matrix.submatrix_one_equiv e).symm
  have h2 : ∀ Y : Matrix β β ℂ, (τ : ℂ) • Y.submatrix e e = ((τ : ℂ) • Y).submatrix e e := fun _ => rfl
  have h3 : ∀ Y Z : Matrix β β ℂ, Y.submatrix e e + Z.submatrix e e = (Y + Z).submatrix e e := fun _ _ => rfl
  have h4 : ∀ Y Z : Matrix β β ℂ, Y.submatrix e e - Z.submatrix e e = (Y - Z).submatrix e e := fun _ _ => rfl
  unfold transfer
  rw [h, h1, h4, Matrix.submatrix_mul_equiv, h2, h3, Matrix.inv_submatrix_equiv, h2, Matrix.submatrix_mul_equiv, h4]

end Reindex

section Cubes

variable {P P' : Finset Site} {M : ℕ}

lemma slidingTransform_reindex (e : P ≃ P') (Q : Matrix P' P' ℂ) (υ : P' → ℝ) :
    slidingTransform (Q.submatrix e e) (υ ∘ e) = (slidingTransform Q υ).submatrix e e := by
  have h1 : (1 : Matrix P P ℂ) = (1 : Matrix P' P' ℂ).submatrix e e := (Matrix.submatrix_one_equiv e).symm
  have h2 : Matrix.diagonal (fun x => (((υ ∘ e) x : ℝ) : ℂ) - 1) =
      (Matrix.diagonal fun x => ((υ x : ℝ) : ℂ) - 1).submatrix e e :=
    (Matrix.submatrix_diagonal_equiv (fun x => ((υ x : ℝ) : ℂ) - 1) e).symm
  have h3 : ∀ Y Z : Matrix P' P' ℂ, Y.submatrix e e + Z.submatrix e e = (Y + Z).submatrix e e := fun _ _ => rfl
  unfold slidingTransform
  rw [h1, h2, Matrix.submatrix_mul_equiv, h3]

lemma cubeRemainder_reindex (e : P ≃ P') (S : Matrix P' P' ℝ) (Q : Matrix P' P' ℂ) (τ v : ℝ) (g : P' → ℂ)
    (G : Matrix (P' × Fin M) (P' × Fin M) ℂ) :
    cubeRemainder (S.submatrix e e) (Q.submatrix e e) τ v (g ∘ e) (G.submatrix (orb M e) (orb M e)) =
      (cubeRemainder S Q τ v g G).submatrix e e := by
  have h1 : (1 : Matrix P P ℂ) = (1 : Matrix P' P' ℂ).submatrix e e := (Matrix.submatrix_one_equiv e).symm
  have h2 : ∀ (a : ℂ) (Y : Matrix P' P' ℂ), a • Y.submatrix e e = (a • Y).submatrix e e := fun _ _ => rfl
  have h3 : ∀ Y Z : Matrix P' P' ℂ, Y.submatrix e e + Z.submatrix e e = (Y + Z).submatrix e e := fun _ _ => rfl
  have h4 : ∀ Y Z : Matrix P' P' ℂ, Y.submatrix e e - Z.submatrix e e = (Y - Z).submatrix e e := fun _ _ => rfl
  have hS : cplx (S.submatrix e e) = (cplx S).submatrix e e := rfl
  have hm : massRatio (g ∘ e) v = massRatio g v ∘ e := rfl
  have hX : twoRes (G.submatrix (orb M e) (orb M e)) (G.submatrix (orb M e) (orb M e))ᴴ = (twoRes G Gᴴ).submatrix e e := rfl
  unfold cubeRemainder formRemainder symPart slidingComparison comparisonC energyForm
  rw [hm, hX, hS, slidingTransform_reindex e, transfer_reindex e]
  simp only [h1, h2, h3, h4, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, Matrix.inv_submatrix_equiv]

lemma transposeSum_reindex (e : P ≃ P') (T : Matrix P' P' ℂ) : transposeSum (T.submatrix e e) = transposeSum T ∘ e := by
  unfold transposeSum
  rw [Matrix.transpose_submatrix, Matrix.submatrix_mulVec_equiv]
  rfl

end Cubes

/-! ### Translated cubes -/

variable {M : ℕ} {z : Site} {A A' : Finset Site}

lemma cond_bond_translate (c : Cond) (x y : Site) : (translate z c).bond x y = c.bond (x + z) (y + z) := by
  unfold Cond.bond translate
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : ∀ a b : Site, (a + z = b + z + coordVec j) = (a = b + coordVec j) := fun a b => by
    rw [add_right_comm b]
    exact propext (add_left_inj z)
  simp only [h]

lemma walkMatrix_shift (h : Shift z A A') {c c' : Cond} (hc : ∀ x ∈ A, ∀ y ∈ A, c'.bond x y = c.bond (x + z) (y + z)) :
    walkMatrix c' A = (walkMatrix c A').submatrix (shiftEquiv h) (shiftEquiv h) := by
  ext x y
  rw [Matrix.submatrix_apply]
  unfold walkMatrix
  simp only [(shiftEquiv h).injective.eq_iff, shiftEquiv_val]
  have e : A'.erase (x.1 + z) = (A.erase x.1).map (Equiv.addRight z).toEmbedding := by
    rw [Finset.map_erase, ← h.eq_map]
    rfl
  rw [e, Finset.sum_map]
  refine if_congr Iff.rfl ?_ (hc _ x.2 _ y.2)
  exact congrArg _ (Finset.sum_congr rfl fun y' hy' => hc _ x.2 _ (Finset.mem_of_mem_erase hy'))

/-- The bijection of the Brownian directions of a cube with those of its translate. -/
@[expose] def shiftDirection (M : ℕ) (h : Shift z A A') : CubeDirection A M ≃ CubeDirection A' M :=
  Equiv.sumCongr ((shiftEquiv h).prodCongr (Equiv.refl _))
    (Equiv.sumCongr
      (Equiv.prodCongr (Equiv.subtypeEquiv ((shiftEquiv h).prodCongr (Equiv.refl _)) fun _ => Iff.rfl) (Equiv.refl _))
      ((shiftBond h).prodCongr (Equiv.refl _)))

lemma toLattice_shiftDirection (h : Shift z A A') (ι : CubeDirection A M) :
    (shiftDirection M h ι).toLattice = LatticeDirection.shift z ι.toLattice := by
  rcases ι with ⟨x, a⟩ | ⟨p, r⟩ | ⟨b, a, a', r⟩ <;> rfl

private lemma hermPair_reindex {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (f : ι ≃ κ) (p q r t : ι) (w : ℂ) :
    hermPair (f p) (f q) w (f r) (f t) = hermPair p q w r t := by
  unfold hermPair
  simp only [f.injective.eq_iff]

lemma direction_shift (h : Shift z A A') (S : Matrix A' A' ℝ) (ι : CubeDirection A M) :
    (direction S (shiftDirection M h ι)).submatrix (orb M (shiftEquiv h)) (orb M (shiftEquiv h)) =
      direction (S.submatrix (shiftEquiv h) (shiftEquiv h)) ι := by
  ext r t
  rw [Matrix.submatrix_apply]
  rcases ι with ⟨x, a⟩ | ⟨p, im⟩ | ⟨b, a, a', im⟩
  · have e : ∀ u : A × Fin M, (orb M (shiftEquiv h) u = (shiftEquiv h x, a)) = (u = (x, a)) := fun u =>
      propext (show (orb M (shiftEquiv h) u = orb M (shiftEquiv h) (x, a)) ↔ u = (x, a) from
        (orb M (shiftEquiv h)).injective.eq_iff)
    change (if orb M (shiftEquiv h) r = (shiftEquiv h x, a) ∧ orb M (shiftEquiv h) t = (shiftEquiv h x, a) then
        ((√(S (shiftEquiv h x) (shiftEquiv h x) / M) : ℝ) : ℂ) else 0) =
      if r = (x, a) ∧ t = (x, a) then ((√(S (shiftEquiv h x) (shiftEquiv h x) / M) : ℝ) : ℂ) else 0
    simp only [e]
  · exact hermPair_reindex (orb M (shiftEquiv h)) (p.1.1, p.1.2.1) (p.1.1, p.1.2.2) r t _
  · change hermPair (orb M (shiftEquiv h) (b.1.1, a)) ((shiftBond h b).upper, a') _ (orb M (shiftEquiv h) r)
      (orb M (shiftEquiv h) t) = hermPair (b.1.1, a) (b.upper, a') _ r t
    rw [shiftBond_upper]
    exact hermPair_reindex (orb M (shiftEquiv h)) (b.1.1, a) (b.upper, a') r t _

lemma cubeInputOf_shift (h : Shift z A A') {c c' : Cond} {w w' : LatticeDirection M → ℝ}
    (hc : ∀ x ∈ A, ∀ y ∈ A, c'.bond x y = c.bond (x + z) (y + z))
    (hw : ∀ ι : CubeDirection A M, w' ι.toLattice = w (LatticeDirection.shift z ι.toLattice)) (s : ℝ) :
    cubeInputOf c' w' A s =
      (cubeInputOf c w A' s).submatrix (orb M (shiftEquiv h)) (orb M (shiftEquiv h)) := by
  unfold cubeInputOf
  rw [walkMatrix_shift h hc]
  ext r t
  simp only [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.sum_apply]
  rw [← (shiftDirection M h).sum_comp]
  refine congrArg _ (Finset.sum_congr rfl fun ι _ => ?_)
  rw [toLattice_shiftDirection, ← hw, ← direction_shift h]
  rfl

lemma slidingAverage_shift (h : Shift z A A') (ℓ : ℕ) :
    slidingAverage A ℓ = (slidingAverage A' ℓ).submatrix (shiftEquiv h) (shiftEquiv h) := by
  ext x y
  rw [Matrix.submatrix_apply]
  unfold slidingAverage
  have hd : ∀ u v : Site, supDist (u + z) (v + z) = supDist u v := fun u v => by
    unfold supDist
    simp only [Pi.add_apply, add_sub_add_right_eq_sub]
  have hfil : ∀ (Q : Site → Prop) [DecidablePred Q], (A'.filter Q).card = (A.filter fun u => Q (u + z)).card := by
    intro Q _
    rw [h.eq_map, Finset.filter_map, Finset.card_map]
    rfl
  have hcard : (A'.filter fun y' => supDist y' (shiftEquiv h x).1 ≤ ℓ).card =
      (A.filter fun y' => supDist y' x.1 ≤ ℓ).card := by
    rw [hfil]
    refine congrArg Finset.card (Finset.filter_congr fun u _ => ?_)
    change supDist (u + z) (x.1 + z) ≤ ℓ ↔ _
    rw [hd]
  have hxy : supDist (shiftEquiv h y).1 (shiftEquiv h x).1 = supDist y.1 x.1 := hd _ _
  rw [hcard, hxy]

lemma siteValue_shift (h : Shift z A A') (f : A' → ℂ) (x : Site) :
    siteValue (f ∘ shiftEquiv h) x = siteValue f (x + z) := by
  unfold siteValue
  by_cases hx : x ∈ A
  · rw [dite_eq_left hx, dite_eq_left ((h x).2 hx)]
    rfl
  · rw [dite_eq_right hx, dite_eq_right (mt (h x).1 hx)]

lemma matOnSites_shift (h : Shift z A A') (B : Matrix A' A' ℝ) (u v : Site) :
    matOnSites B (u + z) (v + z) = matOnSites (B.submatrix (shiftEquiv h) (shiftEquiv h)) u v := by
  unfold matOnSites
  by_cases hu : u ∈ A
  · by_cases hv : v ∈ A
    · rw [dite_eq_left hu, dite_eq_left hv, dite_eq_left ((h u).2 hu), dite_eq_left ((h v).2 hv)]
      rfl
    · rw [dite_eq_left hu, dite_eq_right hv, dite_eq_left ((h u).2 hu), dite_eq_right (mt (h v).1 hv)]
  · rw [dite_eq_right hu, dite_eq_right (mt (h u).1 hu)]

/-- The remainder `𝓡` of an auxiliary cube is that of the translated cube. -/
lemma auxRemainder_shift (h : Shift z A A') (sol : UpperSolMap M) (E J : ℝ) (ω ω' : Input M)
    (hc : ∀ x ∈ A, ∀ y ∈ A, ω'.1.bond x y = ω.1.bond (x + z) (y + z))
    (hw : ∀ ι : CubeDirection A M, ω'.2 ι.toLattice = ω.2 (LatticeDirection.shift z ι.toLattice))
    (hg : sol ω'.1 A (cubeInputOf ω'.1 ω'.2 A (timeOf J)) =
      sol ω.1 A' (cubeInputOf ω.1 ω.2 A' (timeOf J)) ∘ shiftEquiv h) :
    auxRemainder sol E J ω' A = (auxRemainder sol E J ω A').submatrix (shiftEquiv h) (shiftEquiv h) := by
  set e := shiftEquiv h with he
  set S := walkMatrix ω.1 A' with hS
  set H := cubeInputOf ω.1 ω.2 A' (timeOf J) with hH
  set g := sol ω.1 A' H with hgdef
  set G := shiftedResolvent H S (timeOf J) (auxParam E J) g with hG
  have h1 : walkMatrix ω'.1 A = S.submatrix e e := walkMatrix_shift h hc
  have h2 : cubeInputOf ω'.1 ω'.2 A (timeOf J) = H.submatrix (orb M e) (orb M e) := cubeInputOf_shift h hc hw _
  have h3 : shiftedResolvent (cubeInputOf ω'.1 ω'.2 A (timeOf J)) (walkMatrix ω'.1 A) (timeOf J) (auxParam E J)
      (sol ω'.1 A (cubeInputOf ω'.1 ω'.2 A (timeOf J))) = G.submatrix (orb M e) (orb M e) := by
    rw [hg, h1, h2, shiftedResolvent_reindex]
  have hu : IsUnit (1 + ((tauOf J : ℝ) : ℂ) • (twoRes (G.submatrix (orb M e) (orb M e)) (G.submatrix (orb M e) (orb M e))ᴴ *
      (1 - cplx (S.submatrix e e)))) ↔ IsUnit (1 + ((tauOf J : ℝ) : ℂ) • (twoRes G Gᴴ * (1 - cplx S))) := by
    have hX : twoRes (G.submatrix (orb M e) (orb M e)) (G.submatrix (orb M e) (orb M e))ᴴ = (twoRes G Gᴴ).submatrix e e := rfl
    have hc' : cplx (S.submatrix e e) = (cplx S).submatrix e e := rfl
    have h4 : (1 : Matrix A A ℂ) - (cplx S).submatrix e e = (1 - cplx S).submatrix e e := by
      rw [Matrix.submatrix_sub]
      exact congrArg (· - (cplx S).submatrix e e) (Matrix.submatrix_one_equiv e).symm
    have h5 : ∀ Y : Matrix A' A' ℂ, (1 : Matrix A A ℂ) + ((tauOf J : ℝ) : ℂ) • Y.submatrix e e =
        (1 + ((tauOf J : ℝ) : ℂ) • Y).submatrix e e := fun Y => by
      rw [← Matrix.submatrix_one_equiv e]
      rfl
    rw [hX, hc', h4, Matrix.submatrix_mul_equiv, h5, Matrix.isUnit_submatrix_equiv]
  unfold auxRemainder
  dsimp only
  rw [← hS, ← hH, ← hgdef, ← hG, h3, h1, hg, slidingAverage_shift h, ← he, cubeRemainder_reindex e]
  by_cases hi : IsUnit (1 + ((tauOf J : ℝ) : ℂ) • (twoRes G Gᴴ * (1 - cplx S)))
  · rw [ite_eq_left hi, ite_eq_left (hu.2 hi), Matrix.submatrix_map]
  · rw [ite_eq_right hi, ite_eq_right (mt hu.1 hi), Matrix.submatrix_zero]
    rfl

/-- The centres of the auxiliary cubes move with the translation. -/
lemma shift_auxCube (J : ℝ) (p q : Fin 3 → ℝ) (hq : ∀ i, q i = p i + z i) : Shift z (auxCube J p) (auxCube J q) := by
  intro x
  have h : ∀ i, ⌊q i - ((⌈J ^ (100 : ℝ)⌉₊ : ℝ) - 1) / 2⌋ = ⌊p i - ((⌈J ^ (100 : ℝ)⌉₊ : ℝ) - 1) / 2⌋ + z i := fun i => by
    rw [hq, ← Int.floor_add_intCast, sub_add_eq_add_sub]
  unfold auxCube cubeCenteredAt cube box
  simp only [Finset.mem_Icc, Pi.le_def, Pi.add_apply, h]
  refine and_congr (forall_congr' fun i => ?_) (forall_congr' fun i => ?_) <;> omega

/-- The boxes of a translated partition. -/
lemma shift_latticeBox {t t' n : Site} {L : ℕ} (ht : ∀ i, t' i + L * n i = t i + z i) (m : Site) :
    Shift z (latticeBox t L m) (latticeBox t' L (m + n)) := by
  intro x
  have h : ∀ i, t' i + (L : ℤ) * (m + n) i = t i + L * m i + z i := fun i => by
    rw [Pi.add_apply, mul_add]
    linear_combination ht i
  unfold latticeBox box
  simp only [Finset.mem_Icc, Pi.le_def, Pi.add_apply]
  refine and_congr (forall_congr' fun i => ?_) (forall_congr' fun i => ?_)
  all_goals
    have := h i
    rw [Pi.add_apply] at this
    omega

end QD.EllipticClaim
