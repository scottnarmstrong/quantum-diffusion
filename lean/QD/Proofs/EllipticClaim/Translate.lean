module

public import QD.Proofs.EllipticClaim.Stationary

/-!
# `EllipticClaim`: translation covariance of `B_J` (§16.3)

"Translation permutes the partitions and commutes with the orientation, rounding and clipping rules, so it translates the operator
and mass."
-/

public section

namespace QD.EllipticClaim

variable {M : ℕ} {J E : ℝ} {sol : UpperSolMap M} {ω : Input M}

private lemma pairSum_translate (hM : 0 < M) (hJ : 1 ≤ J) (hsol : IsUpperSolutionChoice (timeOf J) (auxParam E J) sol)
    (hc0 : ∀ x j, 0 ≤ ω.1 x j) (hdeg : ∀ x, ω.1.degree x ≤ 1 / 2) {z t t' n : Site}
    (ht : ∀ i, t' i + (⌈J⌉₊ : ℤ) * n i = t i + z i) (p : EdgeScalarField Site) :
    pairSum J (latticeBox t ⌈J⌉₊) (statBlock sol E J (inputShift z ω) t) p =
      pairSum J (latticeBox t' ⌈J⌉₊) (statBlock sol E J ω t') (shiftField z p) := by
  unfold pairSum
  rw [← finsum_comp_equiv ((Equiv.addRight n).prodCongr (Equiv.addRight n))
    (f := fun mm => meansTerm J (latticeBox t' ⌈J⌉₊) (statBlock sol E J ω t' mm.1 mm.2) (shiftField z p) mm.1 mm.2)]
  refine finsum_congr fun mm => (term_shift (z := z) (n := n) (fun c => shift_latticeBox ht c) J _ _ p mm.1 mm.2
    fun x _ y _ => ?_).symm
  exact statBlock_carried hM hJ hsol hc0 hdeg ht (Or.inr (carries_inputShift _ _ _)) x y

private lemma statQuad_translate (hM : 0 < M) (hJ : 1 ≤ J) (hsol : IsUpperSolutionChoice (timeOf J) (auxParam E J) sol)
    (hc0 : ∀ x j, 0 ≤ ω.1 x j) (hdeg : ∀ x, ω.1.degree x ≤ 1 / 2) (z : Site) (p : EdgeScalarField Site) :
    statQuadB sol E J (inputShift z ω) p = statQuadB sol E J ω (shiftField z p) := by
  set L := ⌈J⌉₊ with hL
  have hL0 : (0 : ℤ) < L := Int.natCast_pos.2 (Nat.ceil_pos.2 (zero_lt_one.trans_le hJ))
  have h1 : diagQ (inputShift z ω).1 p = diagQ ω.1 (shiftField z p) := by
    unfold diagQ
    rw [← finsum_comp_equiv (Equiv.addRight z)
      (f := fun x => (∑ i : Fin 3, ω.1 x i * shiftField z p x (some i) ^ 2) + shiftField z p x none ^ 2)]
    refine finsum_congr fun x => ?_
    simp only [Equiv.coe_addRight, shiftField_apply]
    rfl
  set σ : Site → Site := fun t i => (t i + z i) % L with hσ
  have h2 : ∑ t ∈ partitionTranslates L, pairSum J (latticeBox t L) (statBlock sol E J (inputShift z ω) t) p =
      ∑ t ∈ partitionTranslates L, pairSum J (latticeBox t L) (statBlock sol E J ω t) (shiftField z p) := by
    have hmem : ∀ t : Site, t ∈ partitionTranslates L ↔ ∀ i, 0 ≤ t i ∧ t i < L := fun t => by
      unfold partitionTranslates
      simp only [Fintype.mem_piFinset, Finset.mem_Ico]
    have hmod : ∀ w : Site, (fun i => w i % (L : ℤ)) ∈ partitionTranslates L := fun w =>
      (hmem _).2 fun i => ⟨Int.emod_nonneg _ hL0.ne', Int.emod_lt_of_pos _ hL0⟩
    have hself : ∀ t ∈ partitionTranslates L, ∀ i, t i % (L : ℤ) = t i := fun t ht i =>
      Int.emod_eq_of_lt ((hmem t).1 ht i).1 ((hmem t).1 ht i).2
    refine Finset.sum_nbij' σ (fun t i => (t i - z i) % L) (fun t _ => hmod _) (fun t _ => hmod _)
      (fun t ht => ?_) (fun t ht => ?_) fun t _ => ?_
    · funext i
      simp only [hσ]
      rw [Int.emod_sub_emod, add_sub_cancel_right]
      exact hself t ht i
    · funext i
      simp only [hσ]
      rw [Int.emod_add_emod, sub_add_cancel]
      exact hself t ht i
    · exact pairSum_translate hM hJ hsol hc0 hdeg (n := fun i => (t i + z i) / L)
        (fun i => Int.emod_add_mul_ediv (t i + z i) L) p
  change diagQ (inputShift z ω).1 p + J ^ (-2 : ℝ) * ((L : ℝ) ^ 3)⁻¹ *
      (∑ t ∈ partitionTranslates L, pairSum J (latticeBox t L) (statBlock sol E J (inputShift z ω) t) p) =
    diagQ ω.1 (shiftField z p) + J ^ (-2 : ℝ) * ((L : ℝ) ^ 3)⁻¹ *
      ∑ t ∈ partitionTranslates L, pairSum J (latticeBox t L) (statBlock sol E J ω t) (shiftField z p)
  rw [h1, h2]

lemma stat_translate (hM : 0 < M) (hJ : 1 ≤ J) (hsol : IsUpperSolutionChoice (timeOf J) (auxParam E J) sol)
    (hc0 : ∀ x j, 0 ≤ ω.1 x j) (hdeg : ∀ x, ω.1.degree x ≤ 1 / 2) (z x : Site) :
    (∀ a y b, statKernel sol E J (inputShift z ω) x a y b = statKernel sol E J ω (x + z) a (y + z) b) ∧
      auxMass sol E J (inputShift z ω) x = auxMass sol E J ω (x + z) := by
  refine ⟨fun a y b => ?_, auxMass_carried hM hJ hsol hc0 hdeg (carries_inputShift _ _ _)⟩
  have hunit : ∀ (w : Site) (d : Option (Fin 3)), shiftField z (unitField w d) = unitField (w + z) d := by
    intro w d
    funext u c
    unfold shiftField unitField
    exact if_congr (and_congr_left' sub_eq_iff_eq_add) rfl rfl
  have hadd : ∀ p q : EdgeScalarField Site, shiftField z (p + q) = shiftField z p + shiftField z q := fun _ _ => rfl
  have hsub : ∀ p q : EdgeScalarField Site, shiftField z (p - q) = shiftField z p - shiftField z q := fun _ _ => rfl
  unfold statKernel statFormB polarize
  rw [statQuad_translate hM hJ hsol hc0 hdeg, statQuad_translate hM hJ hsol hc0 hdeg, hadd, hsub, hunit, hunit]

end QD.EllipticClaim
