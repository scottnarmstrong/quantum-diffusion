module

public import QD.Proofs.M9Smoothing.Det
public import QD.Proofs.M9Smoothing.Prob

/-!
# The conclusion for the law of the coordinates

Given the energies of Lemma 14.11, the locality of Lemma 14.10(i) on a set of pairs and the probability of the real event:
outside a set of coordinates of probability `n^{-D_out}` the antisymmetric part of the continuation is at most `J₊^{-γ₂}`
(proof of Lemma 14.12).
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory QD.Lib.Smooth QD.Lib.PairIncrement QD.Lib.CoordLaw QD.Lib.CubeBlocks
open scoped Matrix ComplexConjugate ComplexOrder NNReal Matrix.Norms.L2Operator
open QD.Lib.Smooth hiding sq

namespace QD.M9Smoothing

/-- The exceptional set of coordinates. -/
def Exc {a0 : Fin 3 → ℤ} {n M : ℕ} (S : Matrix (cube a0 n) (cube a0 n) ℝ) (J E : ℝ) (𝒢 : Finpartition (cube a0 n))
    (Cpoly Cfac ε b t0 : ℝ) : Set (CubeDirection (cube a0 n) M → ℝ) :=
  (B2 S J E 𝒢 Cpoly Cfac ε)ᶜ ∪ {v | t0 < ‖Yv S J E 𝒢 Cpoly Cfac ε b v‖}

lemma measurableSet_Exc {a0 : Fin 3 → ℤ} {n M L : ℕ} {S : Matrix (cube a0 n) (cube a0 n) ℝ} {J E b ε cstar : ℝ}
    {𝒢 : Finpartition (cube a0 n)} {Cpoly Cfac : ℝ} (h : Run S M L J E b ε cstar) (t0 : ℝ) :
    MeasurableSet (Exc (M := M) S J E 𝒢 Cpoly Cfac ε b t0) :=
  (measurableSet_B2 h).compl.union (measurableSet_lt measurable_const (measurable_matOpNorm (measM_Yv h)))

/-- The probability of the exceptional set. -/
lemma measure_Exc_le {a0 : Fin 3 → ℤ} {n M : ℕ} {S : Matrix (cube a0 n) (cube a0 n) ℝ} {Jm Jp E ε cstar : ℝ}
    {𝒢 : Finpartition (cube a0 n)} {Cpoly Cfac : ℝ} (hz : Sizes Jm Jp n)
    (hrun : Run S M ⌈Jm ^ 10⌉₊ Jm E (smoothingRatio Jm Jp) ε cstar) (t : ℝ≥0)
    {γ e0 K A1 A2 : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {q : ℕ} (hq : Odd q) (e00 : 0 ≤ e0)
    (hK : K = 4 * (2 * (5 * 10 ^ 7) ^ 2 * e0 * (15 ^ 3 * (16 / cstar)) + 41472))
    (hA1 : A1 = (2 * (q : ℝ) ^ 2 * K) ^ q) (hA2 : A2 = 2 * (q : ℝ) ^ 2 * (8 ^ (2 * q - 2) * 256) * 6)
    (henergy : Energy S M Jm E 𝒢 Cpoly Cfac ε (smoothingRatio Jm Jp) (e0 * Jp ^ (-(5 * γ))))
    {cN D' b' Dout : ℝ}
    (hμB : (coordLaw (cube a0 n) M t).real (Bset S Jm E 𝒢 Cpoly Cfac ε)ᶜ ≤ (n : ℝ) ^ (-D'))
    (hloc : ∀ M0 : Set ((CubeDirection (cube a0 n) M → ℝ) × (CubeDirection (cube a0 n) M → ℝ)), MeasurableSet M0 →
      (∀ z ∈ M0, ¬ LocAll S ⌈Jm ^ 10⌉₊ Jm E 𝒢 Cpoly Cfac ε ((n : ℝ) ^ (-(100 : ℝ))) z) →
      ((coordLaw (cube a0 n) M t).prod (coordLaw (cube a0 n) M t)).real M0 ≤
        (n : ℝ) ^ (cN - D') + (n : ℝ) ^ (-D'))
    (hn2 : (n : ℝ) ≤ Jp ^ b') (hb' : 0 < b') (hqD : Dout + 4 < 5 * γ * q / (2 * b'))
    (hD : 7 + max 3 cN + q + |Dout| ≤ D') (hbig : A1 + A2 + 2 ≤ n) :
    (coordLaw (cube a0 n) M t).real (Exc S Jm E 𝒢 Cpoly Cfac ε (smoothingRatio Jm Jp) (Jp ^ (-(5 * γ / 4)))) ≤
      (n : ℝ) ^ (-Dout) := by
  set μ := coordLaw (cube a0 n) M t with hμ
  have : IsProbabilityMeasure μ := by
    rw [hμ]
    unfold coordLaw
    infer_instance
  have Jp1 := hz.Jp1
  have n1 := hz.n1
  have n0 : (0 : ℝ) < n := by linarith only [n1]
  have β0 : 0 ≤ (n : ℝ) ^ (-D') := Real.rpow_nonneg n0.le _
  have hbp0 := hz.bp0
  have hbpn := hz.bpn
  have hBm : MeasurableSet (Bset (M := M) S Jm E 𝒢 Cpoly Cfac ε) := (measurableSet_Bset hrun).1
  have hμB' : μ.real (B2 S Jm E 𝒢 Cpoly Cfac ε)ᶜ ≤ 2 * (n : ℝ) ^ (-D') := by
    have e1 : (B2 (M := M) S Jm E 𝒢 Cpoly Cfac ε)ᶜ =
        (Bset S Jm E 𝒢 Cpoly Cfac ε)ᶜ ∪ sigma ⁻¹' (Bset S Jm E 𝒢 Cpoly Cfac ε)ᶜ := by
      rw [B2, Set.compl_inter, Set.preimage_compl]
    have e2 : μ.real (sigma ⁻¹' (Bset S Jm E 𝒢 Cpoly Cfac ε)ᶜ) = μ.real (Bset S Jm E 𝒢 Cpoly Cfac ε)ᶜ :=
      (measurePreserving_sigma t).measureReal_preimage hBm.compl.nullMeasurableSet
    rw [e1]
    refine (measureReal_union_le _ _).trans ?_
    rw [e2]
    linarith only [hμB]
  have hN3 : ((cube a0 n).card : ℝ) = (n : ℝ) ^ 3 := by
    have e1 : ∀ i : Fin 3, (a0 i + n + 1 - (a0 i + 1)).toNat = n := fun i => by omega
    rw [cube, card_box_eq]
    simp only [e1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hparts_le : ((blocks a0 n ⌈Jm ^ 10⌉₊).parts.card : ℝ) ≤ (n : ℝ) ^ 3 := by
    rw [← hN3]
    exact_mod_cast card_blocks_le
  have K0 : 0 ≤ K := by
    have h1 : 0 ≤ 16 / cstar := div_nonneg (by norm_num) hrun.frame.cs0.le
    rw [hK]
    exact mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) e00)
      (mul_nonneg (by norm_num) h1)) (by norm_num))
  have A10 : 0 ≤ A1 := by
    rw [hA1]
    exact pow_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) K0) _
  have A20 : 0 ≤ A2 := by
    rw [hA2]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
      (mul_nonneg (pow_nonneg (by norm_num) _) (by norm_num))) (by norm_num)
  have e_nonneg : 0 ≤ e0 * Jp ^ (-(5 * γ)) := mul_nonneg e00 (Real.rpow_nonneg (by linarith only [Jp1]) _)
  have hBad := badSet_le (β := (n : ℝ) ^ (-D')) (lam := (n : ℝ) ^ (cN - D') + (n : ℝ) ^ (-D'))
    (δ := (n : ℝ) ^ (-(100 : ℝ))) (e := e0 * Jp ^ (-(5 * γ))) (κ := K * Jp ^ (-(5 * γ))) hrun t hμB' hloc hz.J8
    hz.L6 (Real.rpow_nonneg n0.le _) e_nonneg henergy (by
      rw [hK]
      exact kappa_le (c := cstar) (e := e0) (γ := γ) (N := ((cube a0 n).card : ℝ)) (b := smoothingRatio Jm Jp)
        n1 Jp1 hz.h80 hγ1 hN3 hparts_le hbp0 hbpn)
  have htail := tail_Yv hrun t hq (Jp := Jp) (γ := γ) (K := K) (κ := K * Jp ^ (-(5 * γ))) (cN := cN) Jp1 n1 K0 rfl β0
    (show (n : ℝ) ^ (cN - D') + (n : ℝ) ^ (-D') = (n : ℝ) ^ cN * (n : ℝ) ^ (-D') + (n : ℝ) ^ (-D') by
      rw [sub_eq_add_neg, Real.rpow_add n0]) hBad
  rw [← hA1, show 2 * (q : ℝ) ^ 2 * (8 ^ (2 * q - 2) * 256) * 6 = A2 from hA2.symm] at htail
  refine (measureReal_union_le _ _).trans ((add_le_add hμB' htail).trans ?_)
  exact tail_le n1 Jp1 hz.h80 hn2 hb' hγ0 hγ1 hqD hD A10 A20 hbig

/-- Outside the exceptional set the continuation exists and its antisymmetric part is small. -/
lemma antisymm_of_not_Exc (hmaj : QD.M1Majorization.Stmt) {a0 : Fin 3 → ℤ} {n M : ℕ} [Nonempty (cube a0 n)]
    {cstar : ℝ} (hc0 : 0 < cstar) (hc12 : cstar ≤ 1 / 12) (hbox : IsBox (cube a0 n)) (c : Cond)
    (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M) {Jm Jp E ε : ℝ}
    {𝒢 : Finpartition (cube a0 n)} {Cpoly Cfac : ℝ} (hz : Sizes Jm Jp n)
    (hrun : Run (walkMatrix c (cube a0 n)) M ⌈Jm ^ 10⌉₊ Jm E (smoothingRatio Jm Jp) ε cstar)
    {γ γ₂ : ℝ} (hγ0 : 0 < γ) (h2 : γ₂ ≤ γ) (hJ5 : (5 : ℝ) ^ (4 / γ) ≤ Jm)
    {v : CubeDirection (cube a0 n) M → ℝ}
    (hv : v ∉ Exc (walkMatrix c (cube a0 n)) Jm E 𝒢 Cpoly Cfac ε (smoothingRatio Jm Jp) (Jp ^ (-(5 * γ / 4))))
    {g : cube a0 n → ℂ}
    (hg : IsPositiveBranch (coordMatrix (walkMatrix c (cube a0 n)) v) (walkMatrix c (cube a0 n)) (timeOf Jm) E g) :
    let S := walkMatrix c (cube a0 n)
    let G := shiftedResolvent (coordMatrix S v) S (timeOf Jm) (E : ℂ) g
    let F := continuedTransfer S Jm Jp (twoRes G Gᴴ)
    IsUnit (1 - ((timeOf Jp - timeOf Jm : ℝ) : ℂ) • (twoRes G Gᴴ * cplx S)) ∧
      matOpNorm (F - Fᵀ) ≤ Jp ^ (-γ₂) := by
  rw [Exc, Set.mem_union, not_or, Set.mem_compl_iff, not_not] at hv
  exact antisymm_of_small hmaj hc0 hc12 hbox c hc hdeg hM hz hrun hv.1 hγ0 h2 hJ5 (not_lt.1 hv.2) hg

/-- One instance: the probability that the continuation fails or its antisymmetric part is large. -/
lemma instance_le (hmaj : QD.M1Majorization.Stmt) {a0 : Fin 3 → ℤ} {n M : ℕ} [Nonempty (cube a0 n)]
    {cstar : ℝ} (hc0 : 0 < cstar) (hc12 : cstar ≤ 1 / 12) (hbox : IsBox (cube a0 n)) (c : Cond)
    (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M) {Jm Jp E ε : ℝ}
    {𝒢 : Finpartition (cube a0 n)} {Cpoly Cfac : ℝ} (hz : Sizes Jm Jp n)
    (hrun : Run (walkMatrix c (cube a0 n)) M ⌈Jm ^ 10⌉₊ Jm E (smoothingRatio Jm Jp) ε cstar)
    {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W)
    {γ γ₂ e0 K A1 A2 cN D' b' Dout : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (h2 : γ₂ ≤ γ) (hJ5 : (5 : ℝ) ^ (4 / γ) ≤ Jm)
    {q : ℕ} (hq : Odd q) (e00 : 0 ≤ e0)
    (hK : K = 4 * (2 * (5 * 10 ^ 7) ^ 2 * e0 * (15 ^ 3 * (16 / cstar)) + 41472))
    (hA1 : A1 = (2 * (q : ℝ) ^ 2 * K) ^ q) (hA2 : A2 = 2 * (q : ℝ) ^ 2 * (8 ^ (2 * q - 2) * 256) * 6)
    (henergy : Energy (walkMatrix c (cube a0 n)) M Jm E 𝒢 Cpoly Cfac ε (smoothingRatio Jm Jp)
      (e0 * Jp ^ (-(5 * γ))))
    (hn2 : (n : ℝ) ≤ Jp ^ b') (hb' : 0 < b') (hqD : Dout + 4 < 5 * γ * q / (2 * b'))
    (hD : 7 + max 3 cN + q + |Dout| ≤ D') (hbig : A1 + A2 + 2 ≤ n)
    (hreal : P {ω | ¬ ∃ g, Real₀ (walkMatrix c (cube a0 n)) Jm E 𝒢 n Cpoly Cfac ε
        (coordMatrix (walkMatrix c (cube a0 n)) fun ι => W ι.toLattice (timeOf Jm).toNNReal ω) g} ≤
      ENNReal.ofReal ((n : ℝ) ^ (-D')))
    (hloc : ∀ M0 : Set ((CubeDirection (cube a0 n) M → ℝ) × (CubeDirection (cube a0 n) M → ℝ)), MeasurableSet M0 →
      (∀ z ∈ M0, ¬ LocAll (walkMatrix c (cube a0 n)) ⌈Jm ^ 10⌉₊ Jm E 𝒢 Cpoly Cfac ε ((n : ℝ) ^ (-(100 : ℝ))) z) →
      ((coordLaw (cube a0 n) M (timeOf Jm).toNNReal).prod
          (coordLaw (cube a0 n) M (timeOf Jm).toNNReal)).real M0 ≤ (n : ℝ) ^ (cN - D') + (n : ℝ) ^ (-D')) :
    P {ω | ¬ ∀ g : cube a0 n → ℂ, IsPositiveBranch
          (hermitianBM (walkMatrix c (cube a0 n)) W (timeOf Jm).toNNReal ω) (walkMatrix c (cube a0 n))
          (timeOf Jm) E g →
        let G := shiftedResolvent (hermitianBM (walkMatrix c (cube a0 n)) W (timeOf Jm).toNNReal ω)
          (walkMatrix c (cube a0 n)) (timeOf Jm) (E : ℂ) g
        let F := continuedTransfer (walkMatrix c (cube a0 n)) Jm Jp (twoRes G Gᴴ)
        IsUnit (1 - ((timeOf Jp - timeOf Jm : ℝ) : ℂ) • (twoRes G Gᴴ * cplx (walkMatrix c (cube a0 n)))) ∧
        matOpNorm (F - Fᵀ) ≤ Jp ^ (-γ₂)} ≤ ENNReal.ofReal ((n : ℝ) ^ (-Dout)) := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ≥0, t = (timeOf Jm).toNNReal := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : Ω → CubeDirection (cube a0 n) M → ℝ, w = fun ω ι => W ι.toLattice t ω := ⟨_, rfl⟩
  have hPm := hW.1
  have hwm : Measurable w := hw ▸ (map_coords (Λ := cube a0 n) hW t).1
  have hwl : P.map w = coordLaw (cube a0 n) M t := hw ▸ (map_coords (Λ := cube a0 n) hW t).2
  have hcoord : ∀ ω, hermitianBM (walkMatrix c (cube a0 n)) W (timeOf Jm).toNNReal ω =
      coordMatrix (walkMatrix c (cube a0 n)) (w ω) := fun ω => by
    rw [hw, ht]
    rfl
  have hBm : MeasurableSet (Bset (M := M) (walkMatrix c (cube a0 n)) Jm E 𝒢 Cpoly Cfac ε) :=
    (measurableSet_Bset hrun).1
  have hμB : (coordLaw (cube a0 n) M t).real (Bset (walkMatrix c (cube a0 n)) Jm E 𝒢 Cpoly Cfac ε)ᶜ ≤
      (n : ℝ) ^ (-D') := by
    refine ENNReal.toReal_le_of_le_ofReal (Real.rpow_nonneg (Nat.cast_nonneg _) _) ?_
    rw [← hwl, Measure.map_apply hwm hBm.compl]
    refine le_trans (measure_mono fun ω hω => ?_) hreal
    rintro ⟨g, hg⟩
    rw [← ht] at hg
    refine hω ?_
    change Good _ _ _ _ _ _ _ _ (coordMatrix (walkMatrix c (cube a0 n)) (w ω))
    rw [hw]
    exact (good_of_real hrun.ctx hg).1
  rw [← ht] at hloc
  have hfinal := measure_Exc_le hz hrun t hγ0.le hγ1 hq e00 hK hA1 hA2 henergy hμB hloc hn2 hb' hqD hD hbig
  have hgoal : (coordLaw (cube a0 n) M t) (Exc (walkMatrix c (cube a0 n)) Jm E 𝒢 Cpoly Cfac ε
      (smoothingRatio Jm Jp) (Jp ^ (-(5 * γ / 4)))) ≤ ENNReal.ofReal ((n : ℝ) ^ (-Dout)) := by
    have : IsProbabilityMeasure (coordLaw (cube a0 n) M t) := by
      unfold coordLaw
      infer_instance
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal hfinal
  rw [← hwl, Measure.map_apply hwm (measurableSet_Exc hrun _)] at hgoal
  refine le_trans (measure_mono fun ω hω => ?_) hgoal
  by_contra hcon
  apply hω
  intro g hg
  simp only [hcoord] at hg ⊢
  exact antisymm_of_not_Exc hmaj hc0 hc12 hbox c hc hdeg hM hz hrun hγ0 h2 hJ5 hcon hg

end QD.M9Smoothing
