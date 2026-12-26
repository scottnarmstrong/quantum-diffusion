module

public import QD.Proofs.M9Smoothing.Core
public import QD.Proofs.M9Smoothing.Numbers

/-!
# The bad pairs and the tail of `‖Y‖`

"`P[∑_Ω (Y - Y^{(Ω)})² ≰ C J₊^{-5γ₂}] ≤ ...`", the trace moment and Markov's inequality
(proof of Lemma 14.12), for the Gaussian law of the coordinates.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory QD.Lib.Smooth QD.Lib.PairIncrement QD.Lib.CoordLaw QD.Lib.CubeBlocks
open scoped Matrix ComplexConjugate ComplexOrder NNReal Matrix.Norms.L2Operator
open QD.Lib.Smooth hiding sq

namespace QD.M9Smoothing

variable {a0 : Fin 3 → ℤ} {n M L : ℕ} {S : Matrix (cube a0 n) (cube a0 n) ℝ} {J E b ε cstar : ℝ}
  {𝒢 : Finpartition (cube a0 n)} {Cpoly Cfac : ℝ}

/-- The pairs on which `∑_Ω (Y - Y^{(Ω)})² ≤ κ` fails. -/
def BadSet (S : Matrix (cube a0 n) (cube a0 n) ℝ) (M L : ℕ) (J E : ℝ) (𝒢 : Finpartition (cube a0 n))
    (Cpoly Cfac ε b κ : ℝ) : Set ((CubeDirection (cube a0 n) M → ℝ) × (CubeDirection (cube a0 n) M → ℝ)) :=
  {z | ¬ ((κ : ℂ) • (1 : Matrix (cube a0 n) (cube a0 n) ℂ) -
    repSq (grp a0 n L) (Yv S J E 𝒢 Cpoly Cfac ε b) (blocks a0 n L).parts z).PosSemidef}

lemma measurableSet_BadSet (h : Run S M L J E b ε cstar) (κ : ℝ) :
    MeasurableSet (BadSet S M L J E 𝒢 Cpoly Cfac ε b κ) := by
  have hYm : MeasM (Yv (M := M) S J E 𝒢 Cpoly Cfac ε b) := measM_Yv h
  have h' : MeasM fun z => (κ : ℂ) • (1 : Matrix (cube a0 n) (cube a0 n) ℂ) -
      repSq (grp (M := M) a0 n L) (Yv S J E 𝒢 Cpoly Cfac ε b) (blocks a0 n L).parts z := by
    refine (measM_const _).sub fun i j => ?_
    have e1 : ∀ z, repSq (grp (M := M) a0 n L) (Yv S J E 𝒢 Cpoly Cfac ε b) (blocks a0 n L).parts z i j =
        ∑ Q ∈ (blocks a0 n L).parts, (repDiff (grp (M := M) a0 n L) (Yv S J E 𝒢 Cpoly Cfac ε b) Q z *
          repDiff (grp (M := M) a0 n L) (Yv S J E 𝒢 Cpoly Cfac ε b) Q z) i j :=
      fun z => by rw [repSq, Matrix.sum_apply]
    simp only [e1]
    exact Finset.measurable_sum _ fun Q _ =>
      (measEntries_repDiff _ hYm Q).mul (measEntries_repDiff _ hYm Q) i j
  exact (measurableSet_posSemidef h').compl

/-- The probability of the bad pairs. -/
lemma badSet_le (h : Run S M L J E b ε cstar) (t : ℝ≥0) {β lam δ e κ : ℝ}
    (hμ : (coordLaw (cube a0 n) M t).real (B2 S J E 𝒢 Cpoly Cfac ε)ᶜ ≤ 2 * β)
    (hloc : ∀ M0 : Set ((CubeDirection (cube a0 n) M → ℝ) × (CubeDirection (cube a0 n) M → ℝ)),
      MeasurableSet M0 → (∀ z ∈ M0, ¬ LocAll S L J E 𝒢 Cpoly Cfac ε δ z) →
      ((coordLaw (cube a0 n) M t).prod (coordLaw (cube a0 n) M t)).real M0 ≤ lam)
    (hJL : J ^ (8 : ℝ) ≤ L) (hLJ : 6 * (L : ℝ) ≤ 12 * J ^ (10 : ℝ)) (hδ : 0 ≤ δ) (he : 0 ≤ e)
    (hen : Energy S M J E 𝒢 Cpoly Cfac ε b e)
    (hκ : 4 * (2 * (5 * 10 ^ 7) ^ 2 * e * (15 ^ 3 * (16 / cstar)) +
        2 * (blocks a0 n L).parts.card * (δ * (16 + 32 * (1 + (cube a0 n).card) ^ 2 / b)) ^ 2) ≤ κ) :
    ((coordLaw (cube a0 n) M t).prod (coordLaw (cube a0 n) M t)).real (BadSet S M L J E 𝒢 Cpoly Cfac ε b κ) ≤
      2 * β + (blocks a0 n L).parts.card * (2 * β) + lam := by
  set μ := coordLaw (cube a0 n) M t with hμdef
  have : IsProbabilityMeasure μ := by
    rw [hμdef]
    unfold coordLaw
    infer_instance
  set parts := (blocks a0 n L).parts with hparts
  set B' := B2 (M := M) S J E 𝒢 Cpoly Cfac ε with hB'
  set Bad := BadSet S M L J E 𝒢 Cpoly Cfac ε b κ with hBad
  have hB'm : MeasurableSet B' := measurableSet_B2 h
  have hBadm : MeasurableSet Bad := measurableSet_BadSet h κ
  set R := fun Q (z : (CubeDirection (cube a0 n) M → ℝ) × (CubeDirection (cube a0 n) M → ℝ)) =>
    replaceCoords Q z.1 z.2 with hR
  have hRmp : ∀ Q ∈ parts, MeasurePreserving (R Q) (μ.prod μ) μ := by
    intro Q hQ
    have h := (measurePreserving_fst (μ := μ) (ν := μ)).comp
      (measurePreserving_swapOn (ν := fun _ : CubeDirection (cube a0 n) M => gaussianReal 0 t)
        (fun ι => grp a0 n L ι = Q))
    have e1 : R Q = Prod.fst ∘ swapOn (fun ι => grp a0 n L ι = Q) := by
      funext z
      exact (mix_grp hQ z.1 z.2).symm
    rw [e1]
    exact h
  set M0 := Bad ∩ (Prod.fst ⁻¹' B') ∩ ⋂ Q ∈ parts, R Q ⁻¹' B' with hM0def
  have hM0m : MeasurableSet M0 := by
    refine (hBadm.inter (measurable_fst hB'm)).inter (MeasurableSet.biInter parts.countable_toSet fun Q hQ => ?_)
    exact (hRmp Q hQ).measurable hB'm
  have hsub : Bad ⊆ (Prod.fst ⁻¹' B'ᶜ ∪ ⋃ Q ∈ parts, R Q ⁻¹' B'ᶜ) ∪ M0 := by
    intro z hz
    by_cases h1 : z.1 ∈ B'
    · by_cases h2 : ∀ Q ∈ parts, R Q z ∈ B'
      · exact Or.inr ⟨⟨hz, h1⟩, Set.mem_iInter₂.2 h2⟩
      · push Not at h2
        obtain ⟨Q, hQ, h3⟩ := h2
        exact Or.inl (Or.inr (Set.mem_iUnion₂.2 ⟨Q, hQ, h3⟩))
    · exact Or.inl (Or.inl h1)
  have m1 : (μ.prod μ).real (Prod.fst ⁻¹' B'ᶜ) ≤ 2 * β := by
    rw [(measurePreserving_fst (μ := μ) (ν := μ)).measureReal_preimage hB'm.compl.nullMeasurableSet]
    exact hμ
  have m2 : (μ.prod μ).real (⋃ Q ∈ parts, R Q ⁻¹' B'ᶜ) ≤ parts.card * (2 * β) := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun Q hQ => ?_
    rw [(hRmp Q hQ).measureReal_preimage hB'm.compl.nullMeasurableSet]
    exact hμ
  have m3 : (μ.prod μ).real M0 ≤ lam := by
    refine hloc M0 hM0m fun z hz hl => hz.1.1 ?_
    exact posSemidef_repSq h (e := e) hJL hLJ hδ he hen hκ hz.1.2 (fun Q hQ => Set.mem_iInter₂.1 hz.2 Q hQ) hl
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add ?_ m3))
  exact (measureReal_union_le _ _).trans (add_le_add m1 m2)

/-- The tail of `‖Y‖`: the trace moment of order `2q` and Markov's inequality. -/
lemma tail_Yv (h : Run S M L J E b ε cstar) (t : ℝ≥0) {q : ℕ} (hq : Odd q) {Jp γ K κ β cN lam : ℝ}
    (Jp1 : 1 ≤ Jp) (n1 : (1 : ℝ) ≤ n) (hK : 0 ≤ K) (hκ : κ = K * Jp ^ (-(5 * γ))) (β0 : 0 ≤ β)
    (hlam : lam = (n : ℝ) ^ cN * β + β)
    (hBad : ((coordLaw (cube a0 n) M t).prod (coordLaw (cube a0 n) M t)).real
        (BadSet S M L J E 𝒢 Cpoly Cfac ε b κ) ≤ 2 * β + (blocks a0 n L).parts.card * (2 * β) + lam) :
    (coordLaw (cube a0 n) M t).real {v | Jp ^ (-(5 * γ / 4)) < ‖Yv S J E 𝒢 Cpoly Cfac ε b v‖} ≤
      (2 * (q : ℝ) ^ 2 * K) ^ q * (n : ℝ) ^ 3 * Jp ^ (-(5 * γ * q / 2)) +
        2 * (q : ℝ) ^ 2 * (8 ^ (2 * q - 2) * 256) * 6 * (n : ℝ) ^ 6 * (n : ℝ) ^ (max 3 cN) * β *
          (Jp ^ (-(5 * γ * q / 2)))⁻¹ := by
  set μ := coordLaw (cube a0 n) M t with hμdef
  have : IsProbabilityMeasure μ := by
    rw [hμdef]
    unfold coordLaw
    infer_instance
  have Jp0 : 0 < Jp := by linarith only [Jp1]
  have n0 : (0 : ℝ) < n := by linarith only [n1]
  have q0 : 0 < q := hq.pos
  set parts := (blocks a0 n L).parts with hparts
  have hN3 : ((cube a0 n).card : ℝ) = (n : ℝ) ^ 3 := by
    have e1 : ∀ i : Fin 3, (a0 i + n + 1 - (a0 i + 1)).toNat = n := fun i => by omega
    rw [cube, card_box_eq]
    simp only [e1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hparts_le : (parts.card : ℝ) ≤ (n : ℝ) ^ 3 := by
    rw [← hN3]
    exact_mod_cast card_blocks_le
  set Y := Yv (M := M) S J E 𝒢 Cpoly Cfac ε b with hYdef
  have hYm : MeasM Y := measM_Yv h
  obtain ⟨hYh, hYn, hYo⟩ := Yv_props (𝒢 := 𝒢) (Cpoly := Cpoly) (Cfac := Cfac) h
  have κ0 : 0 ≤ κ := hκ ▸ mul_nonneg hK (Real.rpow_nonneg Jp0.le _)
  have hBadm := measurableSet_BadSet (𝒢 := 𝒢) (Cpoly := Cpoly) (Cfac := Cfac) h κ
  have hmom := integral_trace_pow_le (ν := fun _ : CubeDirection (cube a0 n) M => gaussianReal 0 t)
    (grp a0 n L) (Y := Y) (C := 8) (p := q) hYm hYh hYn hq (σ := sigma) (measurePreserving_sigma t) hYo parts
    (fun ι => (blocks a0 n L).part_mem.2 ι.root.site.2) κ0 hBadm (fun z hz => not_not.1 hz)
  set u : ℝ := Jp ^ (-(5 * γ * q / 2)) with hu
  have u0 : 0 < u := Real.rpow_pos_of_pos Jp0 _
  set t0 : ℝ := Jp ^ (-(5 * γ / 4)) with ht0
  have t00 : 0 < t0 := Real.rpow_pos_of_pos Jp0 _
  have ht0u : t0 ^ (2 * q) = u := by
    rw [ht0, hu, ← Real.rpow_natCast, ← Real.rpow_mul Jp0.le]
    congr 1
    push_cast
    ring
  have hκu : κ ^ q = K ^ q * u ^ 2 := by
    rw [hκ, mul_pow, hu, ← Real.rpow_natCast (Jp ^ (-(5 * γ))), ← Real.rpow_mul Jp0.le,
      ← Real.rpow_natCast (Jp ^ (-(5 * γ * q / 2))), ← Real.rpow_mul Jp0.le]
    congr 2
    push_cast
    ring
  have hBad6 : (μ.prod μ).real (BadSet S M L J E 𝒢 Cpoly Cfac ε b κ) ≤ 6 * (n : ℝ) ^ (max 3 cN) * β := by
    set nM := (n : ℝ) ^ (max 3 cN) with hnM
    have h3 : (n : ℝ) ^ 3 ≤ nM := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le n1 (by exact_mod_cast le_max_left (3 : ℝ) cN)
    have hcn : (n : ℝ) ^ cN ≤ nM := Real.rpow_le_rpow_of_exponent_le n1 (le_max_right _ _)
    have h1 : 1 ≤ nM := le_trans (one_le_pow₀ n1) h3
    have h4 := mul_le_mul_of_nonneg_right (hparts_le.trans h3) (show 0 ≤ 2 * β by linarith only [β0])
    have h5 := mul_le_mul_of_nonneg_right hcn β0
    have h6 := mul_le_mul_of_nonneg_right h1 β0
    refine hBad.trans ?_
    rw [hlam]
    linarith only [h4, h5, h6, β0]
  have hmark := real_norm_gt_le (μ := μ) hYm hYh hYn q0 t00
  rw [ht0u] at hmark
  refine hmark.trans ?_
  have hmom' : ∫ v, (Y v ^ (2 * q)).trace.re ∂μ ≤ ((cube a0 n).card : ℝ) * (2 * (q : ℝ) ^ 2 * κ) ^ q +
      2 * (q : ℝ) ^ 2 * (((cube a0 n).card : ℝ) * (8 ^ (2 * q - 2) * (parts.card * 256))) *
        (μ.prod μ).real (BadSet S M L J E 𝒢 Cpoly Cfac ε b κ) := by
    have e1 : (2 * (8 : ℝ) * (2 * 8)) = 256 := by norm_num
    rw [e1] at hmom
    simp only [Fintype.card_coe] at hmom
    exact hmom
  exact markov_alg (s := (parts.card : ℝ)) (β := β) (X := 8 ^ (2 * q - 2)) hN3 n0.le hparts_le
    measureReal_nonneg hBad6 u0 hκu (by positivity) hmom'

end QD.M9Smoothing
