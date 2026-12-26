module

public import QD.Proofs.Persist.BlockChain
public import QD.Proofs.Persist.BlockOk
public import QD.Proofs.Persist.NetBlock
public import QD.Proofs.Persist.FourthGood

/-!
# Persistence: the block test up to the exit

Proposition 8.11 (Step 4: "For the block test take the nets at both ends [...] the block test
satisfies `‖Y_{s'}‖ ≤ 1/8 + L^{-0.00001} + 5/4 · 2L^{-0.000005} + 1/8 ≤ 3/8`"). For one multi-index `k` on a window
`[s_in, w]`, `QD.Persist.Setup.block_chain` for the scalar tests `Re(u^* Y u')` at the pairs `(u, i^j u')` of net points,
`j < 4`, every orientation and every pair of sites; on the complement of these `8 |Λ|² |N|²` events, with the start `≤ 1/8`
(`|u^* Y u'| ≤ ‖Y‖`), the jumps `≤ 1/8` and the error terms `≤ 1/8`, each is `≤ 3/8`, and `QD.Persist.net_block` gives
`‖Y‖ ≤ (3/2)(3/8) ≤ 3/4`. The normalization is `ξ = γ_{|k|} 𝖻`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Matrix NNReal ENNReal ComplexOrder

namespace QD.Persist

open QD.Lib.BranchRegularity

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {cstar a₀ b₀ : ℝ} {n : ℕ} {c : Cond} {E η : ℝ} {cont : Bool}
  {L R ε₂ δ J s₀ : ℝ} {sIn sFin : ℝ≥0} {qpol qstar qmaxIn : ℕ} {Cd : ℝ} {further : List (ℕ × ℝ)} {T : Finset ℝ≥0}
  {qmax : ℝ≥0 → ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} {H₀ : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₀ : Ω → Λ → ℂ}
  {H' Hpre : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g gpre : ℝ≥0 → Ω → Λ → ℂ}

/-- The block part of the tests for the pair `(γ, k)` at one time, right sides multiplied by `θ`. -/
@[expose] def BlockK (θ bb : ℝ) (γ : ℕ → ℝ) (k : Fin 3 → ℕ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  ∀ G' ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)), M4.BlockTest θ bb (orbDisplaceNorm γ k G')

lemma block_orbDisplaceNorm (γ : ℕ → ℝ) (k : Fin 3 → ℕ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) :
    block (orbDisplaceNorm γ k G) x y = ((γ (multiIndexAbs k))⁻¹ : ℂ) • block (orbDisplace k G) x y := by
  ext i j
  simp only [block, orbDisplaceNorm, Matrix.smul_apply]

lemma isUnitVec_rot (j : ℕ) {u : Fin M → ℂ} (hu : M3.IsUnitVec u) : M3.IsUnitVec (Complex.I ^ j • u) := by
  unfold M3.IsUnitVec M3.euclidNormSq at *
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
  exact hu

lemma isUnitVec_ofLp {u : EuclideanSpace ℂ (Fin M)} (hu : ‖u‖ = 1) : M3.IsUnitVec u.ofLp :=
  (isUnitVec_iff_norm _).2 (by simpa using hu)

/-- **The block test persists** for one multi-index `k` on a window `[s_in, w]`. -/
theorem Setup.block_good (hS : Setup cstar a₀ b₀ n c E η cont L R ε₂ δ J s₀ sIn sFin qpol qstar qmaxIn Cd further T
      qmax P ℱ W H₀ g₀ H' Hpre g gpre) {w : ℝ≥0} (hw : sIn < w) (hwF : w ≤ sFin) (hnets : QD.M2NetsClaim.Stmt)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 100) {N : Finset (EuclideanSpace ℂ (Fin M))} (hN : IsSphereNet M ε N)
    (k : Fin 3 → ℕ) (γ : ℝ → ℕ → ℝ) (bb : ℝ → ℝ)
    {A : Set Ω} (hA : MeasurableSet[ℱ sIn] A) {ξ r Bd Bb v : ℝ → ℝ} {K V x' : ℝ} (hK0 : 0 ≤ K) (hV0 : 0 < V)
    (hx0 : 0 < x') (hx : 16 * V ≤ x' ^ 2) (Q : ℝ≥0 → Prop) :
    let S := walkMatrix c Λ
    let z : ℂ := ⟨E, η⟩
    let hf : ℝ → ℝ := fun t => heightLength (1 - t) η
    let G : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => shiftedResolvent (H' t ω) S t z (g t ω)
    let Gpre : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => shiftedResolvent (Hpre t ω) S t z (gpre t ω)
    let ok : Ω → ℝ → Prop := fun ω t => okAt cont n L R ε₂ η (if 0 < η then scStieltjes z else mscBoundary E) z S J
      sIn sFin qpol qstar Cd further qmax (g₀ ω) (shiftedResolvent (H₀ ω) S s₀ z (g₀ ω)) (fun t => H' t ω)
      (fun t => g t ω) t
    let Y : Bool → Λ → Λ → (Fin M → ℂ) → (Fin M → ℂ) → ℝ≥0 → Ω → ℝ := fun adj x y u u' t ω =>
      blockTest (M := M) k x y (oriL adj (G t ω), (u, u')) / (posFactor 1 * ξ t)
    let Ypre : Bool → Λ → Λ → (Fin M → ℂ) → (Fin M → ℂ) → ℝ≥0 → Ω → ℝ := fun adj x y u u' t ω =>
      blockTest (M := M) k x y (oriL adj (Gpre t ω), (u, u')) / (posFactor 1 * ξ t)
    let Tw := T.filter fun u => sIn < u ∧ u ≤ w
    (∀ u : ℝ≥0, sIn ≤ u → u ≤ w → ξ u = γ u (multiIndexAbs k) * bb u ∧ 0 < bb u) →
    (∀ u : ℝ≥0, sIn ≤ u → u ≤ w → 0 < ξ u) → (∀ u u' : ℝ≥0, sIn ≤ u → u ≤ u' → u' ≤ w → ξ u ≤ ξ u') →
    -- Lemma 8.20 where the bounds hold (`QD.Persist.block_ok`)
    (∀ (adj : Bool) (x y : Λ) ω (t : ℝ≥0), sIn ≤ t → t < w → ok ω t →
      (∀ u, (sIn : ℝ) ≤ u → u ≤ w → 0 < ξ u) ∧
      (∀ t₁ t₂, (sIn : ℝ) ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ w →
        IntervalIntegrable r volume t₁ t₂ ∧ ∫ u in t₁..t₂, r u ≤ Real.log (ξ t₂) - Real.log (ξ t₁)) ∧
      matOpNorm (block (orbDisplace k (if adj then (resolventDrift S t (G t ω))ᴴ else resolventDrift S t (G t ω))) x y) ≤
        Bd t * ξ t ∧
      ∀ v v' : Fin M → ℂ, M3.IsUnitVec v → M3.IsUnitVec v' →
        ∑ ι, ‖star v ⬝ᵥ (block (orbDisplace k (if adj then (resolventNoise S t (G t ω) ι)ᴴ
          else resolventNoise S t (G t ω) ι)) x y *ᵥ v')‖ ^ 2 ≤ Bb t * ξ t ^ 2) →
    (∀ u ∈ Icc (sIn : ℝ) w, 0 ≤ r u) → ContinuousOn r (Icc (sIn : ℝ) w) →
    (∀ u, (sIn : ℝ) ≤ u → u ≤ w → Bd u ≤ K * hf u ^ 2) →
    (∀ u, (sIn : ℝ) ≤ u → u ≤ w → hf u ≤ n → Bb u ≤ v u) →
    IntervalIntegrable v volume sIn w → (∀ s ∈ Icc (sIn : ℝ) w, 0 ≤ v s) → ∫ s in (sIn : ℝ)..w, v s ≤ V →
    -- the start, the jumps ((P3)) and the error terms
    (∀ ω, ok ω sIn → BlockK (1 / 8) (bb sIn) (γ sIn) k (G sIn ω)) →
    (∀ ω (t : ℝ≥0), sIn < t → (t : ℝ) ≤ M4.exitTime sIn sFin (ok ω) → t ≤ w → Q t → ∀ (adj : Bool) (x y : Λ),
      ∀ u ∈ N, ∀ u' ∈ N, ∀ j : Fin 4, ∑ e ∈ Tw with e ≤ t,
        |Y adj x y u.ofLp (Complex.I ^ (j : ℕ) • u'.ofLp) e ω - Ypre adj x y u.ofLp (Complex.I ^ (j : ℕ) • u'.ofLp) e ω| ≤
          1 / 8) →
    (∀ ω (t : ℝ≥0), sIn < t → (t : ℝ) ≤ M4.exitTime sIn sFin (ok ω) → t ≤ w → Q t →
      K * (∫ s in (sIn : ℝ)..t, hf s ^ 2) + 2 * x' * (Tw.card + 1) ≤ 1 / 8) →
    P (A ∩ {ω | ∃ t : ℝ≥0, sIn < t ∧ (t : ℝ) ≤ M4.exitTime sIn sFin (ok ω) ∧ t ≤ w ∧ Q t ∧
        ¬ BlockK (3 / 4) (bb t) (γ t) k (G t ω)}) ≤
      ((2 * Fintype.card Λ * Fintype.card Λ * N.card * N.card * 4 : ℕ) : ℝ≥0∞) *
        (((Tw.card + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (2 * Real.exp (-(x' ^ 2 / (16 * V)))) * P A) := by
  intro S z hf G Gpre ok Y Ypre Tw hγb hξ0 hξ hF hr0 hr hK hBv hvi hv0 hV hstart hjump hint
  classical
  let I : Finset (Bool × Λ × Λ × EuclideanSpace ℂ (Fin M) × EuclideanSpace ℂ (Fin M) × Fin 4) :=
    Finset.univ ×ˢ (Finset.univ ×ˢ (Finset.univ ×ˢ (N ×ˢ (N ×ˢ Finset.univ))))
  let Y' : Bool × Λ × Λ × EuclideanSpace ℂ (Fin M) × EuclideanSpace ℂ (Fin M) × Fin 4 → ℝ≥0 → Ω → ℝ := fun i =>
    Y i.1 i.2.1 i.2.2.1 i.2.2.2.1.ofLp (Complex.I ^ (i.2.2.2.2.2 : ℕ) • i.2.2.2.2.1.ofLp)
  let Ypre' : Bool × Λ × Λ × EuclideanSpace ℂ (Fin M) × EuclideanSpace ℂ (Fin M) × Fin 4 → ℝ≥0 → Ω → ℝ := fun i =>
    Ypre i.1 i.2.1 i.2.2.1 i.2.2.2.1.ofLp (Complex.I ^ (i.2.2.2.2.2 : ℕ) • i.2.2.2.2.1.ofLp)
  let Eb : Bool × Λ × Λ × EuclideanSpace ℂ (Fin M) × EuclideanSpace ℂ (Fin M) × Fin 4 → Set Ω := fun i =>
    {ω | ∃ t : ℝ≥0, sIn ≤ t ∧ t ≤ w ∧ (t : ℝ) ≤ M4.exitTime sIn sFin (ok ω) ∧
      ξ sIn / ξ t * Y' i sIn ω + 0 * (1 - ξ sIn / ξ t) + (K * (∫ s in (sIn : ℝ)..t, hf s ^ 2) +
        2 * x' * (Tw.card + 1) + ∑ e ∈ Tw with e ≤ t, |Y' i e ω - Ypre' i e ω|) < Y' i t ω}
  have hmem : ∀ {i}, i ∈ I → i.2.2.2.1 ∈ N ∧ i.2.2.2.2.1 ∈ N := by
    intro i hi
    simp only [I, Finset.mem_product, Finset.mem_univ, true_and] at hi
    exact ⟨hi.1, hi.2.1⟩
  have hE : ∀ i ∈ I, P (A ∩ Eb i) ≤
      ((Tw.card + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (2 * Real.exp (-(x' ^ 2 / (16 * V)))) * P A := by
    intro i hi
    obtain ⟨hu, hu'⟩ := hmem hi
    exact hS.block_chain hw hwF i.1 k i.2.1 i.2.2.1 _ _ (isUnitVec_ofLp (hN.1 _ hu))
      (isUnitVec_rot _ (isUnitVec_ofLp (hN.1 _ hu'))) hA hK0 hV0 hx0 hx hξ0 hξ (hF i.1 i.2.1 i.2.2.1) hr0 hr hK hBv
      hvi hv0 hV
  have hsub : A ∩ {ω | ∃ t : ℝ≥0, sIn < t ∧ (t : ℝ) ≤ M4.exitTime sIn sFin (ok ω) ∧ t ≤ w ∧ Q t ∧
      ¬ BlockK (3 / 4) (bb t) (γ t) k (G t ω)} ⊆ ⋃ i ∈ I, A ∩ Eb i := by
    rintro ω ⟨hωA, t, ht1, ht2, htw, hQ, hbad⟩
    by_contra hnot
    simp only [Set.mem_iUnion, not_exists] at hnot
    have hgood : ∀ i ∈ I, ω ∉ Eb i := fun i hi hω => hnot i hi ⟨hωA, hω⟩
    apply hbad
    have hok : ok ω sIn := QD.Lib.RegularStop.ok_of_lt_exitTime le_rfl (lt_of_lt_of_le (NNReal.coe_lt_coe.2 ht1) ht2)
    have hξs : 0 < ξ sIn := hξ0 sIn le_rfl hw.le
    have hξt : 0 < ξ t := hξ0 t ht1.le htw
    have hρ1 : ξ sIn / ξ t ≤ 1 := (div_le_one hξt).2 (hξ sIn t le_rfl ht1.le htw)
    have hρ0 : 0 ≤ ξ sIn / ξ t := (div_pos hξs hξt).le
    obtain ⟨hξγs, hbs⟩ := hγb sIn le_rfl hw.le
    obtain ⟨hξγt, hbt⟩ := hγb t ht1.le htw
    have hγs : 0 < γ sIn (multiIndexAbs k) := pos_of_mul_pos_left (hξγs ▸ hξs) hbs.le
    have hγt : 0 < γ t (multiIndexAbs k) := pos_of_mul_pos_left (hξγt ▸ hξt) hbt.le
    have hcs : ‖((γ sIn (multiIndexAbs k))⁻¹ : ℂ)‖ = (γ sIn (multiIndexAbs k))⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hγs.le]
    have hct : ‖((γ t (multiIndexAbs k))⁻¹ : ℂ)‖ = (γ t (multiIndexAbs k))⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hγt.le]
    have key : ∀ (adj : Bool) (x y : Λ),
        matOpNorm (block (orbDisplaceNorm (γ t) k (if adj then (G t ω)ᴴ else G t ω)) x y) ≤ 3 / 4 * bb t := by
      intro adj x y
      have hZ : matOpNorm (block (orbDisplace k (if adj then (G t ω)ᴴ else G t ω)) x y) ≤ 3 / 2 * (3 / 8 * ξ t) := by
        refine net_block hnets hε0 hε hN _ (by positivity) fun u hu u' hu' j => ?_
        have hi : (adj, x, y, u, u', j) ∈ I := by
          simp only [I, Finset.mem_product, Finset.mem_univ, true_and]
          exact ⟨hu, hu', trivial⟩
        have hng := hgood _ hi
        simp only [Eb, Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hng
        have hYt := hng t ht1.le htw ht2
        have hY0 : Y' (adj, x, y, u, u', j) sIn ω ≤ 1 / 8 := by
          have h0 := hstart ω hok (if adj then (G sIn ω)ᴴ else G sIn ω) (by cases adj <;> simp) x y
          rw [block_orbDisplaceNorm] at h0
          have h1 := matOpNorm_le_of_smul hγs hcs h0
          have h2 := norm_star_dotProduct_mulVec_le (isUnitVec_ofLp (hN.1 _ hu))
            (isUnitVec_rot (j : ℕ) (isUnitVec_ofLp (hN.1 _ hu')))
            (block (orbDisplace k (if adj then (G sIn ω)ᴴ else G sIn ω)) x y)
          simp only [Y', Y, blockTest, oriL_apply, Equiv.apply_symm_apply, posFactor_of_pos one_pos, one_mul]
          rw [div_le_iff₀ hξs, hξγs]
          have h3 := Complex.re_le_norm (star u.ofLp ⬝ᵥ (block (orbDisplace k (if adj then (G sIn ω)ᴴ else G sIn ω)) x y *ᵥ
            (Complex.I ^ (j : ℕ) • u'.ofLp)))
          nlinarith
        have hJ := hjump ω t ht1 ht2 htw hQ adj x y u hu u' hu' j
        have hI := hint ω t ht1 ht2 htw hQ
        have hYt' : Y' (adj, x, y, u, u', j) t ω ≤ 3 / 8 := by
          have h1 : ξ sIn / ξ t * Y' (adj, x, y, u, u', j) sIn ω ≤ ξ sIn / ξ t * (1 / 8) :=
            mul_le_mul_of_nonneg_left hY0 hρ0
          have hJ' : ∑ e ∈ Tw with e ≤ t, |Y' (adj, x, y, u, u', j) e ω - Ypre' (adj, x, y, u, u', j) e ω| ≤ 1 / 8 := hJ
          nlinarith
        simp only [Y', Y, blockTest, oriL_apply, Equiv.apply_symm_apply, posFactor_of_pos one_pos, one_mul] at hYt'
        rw [div_le_iff₀ hξt] at hYt'
        linarith
      rw [block_orbDisplaceNorm]
      unfold matOpNorm at hZ ⊢
      rw [map_smul, norm_smul, hct]
      calc (γ t (multiIndexAbs k))⁻¹ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
            (block (orbDisplace k (if adj then (G t ω)ᴴ else G t ω)) x y)‖ ≤
          (γ t (multiIndexAbs k))⁻¹ * (3 / 2 * (3 / 8 * ξ t)) :=
            mul_le_mul_of_nonneg_left hZ (inv_nonneg.2 hγt.le)
        _ = 9 / 16 * bb t := by rw [hξγt]; field_simp; ring
        _ ≤ 3 / 4 * bb t := by nlinarith
    intro G' hG' x y
    rcases hG' with rfl | hG'
    · exact key false x y
    · rw [Set.mem_singleton_iff] at hG'
      subst hG'
      exact key true x y
  have hcard : I.card = 2 * Fintype.card Λ * Fintype.card Λ * N.card * N.card * 4 := by
    simp only [I, Finset.card_product, Finset.card_univ, Fintype.card_bool, Fintype.card_fin]
    ring
  calc P (A ∩ _) ≤ P (⋃ i ∈ I, A ∩ Eb i) := measure_mono hsub
    _ ≤ ∑ i ∈ I, P (A ∩ Eb i) := measure_biUnion_finset_le I _
    _ ≤ ∑ _i ∈ I, ((Tw.card + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (2 * Real.exp (-(x' ^ 2 / (16 * V)))) * P A :=
      Finset.sum_le_sum hE
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hcard]

end QD.Persist
