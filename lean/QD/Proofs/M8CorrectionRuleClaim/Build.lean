module

public import QD.Defs.M8.Stopping
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

/-!
# `M8CorrectionRuleClaim`: the insertion boxes exist and the truncated correction is measurable

The boxes of the proof of Lemma 13.6 are fixed deterministically from `h̃` (`exists_insertionBoxes`). The construction is Borel
in the resolvents and the drift integral (`measurable_correction`): the spectral truncation is a pointwise
limit of continuous functions of the matrix.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Matrix ComplexConjugate

namespace QD.M8CorrectionRuleClaim

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {Ω : Type*} [MeasurableSpace Ω]

section Cfc

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- A product of measurable matrices is measurable. -/
lemma measurable_matrix_mul {κ μ : Type*} [Fintype κ] [Fintype μ] {A : Ω → Matrix ι κ ℂ} {B : Ω → Matrix κ μ ℂ}
    (hA : Measurable A) (hB : Measurable B) : Measurable fun ω => A ω * B ω := by
  refine Measurable.of_eval_matrix _ fun a b => ?_
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun k _ => (Measurable.eval_matrix (i := a) (j := k) hA).mul
    (Measurable.eval_matrix (i := k) (j := b) hB)

section L2

open scoped Matrix.Norms.L2Operator

/-- The functional calculus of a continuous function is measurable in the matrix. -/
lemma measurable_cfc_of_continuous {g : ℝ → ℝ} (hg : Continuous g) {A : Ω → Matrix ι ι ℂ} (hA : Measurable A) :
    Measurable fun ω => cfc g (A ω) := by
  let F : (ι → ι → ℂ) → (ι → ι → ℂ) := fun f => Matrix.of.symm (cfc g (Matrix.of f : Matrix ι ι ℂ))
  have hF : Measurable F := by
    set s : Set (ι → ι → ℂ) := {f | IsSelfAdjoint (Matrix.of f : Matrix ι ι ℂ)} with hs
    have hof : Continuous fun f : ι → ι → ℂ => (Matrix.of f : Matrix ι ι ℂ) := continuous_id
    have hsc : IsClosed s := isClosed_eq (continuous_star.comp hof) hof
    refine measurable_of_restrict_of_restrict_compl hsc.measurableSet ?_ ?_
    · have h : Continuous fun f : s => cfc g (Matrix.of f.1 : Matrix ι ι ℂ) :=
        Continuous.cfc_of_mem_nhdsSet g (s := univ) univ_mem (hof.comp continuous_subtype_val) (fun f => f.2)
          hg.continuousOn
      have h' : Continuous fun f : s => F f.1 := h
      exact h'.measurable
    · have e : sᶜ.domRestrict F = fun _ => 0 := by
        funext f
        have h0 : cfc g (Matrix.of f.1 : Matrix ι ι ℂ) = 0 := cfc_apply_of_not_predicate _ f.2
        change Matrix.of.symm (cfc g (Matrix.of f.1 : Matrix ι ι ℂ)) = 0
        rw [h0]
        rfl
      rw [e]
      exact measurable_const
  have h := hF.comp (show Measurable fun ω => (Matrix.of.symm (A ω) : ι → ι → ℂ) from hA)
  exact h

/-- The functional calculus of a pointwise limit of continuous functions is measurable in the matrix. -/
lemma measurable_cfc_of_tendsto {f : ℝ → ℝ} (fn : ℕ → ℝ → ℝ) (hfn : ∀ k, Continuous (fn k))
    (hlim : ∀ t, Tendsto (fun k => fn k t) atTop (𝓝 (f t))) {A : Ω → Matrix ι ι ℂ} (hA : Measurable A) :
    Measurable fun ω => cfc f (A ω) := by
  have hm : ∀ k, Measurable fun ω => (Matrix.of.symm (cfc (fn k) (A ω)) : ι → ι → ℂ) := fun k =>
    measurable_cfc_of_continuous (hfn k) hA
  have h : Measurable fun ω => (Matrix.of.symm (cfc f (A ω)) : ι → ι → ℂ) := by
    refine measurable_of_tendsto_metrizable hm (tendsto_pi_nhds.2 fun ω => ?_)
    change Tendsto (fun k => cfc (fn k) (A ω)) atTop (𝓝 (cfc f (A ω)))
    by_cases hs : IsSelfAdjoint (A ω)
    · have hH : (A ω).IsHermitian := hs
      simp only [hH.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
      have hc : ∀ U V : Matrix ι ι ℂ, Continuous fun d : ι → ℂ => U * Matrix.diagonal d * V := fun U V =>
        (continuous_const.matrix_mul continuous_id.matrix_diagonal).matrix_mul continuous_const
      refine ((hc _ _).tendsto _).comp (tendsto_pi_nhds.2 fun i => ?_)
      exact (Complex.continuous_ofReal.tendsto _).comp (hlim _)
    · simp only [cfc_apply_of_not_predicate _ hs]
      exact tendsto_const_nhds
  exact h

end L2

/-- `Ψ^{-1/2} T_θ(Ψ^{1/2} Y Ψ^{1/2}) Ψ^{-1/2}` is measurable in `(Ψ, Y)`. -/
lemma measurable_truncatedBoxPart (θ : ℝ) {Ψ Y : Ω → Matrix ι ι ℂ} (hΨ : Measurable Ψ) (hY : Measurable Y) :
    Measurable fun ω => M8.truncatedBoxPart θ (Ψ ω) (Y ω) := by
  have hsqrt : Measurable fun ω => cfc Real.sqrt (Ψ ω) := measurable_cfc_of_continuous Real.continuous_sqrt hΨ
  have hinv : Measurable fun ω => cfc (fun t : ℝ => (Real.sqrt t)⁻¹) (Ψ ω) := by
    refine measurable_cfc_of_tendsto (fun k t => Real.sqrt (max t 0) / (max t 0 + 1 / ((k : ℝ) + 1)))
      (fun k => ?_) (fun t => ?_) hΨ
    · refine Continuous.div (by fun_prop) (by fun_prop) fun t => ?_
      have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      exact (add_pos_of_nonneg_of_pos (le_max_right t 0) this).ne'
    · rcases le_or_gt t 0 with ht | ht
      · simp [max_eq_right ht, Real.sqrt_eq_zero_of_nonpos ht]
      · simp only [max_eq_left ht.le]
        have h : Tendsto (fun k : ℕ => Real.sqrt t / (t + 1 / ((k : ℝ) + 1))) atTop (𝓝 (Real.sqrt t / (t + 0))) :=
          tendsto_const_nhds.div (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat)
            (by rw [add_zero]; exact ht.ne')
        rwa [add_zero, Real.sqrt_div_self] at h
  have htr : ∀ {A : Ω → Matrix ι ι ℂ}, Measurable A → Measurable fun ω => M8.spectralTruncate θ (A ω) := by
    intro A hA
    unfold M8.spectralTruncate
    refine measurable_cfc_of_tendsto (fun k t => t * max 0 (1 - (k : ℝ) * max (|t| - θ) 0)) (fun k => by fun_prop)
      (fun t => ?_) hA
    split_ifs with h
    · have e : ∀ k : ℕ, t * max 0 (1 - (k : ℝ) * max (|t| - θ) 0) = t := by
        intro k
        rw [max_eq_right (show |t| - θ ≤ 0 by linarith)]
        simp
      simp only [e]
      exact tendsto_const_nhds
    · have hpos : 0 < |t| - θ := by linarith [not_le.1 h]
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_gt (|t| - θ)⁻¹
      filter_upwards [eventually_ge_atTop N] with k hk
      have h1 : 1 ≤ (k : ℝ) * (|t| - θ) := by
        have h2 : (|t| - θ)⁻¹ ≤ (k : ℝ) := hN.le.trans (Nat.cast_le.2 hk)
        have h3 := mul_le_mul_of_nonneg_right h2 hpos.le
        rwa [inv_mul_cancel₀ hpos.ne'] at h3
      rw [max_eq_left hpos.le, max_eq_left (by linarith), mul_zero]
  unfold M8.truncatedBoxPart
  exact measurable_matrix_mul (measurable_matrix_mul hinv (htr (measurable_matrix_mul
    (measurable_matrix_mul hsqrt hY) hsqrt))) hinv

end Cfc

/-- The embedding of a measurable box matrix is measurable. -/
lemma measurable_boxEmbed (Q : Finset (Fin 3 → ℤ))
    {P : Ω → Matrix (M8.BoxSites Λ Q × Fin M) (M8.BoxSites Λ Q × Fin M) ℂ} (hP : Measurable P) :
    Measurable fun ω => M8.boxEmbed Q (P ω) := by
  refine Measurable.of_eval_matrix _ fun a b => ?_
  by_cases ha : a.1.1 ∈ Q
  · by_cases hb : b.1.1 ∈ Q
    · have e : (fun ω => M8.boxEmbed Q (P ω) a b) = fun ω => P ω (⟨a.1, ha⟩, a.2) (⟨b.1, hb⟩, b.2) := by
        funext ω
        simp only [M8.boxEmbed, ha, hb, dite_true]
      rw [e]
      exact Measurable.eval_matrix hP
    · have e : (fun ω => M8.boxEmbed Q (P ω) a b) = fun _ => 0 := by
        funext ω
        simp only [M8.boxEmbed, ha, hb, dite_true, dite_false]
      rw [e]
      exact measurable_const
  · have e : (fun ω => M8.boxEmbed Q (P ω) a b) = fun _ => 0 := by
      funext ω
      simp only [M8.boxEmbed, ha, dite_false]
    rw [e]
    exact measurable_const

/-- The compression to a box of a measurable matrix is measurable. -/
lemma measurable_boxRestrict (Q : Finset (Fin 3 → ℤ)) {A : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hA : Measurable A) : Measurable fun ω => M8.boxRestrict Q (A ω) :=
  Measurable.of_eval_matrix _ fun x y => Measurable.eval_matrix (i := (x.1.1, x.2)) (j := (y.1.1, y.2)) hA

/-- The box weight of a measurable average is measurable. -/
lemma measurable_boxWeight (Q : Finset (Fin 3 → ℤ)) (xQ : Fin 3 → ℤ) (γ : ℕ → ℝ) (qmax : ℕ)
    {Ψ : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hΨ : Measurable Ψ) :
    Measurable fun ω => M8.boxWeight Q xQ γ qmax (Ψ ω) := by
  unfold M8.boxWeight
  refine Measurable.of_eval_matrix _ fun x y => ?_
  simp only [Matrix.add_apply, Matrix.sum_apply]
  refine measurable_const.add (Finset.measurable_sum _ fun k _ => ?_)
  exact Measurable.eval_matrix (measurable_matrix_mul
    (measurable_matrix_mul measurable_const (measurable_boxRestrict Q hΨ)) measurable_const)

/-- The part of a measurable matrix assigned to one box is measurable. -/
lemma measurable_rootSum (R : Finset (Root Λ)) {Y : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hY : Measurable Y) :
    Measurable fun ω => ∑ r ∈ R, M8.rootPart (Y ω) r := by
  refine Measurable.of_eval_matrix _ fun x y => ?_
  simp only [Matrix.sum_apply]
  refine Finset.measurable_sum _ fun r _ => ?_
  have hmul : ∀ z w : Λ, Measurable fun ω => siteProj M z * Y ω * siteProj M w := fun z w =>
    measurable_matrix_mul (measurable_matrix_mul measurable_const hY) measurable_const
  cases r with
  | inl z => exact Measurable.eval_matrix (hmul z z)
  | inr e =>
    simp only [M8.rootPart, Matrix.add_apply]
    exact (Measurable.eval_matrix (hmul _ _)).add (Measurable.eval_matrix (hmul _ _))

/-- The weight `Ψ` of measurable resolvents is measurable. -/
lemma measurable_weightFull (jfin qmax : ℕ) (ℓin : ℝ) (γ h : ℕ → ℝ)
    {G : Ω → ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hG : ∀ j, Measurable fun ω => G ω j) :
    Measurable fun ω => M8.weightFull jfin qmax ℓin γ h (G ω) := by
  have hc : Continuous fun F : ℕ → Λ × Fin M → Λ × Fin M → ℂ =>
      (Matrix.of.symm (M8.weightFull jfin qmax ℓin γ h fun j => Matrix.of (F j)) : Λ × Fin M → Λ × Fin M → ℂ) := by
    have hF : ∀ j, Continuous fun F : ℕ → Λ × Fin M → Λ × Fin M → ℂ =>
        (Matrix.of (F j) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) := fun j => continuous_apply j
    have hD : ∀ j k, Continuous fun F : ℕ → Λ × Fin M → Λ × Fin M → ℂ =>
        orbDisplaceNorm γ k (Matrix.of (F j) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) := by
      intro j k
      refine continuous_matrix fun a b => ?_
      exact continuous_const.mul (continuous_const.mul ((hF j).matrix_elem a b))
    have : Continuous fun F : ℕ → Λ × Fin M → Λ × Fin M → ℂ =>
        M8.weightFull jfin qmax ℓin γ h fun j => Matrix.of (F j) := by
      unfold M8.weightFull M8.weightMatrix
      refine continuous_matrix fun a b => ?_
      simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      refine continuous_const.add (continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun k _ => ?_)
      exact continuous_const.mul
        ((((hD j k).matrix_conjTranspose.matrix_mul (hD j k)).matrix_elem a b).add
          (((hD j k).matrix_mul (hD j k).matrix_conjTranspose).matrix_elem a b))
    exact this
  have hGm : Measurable fun ω => fun j => (Matrix.of.symm (G ω j) : Λ × Fin M → Λ × Fin M → ℂ) :=
    Measurable.of_eval fun j => hG j
  have h1 : BorelSpace (Λ × Fin M → Λ × Fin M → ℂ) := Pi.borelSpace
  have h2 : BorelSpace (ℕ → Λ × Fin M → Λ × Fin M → ℂ) := Pi.borelSpace
  exact hc.measurable.comp hGm

/-- The Fejér average of a measurable matrix is measurable. -/
lemma measurable_fejerAverage (hT : ℝ) {Ψ : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hΨ : Measurable Ψ) :
    Measurable fun ω => M8.fejerAverage hT (Ψ ω) := by
  refine Measurable.of_eval_matrix _ fun a b => ?_
  have e : ∀ A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, M8.fejerAverage hT A a b =
      (∫ u : Fin 3 → ℝ, (M8.fejerDensity u : ℂ) *
        (conj (M8.fejerPhase hT u a.1.1) * M8.fejerPhase hT u b.1.1)) * A a b := by
    intro A
    rw [← integral_mul_const]
    unfold M8.fejerAverage
    rw [Matrix.of_apply]
    congr 1
    funext u
    ring
  simp only [e]
  exact measurable_const.mul (Measurable.eval_matrix hΨ)

/-- **The truncated correction** is measurable in the resolvents of the weight and the drift integral. -/
lemma measurable_correction (ℓin hT : ℝ) (jfin qmax : ℕ) (γ h : ℕ → ℝ) {N : ℕ} (B : Fin N → Finset (Fin 3 → ℤ))
    (assign : Root Λ → Fin N) (xQ : Fin N → Fin 3 → ℤ) {G : Ω → ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {Y : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hG : ∀ j, Measurable fun ω => G ω j) (hY : Measurable Y) :
    Measurable fun ω => M8.truncatedCorrection ℓin qmax γ
      (M8.fejerAverage hT (M8.weightFull jfin qmax ℓin γ h (G ω))) B assign xQ (Y ω) := by
  have hΨ := measurable_fejerAverage hT (measurable_weightFull jfin qmax ℓin γ h hG)
  unfold M8.truncatedCorrection
  refine Measurable.of_eval_matrix _ fun a b => ?_
  simp only [Matrix.sum_apply]
  refine Finset.measurable_sum _ fun i _ => Measurable.eval_matrix ?_
  exact measurable_boxEmbed _ (measurable_truncatedBoxPart _ (measurable_boxWeight _ _ _ _ hΨ)
    (measurable_boxRestrict _ (measurable_rootSum _ hY)))

/-- The index of the block of side `m` containing `x`, among `k` blocks, the last one absorbing the remainder. -/
def blockIndex (m k : ℕ) [NeZero k] (a x : ℤ) : Fin k :=
  ⟨min ((x - a - 1).toNat / m) (k - 1), lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (NeZero.pos k) one_pos)⟩

/-- **A cube of side `n` splits into boxes of sides in `[m, 2m)`**, for `1 ≤ m ≤ n`. -/
lemma mem_block_iff {m n : ℕ} (hm : 0 < m) [NeZero (n / m)] {a x : ℤ} (hx : a + 1 ≤ x ∧ x ≤ a + n)
    (i : Fin (n / m)) : blockIndex m (n / m) a x = i ↔
      a + 1 + (i.1 * m : ℕ) ≤ x ∧ x ≤ (if i.1 + 1 < n / m then a + ((i.1 + 1) * m : ℕ) else a + n) := by
  set d := (x - a - 1).toNat with hd
  have hdx : (d : ℤ) = x - a - 1 := by
    rw [hd, Int.toNat_of_nonneg]
    omega
  have hdn : d < n := by omega
  have h1 : i.1 ≤ d / m ↔ i.1 * m ≤ d := Nat.le_div_iff_mul_le hm
  have h2 : d / m < i.1 + 1 ↔ d < (i.1 + 1) * m := Nat.div_lt_iff_lt_mul hm
  have hi := i.2
  rw [Fin.ext_iff]
  change min (d / m) (n / m - 1) = i.1 ↔ _
  split_ifs with h
  · constructor
    · intro e
      have e' : d / m = i.1 := by omega
      have h3 := h1.1 e'.ge
      have h4 := h2.1 (by omega)
      omega
    · rintro ⟨h3, h4⟩
      have h5 := h1.2 (by omega)
      have h6 := h2.2 (by omega)
      omega
  · constructor
    · intro e
      have h3 := h1.1 (by omega)
      omega
    · rintro ⟨h3, -⟩
      have h5 := h1.2 (by omega)
      omega

/-- **The insertion boxes exist** (proof of Lemma 13.6), for `1 ≤ h̃ ≤ n`, with any constants `c₁ ≤ 1/2`, `C₁ ≥ 3`.
-/
lemma exists_insertionBoxes {n : ℕ} (hΛ : IsCubeOfSide Λ n) {c₁ C₁ hT : ℝ} (hc₁ : c₁ ≤ 1 / 2) (hC₁ : 3 ≤ C₁)
    (h1 : 1 ≤ hT) (hn : hT ≤ n) :
    ∃ (N : ℕ) (B : Fin N → Finset (Fin 3 → ℤ)) (assign : Root Λ → Fin N) (xQ : Fin N → Fin 3 → ℤ),
      M8.IsInsertionBoxes Λ c₁ C₁ hT B assign xQ := by
  obtain ⟨a, hΛ⟩ := hΛ
  set m := ⌊hT⌋₊ with hm
  have hm1 : 1 ≤ m := Nat.le_floor (by exact_mod_cast h1)
  have hmT : (m : ℝ) ≤ hT := Nat.floor_le (by linarith)
  have hTm : hT < m + 1 := Nat.lt_floor_add_one hT
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hmn : m ≤ n := by
    have : (m : ℝ) ≤ n := hmT.trans hn
    exact_mod_cast this
  set k := n / m with hk
  have hk1 : 0 < k := Nat.div_pos hmn hm1
  have : NeZero k := ⟨hk1.ne'⟩
  have hdm : m * k + n % m = n := Nat.div_add_mod n m
  have hmod : n % m < m := Nat.mod_lt n hm1
  set lo : (Fin 3 → Fin k) → Fin 3 → ℤ := fun v c => a c + 1 + ((v c).1 * m : ℕ) with hlo
  set hi : (Fin 3 → Fin k) → Fin 3 → ℤ := fun v c =>
    if (v c).1 + 1 < k then a c + (((v c).1 + 1) * m : ℕ) else a c + n with hhi
  have hside : ∀ v c, (m : ℤ) ≤ boxSide (lo v) (hi v) c ∧ boxSide (lo v) (hi v) c ≤ 2 * (m : ℤ) := by
    intro v c
    have hv := (v c).2
    simp only [boxSide, hlo, hhi]
    split_ifs with h
    · have e : ((((v c).1 + 1) * m : ℕ) : ℤ) = (((v c).1 * m : ℕ) : ℤ) + m := by
        push_cast
        ring
      omega
    · have e : (v c).1 + 1 = k := by omega
      have e' : (v c).1 * m + m = m * k :=
        (Nat.succ_mul _ _).symm.trans ((congrArg (· * m) e).trans (Nat.mul_comm _ _))
      omega
  have hlohi : ∀ v, lo v ≤ hi v := by
    intro v c
    have := (hside v c).1
    simp only [boxSide] at this
    change lo v c ≤ hi v c
    omega
  have hbounds : ∀ v c, a c + 1 ≤ lo v c ∧ hi v c ≤ a c + n := by
    intro v c
    have hv := (v c).2
    refine ⟨le_add_of_nonneg_right (Int.natCast_nonneg _), ?_⟩
    simp only [hhi]
    split_ifs with h
    · have : ((v c).1 + 1) * m ≤ k * m := Nat.mul_le_mul_right m h.le
      have e : k * m = m * k := Nat.mul_comm _ _
      omega
    · exact le_rfl
  have hΛmem : ∀ x : Fin 3 → ℤ, x ∈ Λ ↔ ∀ c, a c + 1 ≤ x c ∧ x c ≤ a c + n := by
    intro x
    rw [hΛ]
    simp only [cube, box, Finset.mem_Icc, Pi.le_def]
    exact forall_and.symm
  set idx : (Fin 3 → ℤ) → Fin 3 → Fin k := fun x c => blockIndex m k (a c) (x c) with hidx
  have hmem : ∀ x ∈ Λ, ∀ v, x ∈ box (lo v) (hi v) ↔ idx x = v := by
    intro x hx v
    have hx' := (hΛmem x).1 hx
    simp only [box, Finset.mem_Icc, Pi.le_def]
    rw [← forall_and, funext_iff]
    exact forall_congr' fun c => (mem_block_iff hm1 (hx' c) (v c)).symm
  have hsub : ∀ v, box (lo v) (hi v) ⊆ Λ := by
    intro v x hx
    simp only [box, Finset.mem_Icc, Pi.le_def] at hx
    exact (hΛmem x).2 fun c => ⟨(hbounds v c).1.trans (hx.1 c), (hx.2 c).trans (hbounds v c).2⟩
  set e := Fintype.equivFin (Fin 3 → Fin k) with he
  set N := Fintype.card (Fin 3 → Fin k) with hN
  set B : Fin N → Finset (Fin 3 → ℤ) := fun i => box (lo (e.symm i)) (hi (e.symm i)) with hB
  set elo : Fin N → Fin 3 → ℤ := fun i c => max (lo (e.symm i) c - 1) (a c + 1) with helo
  set ehi : Fin N → Fin 3 → ℤ := fun i c => min (hi (e.symm i) c + 1) (a c + n) with hehi
  have henl : ∀ i, M8.layerEnlarge Λ (B i) = box (elo i) (ehi i) := by
    intro i
    have hle := hlohi (e.symm i)
    have hbd := hbounds (e.symm i)
    ext x
    simp only [M8.layerEnlarge, Finset.mem_filter, hΛmem, box, hB, Finset.mem_Icc, Pi.le_def, helo, hehi, max_le_iff,
      le_min_iff]
    constructor
    · rintro ⟨hx, y, hy, hxy⟩
      have h : ∀ c, (x c - y c).natAbs ≤ 1 := fun c =>
        le_trans (Finset.le_sup (f := fun i => (x i - y i).natAbs) (Finset.mem_univ c)) hxy
      refine ⟨fun c => ⟨?_, (hx c).1⟩, fun c => ⟨?_, (hx c).2⟩⟩
      · have := h c
        have := hy.1 c
        omega
      · have := h c
        have := hy.2 c
        omega
    · rintro ⟨hx1, hx2⟩
      refine ⟨fun c => ⟨(hx1 c).2, (hx2 c).2⟩, fun c => max (lo (e.symm i) c) (min (x c) (hi (e.symm i) c)),
        ⟨fun c => le_max_left _ _, fun c => max_le (hle c) (min_le_right _ _)⟩, ?_⟩
      refine Finset.sup_le fun c _ => ?_
      have h1 := (hx1 c).1
      have h2 := (hx2 c).1
      have h3 : lo (e.symm i) c ≤ hi (e.symm i) c := hle c
      change (x c - max (lo (e.symm i) c) (min (x c) (hi (e.symm i) c))).natAbs ≤ 1
      omega
  refine ⟨N, B, fun r => e (idx (Root.site r).1), elo, ?_⟩
  refine ⟨fun i => hsub _, fun x hx => ?_, fun i => ?_, fun r => Or.inl ?_, fun i => ?_⟩
  · refine ⟨e (idx x), ?_, fun i hi' => ?_⟩
    · change x ∈ box (lo (e.symm (e (idx x)))) (hi (e.symm (e (idx x))))
      rw [e.symm_apply_apply]
      exact (hmem x hx _).2 rfl
    · rw [(hmem x hx _).1 hi', e.apply_symm_apply]
  · refine ⟨lo (e.symm i), hi (e.symm i), hlohi _, rfl, fun c => ?_⟩
    obtain ⟨h3, h4⟩ := hside (e.symm i) c
    have h5 : (m : ℝ) ≤ (boxSide (lo (e.symm i)) (hi (e.symm i)) c : ℝ) := by exact_mod_cast h3
    have h6 : (boxSide (lo (e.symm i)) (hi (e.symm i)) c : ℝ) ≤ 2 * m := by exact_mod_cast h4
    constructor
    · have h7 : c₁ * hT ≤ 1 / 2 * hT := mul_le_mul_of_nonneg_right hc₁ (by linarith)
      linarith
    · have h7 : 3 * hT ≤ C₁ * hT := mul_le_mul_of_nonneg_right hC₁ (by linarith)
      linarith
  · change (Root.site r).1 ∈ box (lo (e.symm (e (idx (Root.site r).1)))) (hi (e.symm (e (idx (Root.site r).1))))
    rw [e.symm_apply_apply]
    exact (hmem _ (Root.site r).2 _).2 rfl
  · exact ⟨elo i, ehi i, henl i, fun c => Or.inl rfl⟩

end QD.M8CorrectionRuleClaim
