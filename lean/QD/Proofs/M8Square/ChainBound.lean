module

public import QD.Proofs.M8Square.Absorb
public import QD.Proofs.M8Square.Majorant

/-!
# Lemma 13.10, item (7'): the grid absorption and the measurable majorant, assembled

proof of Lemma 13.10. Abstract (one probability space, one target). `GridPart` collects the objects of the grid
(events `E`, `E'`, the values `x`, `y`, the values `w ≤ z` inside the stretches, the starts `i₀`, the grid `a`, the stretch
constants `D`, `β`) with every hypothesis of `absorb_grid` except the jump bound, which is `JumpPart`. Then
`majorant_of_chain`: a pathwise bound `f ≤ c₀ + c_f·chainSum` off a null set at a target `(j, k, u)` (with `z` in place of `y`
at the last stretch `k`) and the numerics `c₀ + c_f·2max(K₀, X₀ + D_tot + (2K + 1)εn₅) ≤ T` give the measurable majorant of the
statement with `∫⁻ ≤ T`.
-/

@[expose] public section

open MeasureTheory Finset
open scoped NNReal ENNReal

namespace QD.M8Square

variable {Ω : Type} {mΩ : MeasurableSpace Ω}

/-- The set `Vset` of `absorb_grid`: the values `E[w_{j,k}(u); E'_k]` inside the stretches. -/
def vset (P : Measure Ω) (K jf : ℕ) (E' : ℕ → Set Ω) (a : ℕ → ℝ≥0) (w : ℕ → ℕ → ℝ≥0 → Ω → ℝ) : Set ℝ :=
  {v | ∃ j ≤ jf, ∃ k < K, ∃ u ∈ Set.Icc (a k) (a (k + 1)), v = ∫ ω, (E' k).indicator (w j k u) ω ∂P}

/-- The objects of the grid with the hypotheses of `absorb_grid` other than the jump bound. -/
structure GridPart (P : Measure Ω) where
  K : ℕ
  jf : ℕ
  E : ℕ → Set Ω
  E' : ℕ → Set Ω
  x : ℕ → ℕ → Ω → ℝ
  y : ℕ → ℕ → Ω → ℝ
  w : ℕ → ℕ → ℝ≥0 → Ω → ℝ
  z : ℕ → ℕ → ℝ≥0 → Ω → ℝ
  i₀ : ℕ → ℕ
  a : ℕ → ℝ≥0
  D : ℕ → ℕ → ℝ
  β : ℕ → ℕ → ℝ
  K₀ : ℝ
  X0 : ℝ
  Dtot : ℝ
  βtot : ℝ
  ε : ℝ
  n5 : ℝ
  hE'E : ∀ i, E' i ⊆ E i
  hnext : ∀ i, E (i + 1) ⊆ E' i
  hx0 : ∀ j i ω, ω ∈ E i → 0 ≤ x j i ω
  hy0 : ∀ j i ω, ω ∈ E' i → 0 ≤ y j i ω
  hz0 : ∀ j k u ω, ω ∈ E' k → 0 ≤ z j k u ω
  hx : ∀ j i, i < K → Integrable ((E i).indicator (x j i)) P
  hx' : ∀ j i, i < K → Integrable ((E' i).indicator (x j i)) P
  hy : ∀ j i, i < K → Integrable ((E' i).indicator (y j i)) P
  hz : ∀ j k u, k < K → Integrable ((E' k).indicator (z j k u)) P
  hw : ∀ j k u, k < K → Integrable ((E' k).indicator (w j k u)) P
  hwz : ∀ j k u ω, ω ∈ E' k → w j k u ω ≤ z j k u ω
  hl : ∀ j i, i ≤ K → Integrable ((E i).indicator fun ω => |x j i ω - prevVal (x j) (y j) i ω|) P
  hD : ∀ j i, 0 ≤ D j i
  hβ : ∀ j i, 0 ≤ β j i
  hε : 0 ≤ ε
  hn5 : 0 ≤ n5
  hK₀ : 0 ≤ K₀
  hβt : 0 ≤ βtot
  hDs : ∀ j ≤ jf, ∑ i ∈ range K, D j i ≤ Dtot
  hβs : ∀ j ≤ jf, ∑ i ∈ range K, β j i ≤ βtot
  hκ : βtot + (2 * K + 1) * ε ≤ 1 / 2
  hbdd : BddAbove (vset P K jf E' a w)
  hpre : ∀ j ≤ jf, ∀ k < K, k < i₀ j → ∀ u ∈ Set.Icc (a k) (a (k + 1)),
    ∫ ω, (E' k).indicator (w j k u) ω ∂P ≤ K₀
  hstrB : ∀ B, 0 ≤ B → (∀ v ∈ vset P K jf E' a w, v ≤ B) → ∀ j ≤ jf,
    (∀ i, i₀ j ≤ i → i < K →
      ∫ ω, (E' i).indicator (y j i) ω ∂P ≤ ∫ ω, (E' i).indicator (x j i) ω ∂P + (D j i + B * β j i)) ∧
    (∀ k, i₀ j ≤ k → k < K → ∀ u ∈ Set.Icc (a k) (a (k + 1)),
      ∫ ω, (E' k).indicator (z j k u) ω ∂P ≤ ∫ ω, (E' k).indicator (x j k) ω ∂P + (D j k + B * β j k)) ∧
    (i₀ j < K → ∫ ω, (E (i₀ j)).indicator (x j (i₀ j)) ω ∂P ≤
      X0 + ∫ ω, (E (i₀ j)).indicator (fun ω => |x j (i₀ j) ω - prevVal (x j) (y j) (i₀ j) ω|) ω ∂P)

/-- The jump bound of `absorb_grid` for the objects of `G` (from the start `i₀(j)` on: at `i₀(j)` it gives the start
bound with the value before the start, the third conjunct of `hstrB`), through the last grid point `a_K` (the jump at
`a_K = s_fin` is read by the target `(s_fin, true)`). -/
def JumpPart {P : Measure Ω} (G : GridPart P) : Prop :=
  ∀ B, 0 ≤ B → (∀ v ∈ vset P G.K G.jf G.E' G.a G.w, v ≤ B) → ∀ j ≤ G.jf, ∀ i, G.i₀ j ≤ i → i ≤ G.K →
    ∫ ω, (G.E i).indicator (fun ω => |G.x j i ω - prevVal (G.x j) (G.y j) i ω|) ω ∂P ≤ G.ε * (G.n5 + B)

/-- The chain total of one sample at the target `(j, k, u)`: `chainSum` with `z_{j,k}(u)` in place of `y_{j,k}`. -/
noncomputable def GridPart.chainAt {P : Measure Ω} (G : GridPart P) (j k : ℕ) (u : ℝ≥0) (ω : Ω) : ℝ :=
  open Classical in
  chainSum (fun i => ω ∈ G.E i) (fun i => ω ∈ G.E' i) (fun i => G.x j i ω)
    (fun i => Function.update (G.y j) k (G.z j k u) i ω) (fun i => prevVal (G.x j) (G.y j) i ω) (G.i₀ j) k

/-- The bound `2Y` of `absorb_grid`. -/
noncomputable def GridPart.Y {P : Measure Ω} (G : GridPart P) : ℝ :=
  max G.K₀ (G.X0 + G.Dtot + (2 * G.K + 1) * G.ε * G.n5)

lemma chainSum_congr {e e' f f' : ℕ → Prop} [DecidablePred e] [DecidablePred e'] [DecidablePred f]
    [DecidablePred f'] {x y l : ℕ → ℝ} {i₀ k : ℕ} (hk : i₀ ≤ k) (he : ∀ i ≤ k, (e i ↔ f i))
    (he' : ∀ i ≤ k, (e' i ↔ f' i)) : chainSum e e' x y l i₀ k = chainSum f f' x y l i₀ k := by
  unfold chainSum
  have h1 : (if e i₀ then x i₀ else 0) = if f i₀ then x i₀ else 0 := by
    simp only [he i₀ hk]
  have h2 : ∑ i ∈ Ico i₀ (k + 1), (if e' i then y i - x i else 0) =
      ∑ i ∈ Ico i₀ (k + 1), (if f' i then y i - x i else 0) := sum_congr rfl fun i hi => by
    simp only [he' i (Nat.le_of_lt_succ (mem_Ico.1 hi).2)]
  have h3 : ∑ i ∈ Ioc i₀ k, (if e i then 2 * |x i - l i| else 0) =
      ∑ i ∈ Ioc i₀ k, (if f i then 2 * |x i - l i| else 0) := sum_congr rfl fun i hi => by
    simp only [he i (mem_Ioc.1 hi).2]
  rw [h1, h2, h3]

variable {P : Measure Ω}

/-- **The absorption over the grid**: every element of `Vset` is at most `2Y`. -/
theorem GridPart.vset_le (G : GridPart P) (hJ : JumpPart G) : ∀ v ∈ vset P G.K G.jf G.E' G.a G.w, v ≤ 2 * G.Y := by
  rintro v ⟨j, hj, k, hk, u, hu, rfl⟩
  refine absorb_grid (P := P) (E := G.E) G.hE'E G.hnext G.hx0 G.hy0 G.hx G.hx' G.hy G.hz G.hw G.hwz (fun j i hi => G.hl j i hi.le) G.hD G.hβ
    G.hε G.hn5 G.hK₀ G.hβt G.hDs G.hβs G.hκ G.hbdd G.hpre (fun B hB0 hB j hj => ?_) j hj k hk u hu
  have hV : ∀ v ∈ vset P G.K G.jf G.E' G.a G.w, v ≤ B := by
    rintro v ⟨j, hj, k, hk, u, hu, rfl⟩
    exact hB j hj k hk u hu
  obtain ⟨h1, h2, h3⟩ := G.hstrB B hB0 hV j hj
  refine ⟨h1, h2, fun i hi hiK => hJ B hB0 hV j hj i hi.le hiK.le, fun hK => ?_⟩
  have := hJ B hB0 hV j hj (G.i₀ j) le_rfl hK.le
  linarith [h3 hK]

/-- The chain total equals the one on the events cut after `k`. -/
lemma GridPart.chainAt_eq_cut (G : GridPart P) {j k : ℕ} (u : ℝ≥0) (hk : G.i₀ j ≤ k) (ω : Ω) :
    G.chainAt j k u ω = open Classical in chainSum (fun i => ω ∈ if i ≤ k then G.E i else ∅)
      (fun i => ω ∈ if i ≤ k then G.E' i else ∅) (fun i => G.x j i ω)
      (fun i => Function.update (G.y j) k (G.z j k u) i ω) (fun i => prevVal (G.x j) (G.y j) i ω) (G.i₀ j) k := by
  classical
  unfold GridPart.chainAt
  refine chainSum_congr hk (fun i hi => ?_) (fun i hi => ?_) <;> simp only [hi, ↓reduceIte]

lemma GridPart.integrable_update (G : GridPart P) {j k : ℕ} (u : ℝ≥0) (hkK : k < G.K) :
    ∀ i ≤ k, Integrable ((G.E' i).indicator (Function.update (G.y j) k (G.z j k u) i)) P := by
  intro i hi
  by_cases h : i = k
  · subst h
    rw [Function.update_self]
    exact G.hz j i u hkK
  · rw [Function.update_of_ne h]
    exact G.hy j i (by omega)

lemma GridPart.integrable_chainAt (G : GridPart P) {j k : ℕ} (u : ℝ≥0) (hk : G.i₀ j ≤ k) (hkK : k < G.K) :
    Integrable (G.chainAt j k u) P := by
  classical
  have e : G.chainAt j k u = fun ω => _ := funext (G.chainAt_eq_cut u hk)
  rw [e]
  exact integrable_chainSum (integrable_cut (k := k) fun i hi => G.hx j i (by omega))
    (integrable_cut (k := k) fun i hi => G.hx' j i (by omega)) (integrable_cut (k := k) (G.integrable_update u hkK))
    (integrable_cut (k := k) (f := fun i ω => |G.x j i ω - prevVal (G.x j) (G.y j) i ω|) fun i hi => G.hl j i (by omega))

lemma GridPart.chainAt_nonneg (G : GridPart P) {j k : ℕ} (u : ℝ≥0) (hk : G.i₀ j ≤ k) (ω : Ω) :
    0 ≤ G.chainAt j k u ω := by
  classical
  unfold GridPart.chainAt
  refine chainSum_nonneg hk (fun i h => G.hnext i h) (fun i h => G.hE'E i h) (fun i h1 h2 => ?_) (fun m _ hm hem => ?_)
  · change G.y j i ω = Function.update (G.y j) k (G.z j k u) i ω
    rw [Function.update_of_ne (by omega)]
  · split_ifs with h
    · by_cases hmk : m = k
      · subst hmk
        rw [Function.update_self]
        exact G.hz0 j m u ω h
      · rw [Function.update_of_ne hmk]
        exact G.hy0 j m ω h
    · exact G.hx0 j m ω hem

/-- **The expected chain total** at a target `(j, k, u)` after the stop of `j` starts: at most `2Y`. -/
theorem GridPart.integral_chainAt_le (G : GridPart P) (hJ : JumpPart G) {j k : ℕ} {u : ℝ≥0} (hj : j ≤ G.jf)
    (hk : G.i₀ j ≤ k) (hkK : k < G.K) (hu : u ∈ Set.Icc (G.a k) (G.a (k + 1))) :
    ∫ ω, G.chainAt j k u ω ∂P ≤ 2 * G.Y := by
  classical
  set B := 2 * G.Y with hBdef
  have hY : 0 ≤ G.Y := G.hK₀.trans (le_max_left _ _)
  have hB0 : 0 ≤ B := by positivity
  obtain ⟨hstr, hzk, hinit⟩ := G.hstrB B hB0 (G.vset_le hJ) j hj
  have hjump := hJ B hB0 (G.vset_le hJ) j hj
  have e : G.chainAt j k u = fun ω => _ := funext (G.chainAt_eq_cut u hk)
  rw [e]
  have hle := integral_chainSum_le (P := P) (x := G.x j) (y := fun i => Function.update (G.y j) k (G.z j k u) i)
    (l := prevVal (G.x j) (G.y j)) (i₀ := G.i₀ j) (k := k) (D := fun i => G.D j i + B * G.β j i)
    (J := fun _ => G.ε * (G.n5 + B)) (integrable_cut (k := k) fun i hi => G.hx j i (by omega))
    (integrable_cut (k := k) fun i hi => G.hx' j i (by omega)) (integrable_cut (k := k) (G.integrable_update u hkK))
    (integrable_cut (k := k) (f := fun i ω => |G.x j i ω - prevVal (G.x j) (G.y j) i ω|) fun i hi => G.hl j i (by omega))
    (fun i h1 h2 => by
      simp only [h2, ↓reduceIte]
      by_cases hik : i = k
      · subst hik
        rw [Function.update_self]
        exact hzk i h1 hkK u hu
      · rw [Function.update_of_ne hik]
        exact hstr i h1 (by omega))
    (fun i h1 h2 => by
      simp only [h2, ↓reduceIte]
      exact hjump i h1.le (by omega))
  simp only [hk, ↓reduceIte] at hle
  have hsum : ∑ i ∈ Ico (G.i₀ j) (k + 1), (G.D j i + B * G.β j i) ≤ G.Dtot + B * G.βtot := by
    have hsub : Ico (G.i₀ j) (k + 1) ⊆ range G.K := fun i hi => mem_range.2 (by have := (mem_Ico.1 hi).2; omega)
    refine (sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => add_nonneg (G.hD j i) (mul_nonneg hB0 (G.hβ j i))).trans ?_
    rw [sum_add_distrib, ← mul_sum]
    exact add_le_add (G.hDs j hj) (mul_le_mul_of_nonneg_left (G.hβs j hj) hB0)
  have hcard : ((Ioc (G.i₀ j) k).card : ℝ) ≤ G.K := by
    rw [Nat.card_Ioc]
    exact_mod_cast (by omega : k - G.i₀ j ≤ G.K)
  have hJs : ∑ i ∈ Ioc (G.i₀ j) k, 2 * (G.ε * (G.n5 + B)) ≤ G.K * (2 * (G.ε * (G.n5 + B))) := by
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard (by have := G.hε; have := G.hn5; positivity)
  have hYr : G.X0 + G.Dtot + (2 * G.K + 1) * G.ε * G.n5 ≤ G.Y := le_max_right _ _
  have hκ := G.hκ
  have hinit' := (hinit (by omega)).trans (add_le_add_right (hjump (G.i₀ j) le_rfl (by omega)) _)
  have hεB : 0 ≤ G.ε * B := mul_nonneg G.hε hB0
  nlinarith

/-- The jump at the last grid point `a_K` (read by the target `(s_fin, true)`). -/
noncomputable def GridPart.jumpK (G : GridPart P) (j : ℕ) : Ω → ℝ :=
  (G.E G.K).indicator fun ω => |G.x j G.K ω - prevVal (G.x j) (G.y j) G.K ω|

/-- The chain term of a target, `0` before the stop of `j` starts. -/
noncomputable def GridPart.chainTerm (G : GridPart P) (j k : ℕ) (u : ℝ≥0) (ω : Ω) : ℝ :=
  open Classical in if G.i₀ j ≤ k then G.chainAt j k u ω else 0

lemma GridPart.chainTerm_facts (G : GridPart P) (hJ : JumpPart G) {j k : ℕ} {u : ℝ≥0} (hj : j ≤ G.jf)
    (hkK : k < G.K) (hu : u ∈ Set.Icc (G.a k) (G.a (k + 1))) :
    Integrable (G.chainTerm j k u) P ∧ (∀ ω, 0 ≤ G.chainTerm j k u ω) ∧ ∫ ω, G.chainTerm j k u ω ∂P ≤ 2 * G.Y := by
  have hY : 0 ≤ G.Y := G.hK₀.trans (le_max_left _ _)
  unfold GridPart.chainTerm
  by_cases hk : G.i₀ j ≤ k
  · simp only [hk, ↓reduceIte]
    exact ⟨G.integrable_chainAt u hk hkK, G.chainAt_nonneg u hk, G.integral_chainAt_le hJ hj hk hkK hu⟩
  · simp only [hk, ↓reduceIte, integral_zero]
    exact ⟨integrable_zero _ _ _, fun _ => le_rfl, by linarith⟩

/-- **The measurable majorant from the chain** (item (7'): `absorb_grid` + `exists_majorant`), with the jump at `a_K`. -/
theorem GridPart.majorant_of_chain [IsProbabilityMeasure P] (G : GridPart P) (hJ : JumpPart G) {j k : ℕ} {u : ℝ≥0}
    (hj : j ≤ G.jf) (hi0 : G.i₀ j ≤ G.K) (hkK : k < G.K) (hu : u ∈ Set.Icc (G.a k) (G.a (k + 1))) {f : Ω → ℝ}
    {c₀ cf T : ℝ} (hc₀ : 0 ≤ c₀) (hcf : 0 ≤ cf) {N : Set Ω} (hN : P N = 0)
    (hpath : ∀ ω, ω ∉ N → f ω ≤ c₀ + cf * (G.chainTerm j k u ω + G.jumpK j ω))
    (hnum : c₀ + cf * (2 * G.Y + G.ε * (G.n5 + 2 * G.Y)) ≤ T) :
    ∃ fm : Ω → ℝ≥0∞, Measurable fm ∧ (∀ ω, ENNReal.ofReal (f ω) ≤ fm ω) ∧ ∫⁻ ω, fm ω ∂P ≤ ENNReal.ofReal T := by
  have hY : 0 ≤ G.Y := G.hK₀.trans (le_max_left _ _)
  obtain ⟨hchi, hch0, hchE⟩ := G.chainTerm_facts hJ hj hkK hu
  have hJi : Integrable (G.jumpK j) P := G.hl j G.K le_rfl
  have hJ0 : ∀ ω, 0 ≤ G.jumpK j ω := fun ω => Set.indicator_nonneg (fun _ _ => abs_nonneg _) ω
  have hJE : ∫ ω, G.jumpK j ω ∂P ≤ G.ε * (G.n5 + 2 * G.Y) :=
    hJ (2 * G.Y) (by positivity) (G.vset_le hJ) j hj G.K hi0 le_rfl
  have hsum : Integrable (fun ω => G.chainTerm j k u ω + G.jumpK j ω) P := hchi.add hJi
  have hmul : Integrable (fun ω => cf * (G.chainTerm j k u ω + G.jumpK j ω)) P := hsum.const_mul cf
  have hint : Integrable (fun ω => c₀ + cf * (G.chainTerm j k u ω + G.jumpK j ω)) P := (integrable_const c₀).add hmul
  refine exists_majorant hN hpath hint (Filter.Eventually.of_forall fun ω => ?_) ?_
  · exact add_nonneg hc₀ (mul_nonneg hcf (add_nonneg (hch0 ω) (hJ0 ω)))
  · rw [integral_add (integrable_const c₀) hmul, integral_const_mul, integral_add hchi hJi,
      integral_const, probReal_univ, one_smul]
    have := mul_le_mul_of_nonneg_left (add_le_add hchE hJE) hcf
    linarith

end QD.M8Square
