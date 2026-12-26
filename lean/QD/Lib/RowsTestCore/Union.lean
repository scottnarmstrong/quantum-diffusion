module

public import QD.Lib.RowsTestCore.Tail
public import QD.Lib.RowsTestCore.Final
public import QD.Lib.RowsTestCore.Numerics
public import QD.Lib.PersistShared
public import QD.Lib.SphereNet

/-!
# Lemma 18.6, Step 3: the union bound

The index set runs over the prescribed entries, their parameters, the signs, the listed tests, the sites and the points of a
`1/4`-net of the unit sphere of `ℂ^M` (chosen deterministically, before the path). At each index with the sizes of the last
interval in place, `Tail.tail` bounds the set where the variance stays below `varBd` and the martingale part exceeds `2x`,
`x = r²J^{-0.2}/2`, by `4 exp(-J^{38.6}/2)`. Off the union of these sets, on the event of §18 (`path_bounds`), the drift
integral and the martingale part give `|errVal| ≤ 2J^{-0.2}` at the net inputs (`errVal_eq_mart`), and `test_of_net` gives the
event of the lemma with `C_t = 4`. The count is at most `1024 r^{4k+24} 9^{4M}` (`card_index`). `union_bound` leaves the
count as it is; the confidence (`r^{-3}` in Lemma 18.6, any `r^{-D}` in `RowsTestConfClaim`) is the user's.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix NNReal ENNReal

namespace QD.Lib.RowsTestCore

open QD.M13 (rowPair signedRes)
open QD.Lib.DiagonalForms (atSite)

/-- The index of the union bound: entry, two parameters, two signs, test, two sites, two net points. -/
abbrev Idx (Λ : Finset (Fin 3 → ℤ)) (M : ℕ) : Type :=
  (ℝ × ℝ × List ℂ) × ℂ × ℂ × Bool × Bool × (EuclideanSpace ℝ (Fin 3) → ℝ) × Λ × Λ × EuclideanSpace ℂ (Fin M) ×
    EuclideanSpace ℂ (Fin M)

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The pair of fixed inputs of an index. -/
noncomputable def idxPair (S : Matrix Λ Λ ℝ) (r J ν₂ : ℝ) (i : Idx Λ M) : Pair Λ M :=
  netPair S r i.2.2.2.2.2.1 i.2.2.2.2.2.2.1 i.2.2.2.2.2.2.2.1 (i.2.2.2.2.2.2.2.2.1).ofLp (i.2.2.2.2.2.2.2.2.2).ofLp
    (lastTime r J ν₂ i.1.2.1).toNNReal

/-- The set of `Tail.tail`. -/
def tailSet {Ω : Type} (W : LatticeDirection M → ℝ≥0 → Ω → ℝ) (V x : ℝ) (D : Pair Λ M) (z₁ z₂ : ℂ)
    (up₁ up₂ : Bool) : Set Ω :=
  {ω | (∀ s : ℝ≥0, D.sb ≤ s → s ≤ 1 →
      D.var (rawG D.S (fun t => hermitianBM D.S W t ω) z₂ up₂) (rawG D.S (fun t => hermitianBM D.S W t ω) z₁ up₁) s ≤ V) ∧
    2 * x < ‖D.mart (rawG D.S (fun t => hermitianBM D.S W t ω) z₂ up₂) (rawG D.S (fun t => hermitianBM D.S W t ω) z₁ up₁)‖}

/-- The parameters of an entry with `η > 0`. -/
lemma entry_param {J E r ν₁ : ℝ} {n : ℕ} {E' η : ℝ} {U : List ℂ} (h : M13.IsRowsEntry J E r ν₁ n E' η U)
    (hη : 0 < η) {z : ℂ} (hz : z ∈ U) : z.im = η ∧ |z.re - E| ≤ J ^ (-10 : ℝ) := by
  rcases h.2 with ⟨h0, -⟩ | ⟨-, -, h, -⟩
  · exact absurd h0 hη.ne'
  · exact h z hz

/-- An entry has at most two parameters. -/
lemma entry_length {J E r ν₁ : ℝ} {n : ℕ} {E' η : ℝ} {U : List ℂ} (h : M13.IsRowsEntry J E r ν₁ n E' η U) :
    U.length ≤ 2 := by
  rcases h.2 with ⟨-, rfl⟩ | ⟨-, -, -, -, ⟨z, rfl, -⟩ | ⟨z₁, z₂, rfl, -⟩⟩ <;> simp

lemma sum_sq_ofLp {w : EuclideanSpace ℂ (Fin M)} (hw : ‖w‖ = 1) : ∑ o, ‖w.ofLp o‖ ^ 2 = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at hw
  exact hw

/-- The norm of the drift integral over the last interval. -/
lemma norm_timeIntegral_le {D : Pair Λ M} {G₂ G₁ : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {B : ℝ}
    (hsb : D.sb ≤ 1) (h : ∀ s : ℝ≥0, D.sb ≤ s → s ≤ 1 → ‖D.drift G₂ G₁ s‖ ≤ B) :
    ‖timeIntegral (fun s => D.drift G₂ G₁ s) D.sb 1‖ ≤ B * (1 - (D.sb : ℝ)) := by
  unfold timeIntegral
  have hsb' : (D.sb : ℝ) ≤ ((1 : ℝ≥0) : ℝ) := by exact_mod_cast hsb
  have e : |((1 : ℝ≥0) : ℝ) - D.sb| = 1 - (D.sb : ℝ) := by rw [abs_of_nonneg (by linarith)]; simp
  rw [← e]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
  rw [Set.uIoc_of_le hsb'] at ht
  have h0 : 0 ≤ t := (NNReal.coe_nonneg _).trans ht.1.le
  refine h _ ?_ ?_
  · rw [← Real.toNNReal_coe (r := D.sb)]; exact Real.toNNReal_le_toNNReal ht.1.le
  · exact Real.toNNReal_le_one.2 (by simpa using ht.2)

/-- The size of the index set. -/
lemma card_index [Nonempty Λ] {r : ℝ} {k : ℕ} (hr1 : 1 ≤ r) (hΛ : IsCubeOfSide Λ ⌈r ^ 4⌉₊)
    {𝓛 : List (ℝ × ℝ × List ℂ)} {Lf : List (EuclideanSpace ℝ (Fin 3) → ℝ)} {N : Finset (EuclideanSpace ℂ (Fin M))}
    (hlen : ∀ e ∈ 𝓛, e.2.2.length ≤ 2) (hL : (𝓛.length : ℝ) ≤ r ^ k) (hLf : (Lf.length : ℝ) ≤ r ^ k)
    (hN : (N.card : ℝ) ≤ 9 ^ (2 * M)) [DecidableEq (ℝ × ℝ × List ℂ)] [DecidableEq (EuclideanSpace ℝ (Fin 3) → ℝ)] :
    (((𝓛.toFinset ×ˢ ((𝓛.flatMap fun e => e.2.2).toFinset ×ˢ ((𝓛.flatMap fun e => e.2.2).toFinset ×ˢ
      ((Finset.univ : Finset Bool) ×ˢ ((Finset.univ : Finset Bool) ×ˢ (Lf.toFinset ×ˢ ((Finset.univ : Finset Λ) ×ˢ
        ((Finset.univ : Finset Λ) ×ˢ (N ×ˢ N))))))))) : Finset (Idx Λ M)).card : ℝ) ≤
      1024 * r ^ (4 * k + 24) * 9 ^ (4 * M) := by
  have hZ : (((𝓛.flatMap fun e => e.2.2).toFinset.card : ℕ) : ℝ) ≤ 2 * r ^ k := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hL (by norm_num))
    have h1 := List.toFinset_card_le (𝓛.flatMap fun e => e.2.2)
    have h2 : (𝓛.flatMap fun e => e.2.2).length ≤ 2 * 𝓛.length := by
      rw [List.length_flatMap]
      have := List.sum_le_length_nsmul (𝓛.map fun e => e.2.2.length) 2 (by
        intro n hn
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 hn
        exact hlen e he)
      simpa [mul_comm] using this
    exact_mod_cast h1.trans h2
  have hLc : ((𝓛.toFinset.card : ℕ) : ℝ) ≤ r ^ k := le_trans (by exact_mod_cast List.toFinset_card_le 𝓛) hL
  have hLfc : ((Lf.toFinset.card : ℕ) : ℝ) ≤ r ^ k := le_trans (by exact_mod_cast List.toFinset_card_le Lf) hLf
  have hΛc : ((Finset.univ : Finset Λ).card : ℝ) ≤ 8 * r ^ 12 := by
    rw [Finset.card_univ, Fintype.card_coe, QD.Lib.PersistShared.card_cube hΛ]
    push_cast
    have h1 : (⌈r ^ 4⌉₊ : ℝ) ≤ 2 * r ^ 4 := by
      have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ r ^ 4)
      have : 1 ≤ r ^ 4 := one_le_pow₀ hr1
      linarith
    calc (⌈r ^ 4⌉₊ : ℝ) ^ 3 ≤ (2 * r ^ 4) ^ 3 := by gcongr
      _ = 8 * r ^ 12 := by ring
  simp only [Finset.card_product, Nat.cast_mul]
  have hb : ((Finset.univ : Finset Bool).card : ℝ) = 2 := by simp
  rw [hb]
  calc _ ≤ r ^ k * ((2 * r ^ k) * ((2 * r ^ k) * (2 * (2 * (r ^ k * ((8 * r ^ 12) * ((8 * r ^ 12) *
        (9 ^ (2 * M) * 9 ^ (2 * M))))))))) := by gcongr
    _ = 1024 * r ^ (4 * k + 24) * 9 ^ (4 * M) := by ring

/-- **The union bound**, with the count of the index set left as it is: the probability is at most
`1024 r^{4k+24} 9^{4M} · 4 exp(-1/(2 (J^{-19.3})²))`. General form of `QD.RowsTest.core` (which bounds this by `4 r^{-3}`). -/
theorem union_bound (hEv : QD.RowsEvolution.Stmt) (hItoF : QD.ItoFormula.Stmt) (hVille : QD.SupermartingaleMaximal.Stmt)
    {cstar a₀ b₀ a b : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) (ha₀ : -2 < a₀) (hab₀ : a₀ ≤ b₀) (hb₀ : b₀ < 2)
    {p : M9.Params} {κ : M13.RowsConstants} {μ : ℝ} {c : Cond} (hc : ∀ x j, cstar ≤ c x j)
    (hdeg : ∀ x, c.degree x ≤ 1 / 2) {j k : ℕ} (hM1 : 1 ≤ M) {r E C ν₁ ν₂ J : ℝ}
    (hJ : lengthJ M p.B j = J) [Nonempty Λ] (hΛ : IsCubeOfSide Λ ⌈r ^ 4⌉₊) {𝒢 : Finpartition Λ}
    {𝓛 : List (ℝ × ℝ × List ℂ)} {Ta : Finset ℝ≥0} {Lf : List (EuclideanSpace ℝ (Fin 3) → ℝ)}
    (hE : E ∈ Set.Icc a b) (h0 : (E, 0, [(E : ℂ)]) ∈ 𝓛)
    (hent : ∀ e ∈ 𝓛, M13.IsRowsEntry J E r ν₁ ⌈r ^ 4⌉₊ e.1 e.2.1 e.2.2)
    (hL : (𝓛.length : ℝ) ≤ r ^ k) (hLf : (Lf.length : ℝ) ≤ r ^ k) (hr : J ^ (200 : ℝ) ≤ r)
    (hC : 1 ≤ C) (hlogC : 2 * Real.log C + 20 ≤ Real.log J) (hJ40 : 40 ≤ J)
    (hmarg : J ^ (-10 : ℝ) ≤ min (a - a₀) (b₀ - b))
    (hν₀ : 0 ≤ p.ν₀) (hν₀' : p.ν₀ ≤ 1 / 100) (hν₁ : 0 ≤ ν₁) (hν₁' : ν₁ ≤ 1 / 1000) (hν₂ : 0 ≤ ν₂)
    (hν₂' : ν₂ ≤ 1 / 1000) (hν : ν₁ ≤ 2 * ν₂)
    {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W)
    (hPB : ∀ ω, M13.RowsEvent p κ μ c M j Λ ⌈r ^ 4⌉₊ 𝒢 𝓛 Ta (fun s => hermitianBM (walkMatrix c Λ) W s ω) →
      ∀ e ∈ 𝓛, 0 < e.2.1 → J ^ (-ν₁) ≤ r ^ 2 * e.2.1 → r ^ 2 * e.2.1 ≤ J ^ ν₁ →
      ∀ z₁ ∈ e.2.2, ∀ z₂ ∈ e.2.2, r ^ 2 * (|z₁.re - E| + |z₂.re - E|) ≤ 2 * J ^ ν₁ → ∀ up₁ up₂ : Bool,
      ∀ f ∈ Lf, ∀ (x₀ y : Λ) (v₂ v₁ : Fin M → ℂ), ∑ o, ‖v₂ o‖ ^ 2 = 1 → ∑ o, ‖v₁ o‖ ^ 2 = 1 →
        PairBounds C r J p.ν₀ ν₁ ν₂ e.2.1 (timeOf J)
          (netPair (walkMatrix c Λ) r f x₀ y v₂ v₁ (lastTime r J ν₂ e.2.1).toNNReal)
          (rawG (walkMatrix c Λ) (fun s => hermitianBM (walkMatrix c Λ) W s ω) z₂ up₂)
          (rawG (walkMatrix c Λ) (fun s => hermitianBM (walkMatrix c Λ) W s ω) z₁ up₁)) :
    P {ω | M13.RowsEvent p κ μ c M j Λ ⌈r ^ 4⌉₊ 𝒢 𝓛 Ta (fun s => hermitianBM (walkMatrix c Λ) W s ω) ∧
        ¬ M13.RowsTestEvent p 4 ν₁ ν₂ c M j Λ r E 𝓛 Lf (fun s => hermitianBM (walkMatrix c Λ) W s ω)} ≤
      ENNReal.ofReal (1024 * r ^ (4 * k + 24) * 9 ^ (4 * M) *
        (4 * Real.exp (-(1 / (2 * (J ^ (-19.3 : ℝ)) ^ 2))))) := by
  classical
  obtain ⟨N, hN, hNc⟩ := QD.Lib.SphereNet.exists_net M (by norm_num : (0 : ℝ) < 1 / 4)
  have hNc' : (N.card : ℝ) ≤ 9 ^ (2 * M) := hNc.trans (le_of_eq (by norm_num))
  have hJ1 : 1 ≤ J := by linarith
  have hJ0 : 0 < J := by linarith
  have hr0 : 0 < r := (Real.rpow_pos_of_pos hJ0 _).trans_le hr
  have hr1 : 1 ≤ r := (Real.one_le_rpow hJ1 (by norm_num)).trans hr
  have hM0 : 0 < M := hM1
  have hcn : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  have hX : 0 < r ^ 2 * J ^ (-0.2 : ℝ) / 2 := by positivity
  have hLp : 0 < J ^ (-19.3 : ℝ) := Real.rpow_pos_of_pos hJ0 _
  have hsJ0 : 0 < timeOf J := by
    unfold timeOf
    have : J ^ (-2 : ℝ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by norm_num)
    linarith
  -- the index set and the sets of `Tail.tail`
  let Z : Finset ℂ := (𝓛.flatMap fun e => e.2.2).toFinset
  let I : Finset (Idx Λ M) := 𝓛.toFinset ×ˢ (Z ×ˢ (Z ×ˢ ((Finset.univ : Finset Bool) ×ˢ
    ((Finset.univ : Finset Bool) ×ˢ (Lf.toFinset ×ˢ ((Finset.univ : Finset Λ) ×ˢ ((Finset.univ : Finset Λ) ×ˢ
      (N ×ˢ N))))))))
  let Good : Idx Λ M → Prop := fun i => i.1 ∈ 𝓛 ∧ 0 < i.1.2.1 ∧ J ^ (-ν₁) ≤ r ^ 2 * i.1.2.1 ∧
    i.2.1 ∈ i.1.2.2 ∧ i.2.2.1 ∈ i.1.2.2 ∧ 0 < lastTime r J ν₂ i.1.2.1 ∧ lastTime r J ν₂ i.1.2.1 < 1
  let T : Idx Λ M → Set Ω := fun i => {ω | Good i ∧ ω ∈ tailSet W (varBd C r J p.ν₀ ν₁ ν₂ i.1.2.1)
    (r ^ 2 * J ^ (-0.2 : ℝ) / 2) (idxPair (walkMatrix c Λ) r J ν₂ i) i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2.1}
  -- each set
  have hT : ∀ i, P (T i) ≤ 4 * ENNReal.ofReal (Real.exp (-(1 / (2 * (J ^ (-19.3 : ℝ)) ^ 2)))) := by
    intro i
    by_cases hg : Good i
    · obtain ⟨he, hη, hlo, hz₁, hz₂, hl0, hl1⟩ := hg
      have hzr : ∀ z ∈ i.1.2.2, z.re ∈ Set.Icc a₀ b₀ ∧ 0 < z.im := fun z hz => by
        obtain ⟨him, hre⟩ := entry_param (hent _ he) hη hz
        have h1 := (abs_le.1 hre)
        have h2 := min_le_left (a - a₀) (b₀ - b)
        have h3 := min_le_right (a - a₀) (b₀ - b)
        exact ⟨⟨by linarith [hE.1], by linarith [hE.2]⟩, him ▸ hη⟩
      obtain ⟨hτ, hτ0⟩ := one_sub_sb hl0 hl1
      have hsb : (idxPair (walkMatrix c Λ) r J ν₂ i).sb ≤ 1 := Real.toNNReal_le_one.2 hl1.le
      have hV : varBd C r J p.ν₀ ν₁ ν₂ i.1.2.1 * (1 - ((idxPair (walkMatrix c Λ) r J ν₂ i).sb : ℝ)) ≤
          (r ^ 2 * J ^ (-0.2 : ℝ) / 2 * J ^ (-19.3 : ℝ)) ^ 2 := by
        change varBd C r J p.ν₀ ν₁ ν₂ i.1.2.1 * (1 - (((lastTime r J ν₂ i.1.2.1).toNNReal : ℝ≥0) : ℝ)) ≤ _
        rw [hτ]
        exact var_num' hC hJ1 hlogC hr hη hlo hτ0.le hν₀ hν₀' hν₁ hν₁' hν₂ hν₂'
      have ht := tail hEv hItoF hVille hc0 hc1 ha₀ hab₀ hb₀ hΛ hc hdeg hM1 (hzr _ hz₁).1 (hzr _ hz₂).1 (hzr _ hz₁).2
        (hzr _ hz₂).2 i.2.2.2.1 i.2.2.2.2.1 hW (idxPair (walkMatrix c Λ) r J ν₂ i) rfl hsb hX (mul_pos hX hLp) hV
      have e : (r ^ 2 * J ^ (-0.2 : ℝ) / 2) ^ 2 / (2 * (r ^ 2 * J ^ (-0.2 : ℝ) / 2 * J ^ (-19.3 : ℝ)) ^ 2) =
          1 / (2 * (J ^ (-19.3 : ℝ)) ^ 2) := by
        field_simp
      rw [e] at ht
      exact (measure_mono fun ω hω => hω.2).trans ht
    · have : T i = ∅ := Set.eq_empty_of_forall_notMem fun ω hω => hg hω.1
      rw [this, measure_empty]; exact bot_le
  -- the event of the lemma off the union
  have hsub : {ω | M13.RowsEvent p κ μ c M j Λ ⌈r ^ 4⌉₊ 𝒢 𝓛 Ta (fun s => hermitianBM (walkMatrix c Λ) W s ω) ∧
      ¬ M13.RowsTestEvent p 4 ν₁ ν₂ c M j Λ r E 𝓛 Lf (fun s => hermitianBM (walkMatrix c Λ) W s ω)} ⊆
      ⋃ i ∈ I, T i := by
    rintro ω ⟨hev, hnt⟩
    by_contra hno
    simp only [Set.mem_iUnion, not_exists] at hno
    refine hnt ?_
    subst hJ
    have hfin : 2 * (2 * lengthJ M p.B j ^ (-0.2 : ℝ)) * lengthJ M p.B j ^ p.ν₀ ≤
        4 * lengthJ M p.B j ^ (-0.1 : ℝ) := by
      have : lengthJ M p.B j ^ (-0.2 : ℝ) * lengthJ M p.B j ^ p.ν₀ ≤ lengthJ M p.B j ^ (-0.1 : ℝ) := by
        rw [← Real.rpow_add hJ0]; exact Real.rpow_le_rpow_of_exponent_le hJ1 (by linarith)
      linarith
    refine test_of_net hcn hdeg hM0 (fun s => QD.Lib.M6Path.isHermitian_input _ _) hev h0 hJ1 hN (by positivity) hfin
      (fun e he hη z hz => (entry_param (hent e he) hη hz).1)
      (fun e he hη hhi => lastTime_le_one hr0 hJ1 hν hhi) ?_
    intro e he hη hlo hhi z₁ hz₁ z₂ hz₂ hre up₁ up₂ f hf x₀ y w₂ hw₂ w₁ hw₁
    obtain ⟨hsJ, hlt1, hdr, hvar⟩ := hPB ω hev e he hη hlo hhi z₁ hz₁ z₂ hz₂ hre up₁ up₂ f hf x₀ y _ _
      (sum_sq_ofLp (hN.1 w₂ hw₂)) (sum_sq_ofLp (hN.1 w₁ hw₁))
    have hl0 : 0 < lastTime r (lengthJ M p.B j) ν₂ e.2.1 := hsJ0.trans hsJ
    obtain ⟨hτ, hτ0⟩ := one_sub_sb hl0 hlt1
    have hZ₁ : z₁ ∈ Z := List.mem_toFinset.2 (List.mem_flatMap.2 ⟨e, he, hz₁⟩)
    have hZ₂ : z₂ ∈ Z := List.mem_toFinset.2 (List.mem_flatMap.2 ⟨e, he, hz₂⟩)
    have hmem : ((e, z₁, z₂, up₁, up₂, f, x₀, y, w₂, w₁) : Idx Λ M) ∈ I :=
      Finset.mem_product.2 ⟨List.mem_toFinset.2 he, Finset.mem_product.2 ⟨hZ₁, Finset.mem_product.2 ⟨hZ₂,
        Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_product.2
          ⟨List.mem_toFinset.2 hf, Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_product.2 ⟨Finset.mem_univ _,
            Finset.mem_product.2 ⟨hw₂, hw₁⟩⟩⟩⟩⟩⟩⟩⟩⟩
    have hmart := hno _ hmem
    have hm : ‖(netPair (walkMatrix c Λ) r f x₀ y w₂.ofLp w₁.ofLp (lastTime r (lengthJ M p.B j) ν₂ e.2.1).toNNReal).mart
        (rawG (walkMatrix c Λ) (fun s => hermitianBM (walkMatrix c Λ) W s ω) z₂ up₂)
        (rawG (walkMatrix c Λ) (fun s => hermitianBM (walkMatrix c Λ) W s ω) z₁ up₁)‖ ≤
        2 * (r ^ 2 * lengthJ M p.B j ^ (-0.2 : ℝ) / 2) := by
      by_contra hc
      exact hmart ⟨⟨he, hη, hlo, hz₁, hz₂, hl0, hlt1⟩, hvar, lt_of_not_ge hc⟩
    have hsb : (netPair (walkMatrix c Λ) r f x₀ y w₂.ofLp w₁.ofLp
        (lastTime r (lengthJ M p.B j) ν₂ e.2.1).toNNReal).sb ≤ 1 := Real.toNNReal_le_one.2 hlt1.le
    have hI := norm_timeIntegral_le hsb hdr
    rw [show 1 - (((netPair (walkMatrix c Λ) r f x₀ y w₂.ofLp w₁.ofLp
        (lastTime r (lengthJ M p.B j) ν₂ e.2.1).toNNReal).sb : ℝ≥0) : ℝ) = lastTau r (lengthJ M p.B j) ν₂ e.2.1
        from hτ] at hI
    have hdn := drift_num' hC hJ1 hlogC hr hη hlo hτ0.le hν₀ hν₀' hν₁ hν₁' hν₂ hν₂'
    have heq := errVal_eq_mart r (netPair (walkMatrix c Λ) r f x₀ y w₂.ofLp w₁.ofLp
        (lastTime r (lengthJ M p.B j) ν₂ e.2.1).toNNReal)
      (rawG (walkMatrix c Λ) (fun s => hermitianBM (walkMatrix c Λ) W s ω) z₂ up₂)
      (rawG (walkMatrix c Λ) (fun s => hermitianBM (walkMatrix c Λ) W s ω) z₁ up₁)
    rw [show 1 - (((netPair (walkMatrix c Λ) r f x₀ y w₂.ofLp w₁.ofLp
        (lastTime r (lengthJ M p.B j) ν₂ e.2.1).toNNReal).sb : ℝ≥0) : ℝ) = lastTau r (lengthJ M p.B j) ν₂ e.2.1
        from hτ] at heq
    refine (le_of_eq (congrArg norm heq)).trans ?_
    have hn : ‖((r ^ 2)⁻¹ : ℂ)‖ = (r ^ 2)⁻¹ := by
      rw [norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    rw [norm_mul, hn]
    have hr2 : 0 < (r ^ 2)⁻¹ := by positivity
    calc _ ≤ (r ^ 2)⁻¹ * (2 * (r ^ 2 * lengthJ M p.B j ^ (-0.2 : ℝ) / 2) +
          lastTau r (lengthJ M p.B j) ν₂ e.2.1 * driftBd C r (lengthJ M p.B j) p.ν₀ ν₁ ν₂ e.2.1) :=
        mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hm (hI.trans_eq (mul_comm _ _)))) hr2.le
      _ = lengthJ M p.B j ^ (-0.2 : ℝ) + (r ^ 2)⁻¹ * (lastTau r (lengthJ M p.B j) ν₂ e.2.1 *
          driftBd C r (lengthJ M p.B j) p.ν₀ ν₁ ν₂ e.2.1) := by field_simp
      _ ≤ _ := by linarith
  have hlen : ∀ e ∈ 𝓛, e.2.2.length ≤ 2 := fun e he => entry_length (hent e he)
  have hcard : (I.card : ℝ) ≤ 1024 * r ^ (4 * k + 24) * 9 ^ (4 * M) := card_index hr1 hΛ hlen hL hLf hNc'
  calc _ ≤ P (⋃ i ∈ I, T i) := measure_mono hsub
    _ ≤ ∑ i ∈ I, P (T i) := measure_biUnion_finset_le I T
    _ ≤ ∑ i ∈ I, 4 * ENNReal.ofReal (Real.exp (-(1 / (2 * (J ^ (-19.3 : ℝ)) ^ 2)))) :=
        Finset.sum_le_sum fun i _ => hT i
    _ = ENNReal.ofReal ((I.card : ℝ) * (4 * Real.exp (-(1 / (2 * (J ^ (-19.3 : ℝ)) ^ 2))))) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
          ENNReal.ofReal_mul (by norm_num)]
        simp
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard (by positivity))

end QD.Lib.RowsTestCore
