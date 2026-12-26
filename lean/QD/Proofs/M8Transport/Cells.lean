module

public import QD.Defs.M8.Setup
public import QD.Proofs.M8Transport.Geom
public import QD.Proofs.M8Transport.Quant
public import QD.Proofs.M8Transport.Drop

/-!
# Lemma 13.13: the cell quantiles, the count of the good cells and (13.36) on cells

proof of Lemma 13.13.
-/

public section

open scoped Matrix

namespace QD.M8Transport

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The sites of a cell of `Λ'` which are not pivot sites. -/
@[expose] noncomputable def cellSites {p : ℕ} (c ε : Fin 3 → ℤ) (Θ : ℝ) (𝓔₀ : Fin p → Λ × Fin M) (m : Fin 3 → ℕ) : Finset Λ :=
  Finset.univ.filter fun x : Λ => x.1 ∈ M8.countCell c ε Θ m ∧ x ∉ M8.pivotSites 𝓔₀

/-- `u(Q)` for the cell with index `m`. -/
@[expose] noncomputable def cellU {p : ℕ} (c ε : Fin 3 → ℤ) (Θ cdens ccut : ℝ) (w : Λ × Fin M → ℂ) (𝓔₀ : Fin p → Λ × Fin M)
    (m : Fin 3 → ℕ) : ℝ :=
  M8.cellQuantile cdens ccut (M8.cellSide Θ) w 𝓔₀ (M8.countCell c ε Θ m)

/-- The rank `⌈2 c_dens k³⌉` of the quantile. -/
@[expose] noncomputable def rank (cdens Θ : ℝ) : ℕ :=
  ⌈2 * cdens * (M8.cellSide Θ : ℝ) ^ 3⌉₊

lemma card_cellSites_bounds {p : ℕ} {c ε : Fin 3 → ℤ} (hε : ∀ i, ε i = 1 ∨ ε i = -1) {Θ : ℝ}
    (hΛ : M8.countCube c ε Θ ⊆ Λ) (𝓔₀ : Fin p → Λ × Fin M) {m : Fin 3 → ℕ}
    (hm : m ∈ idxBox ⌊Θ ^ (1.05 : ℝ) / (M8.cellSide Θ : ℝ)⌋₊) :
    M8.cellSide Θ ^ 3 ≤ (cellSites c ε Θ 𝓔₀ m).card + p ∧ (cellSites c ε Θ 𝓔₀ m).card ≤ M8.cellSide Θ ^ 3 := by
  have hsub : M8.countCell c ε Θ m ⊆ Λ :=
    (QD.Lib.CountCells.countCell_subset_countCube c ε Θ m (mem_idxBox.1 hm)).trans hΛ
  have hcard : (M8.countCell c ε Θ m).card = M8.cellSide Θ ^ 3 := card_orientedBox hε _ _
  set A := Finset.univ.filter fun x : Λ => x.1 ∈ M8.countCell c ε Θ m with hA
  have hAc : A.card = M8.cellSide Θ ^ 3 := by
    rw [← hcard]
    refine Finset.card_bij (fun x _ => x.1) (fun x hx => (Finset.mem_filter.1 hx).2)
      (fun x _ y _ h => Subtype.ext h) fun y hy => ?_
    exact ⟨⟨y, hsub hy⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩, rfl⟩
  have h1 : A ⊆ cellSites c ε Θ 𝓔₀ m ∪ M8.pivotSites 𝓔₀ := by
    intro x hx
    by_cases h : x ∈ M8.pivotSites 𝓔₀
    · exact Finset.mem_union_right _ h
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hx).2, h⟩)
  have h2 : (M8.pivotSites 𝓔₀).card ≤ p :=
    Finset.card_image_le.trans_eq (by rw [Finset.card_univ, Fintype.card_fin])
  constructor
  · rw [← hAc]
    exact (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left h2 _))
  · rw [← hAc]
    exact Finset.card_le_card fun x hx =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hx).2.1⟩

/-- The order statistics of a cell: at least `c_dens k³` sites on each side of the quantile. -/
lemma cell_quantile {p : ℕ} {c ε : Fin 3 → ℤ} (hε : ∀ i, ε i = 1 ∨ ε i = -1) {Θ cdens : ℝ}
    (hΛ : M8.countCube c ε Θ ⊆ Λ) (𝓔₀ : Fin p → Λ × Fin M) {m : Fin 3 → ℕ}
    (hm : m ∈ idxBox ⌊Θ ^ (1.05 : ℝ) / (M8.cellSide Θ : ℝ)⌋₊) (hcd : 0 < cdens) (hcd1 : cdens ≤ 1 / 128)
    (hk : 2 ≤ M8.cellSide Θ) (hp : (p : ℝ) ≤ (M8.cellSide Θ : ℝ) ^ 3 / 4) (ccut : ℝ) (w : Λ × Fin M → ℂ) :
    (∃ x ∈ cellSites c ε Θ 𝓔₀ m, M8.logRowSize ccut w x = cellU c ε Θ cdens ccut w 𝓔₀ m) ∧
      cdens * (M8.cellSide Θ : ℝ) ^ 3 ≤ ((cellSites c ε Θ 𝓔₀ m).filter fun x =>
        cellU c ε Θ cdens ccut w 𝓔₀ m ≤ M8.logRowSize ccut w x).card ∧
      cdens * (M8.cellSide Θ : ℝ) ^ 3 ≤ ((cellSites c ε Θ 𝓔₀ m).filter fun x =>
        M8.logRowSize ccut w x ≤ cellU c ε Θ cdens ccut w 𝓔₀ m).card ∧
      ∀ t : ℝ, rank cdens Θ ≤ ((cellSites c ε Θ 𝓔₀ m).filter fun x => t ≤ M8.logRowSize ccut w x).card →
        t ≤ cellU c ε Θ cdens ccut w 𝓔₀ m := by
  have hk8 : (8 : ℝ) ≤ (M8.cellSide Θ : ℝ) ^ 3 := by
    have : (2 : ℝ) ≤ M8.cellSide Θ := by exact_mod_cast hk
    exact le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two this 3)
  set K := (M8.cellSide Θ : ℝ) ^ 3 with hK
  have hcdK : cdens * K ≤ K / 128 := by
    have := mul_le_mul_of_nonneg_right hcd1 (le_trans (by norm_num : (0 : ℝ) ≤ 8) hk8)
    linarith
  have hcdK0 : 0 < cdens * K := mul_pos hcd (lt_of_lt_of_le (by norm_num) hk8)
  have hr0 : 2 * cdens * K ≤ (rank cdens Θ : ℝ) := Nat.le_ceil _
  have hr2 : (rank cdens Θ : ℝ) < 2 * cdens * K + 1 := Nat.ceil_lt_add_one (by nlinarith)
  have hr1 : 1 ≤ rank cdens Θ := by
    rw [rank, Nat.one_le_ceil_iff, ← hK]
    nlinarith
  have hb := (card_cellSites_bounds hε hΛ 𝓔₀ hm).1
  have hb' : K ≤ ((cellSites c ε Θ 𝓔₀ m).card : ℝ) + p := by
    rw [hK]
    exact_mod_cast hb
  have hr : rank cdens Θ ≤ (cellSites c ε Θ 𝓔₀ m).card := by
    have : (rank cdens Θ : ℝ) ≤ ((cellSites c ε Θ 𝓔₀ m).card : ℝ) := by linarith
    exact_mod_cast this
  obtain ⟨h1, h2, h3, h4⟩ := kthLargest_spec (cellSites c ε Θ 𝓔₀ m) (M8.logRowSize ccut w) hr1 hr
  refine ⟨h1, ?_, ?_, h4⟩
  · have : (rank cdens Θ : ℝ) ≤ (((cellSites c ε Θ 𝓔₀ m).filter fun x =>
        cellU c ε Θ cdens ccut w 𝓔₀ m ≤ M8.logRowSize ccut w x).card : ℝ) := by exact_mod_cast h2
    linarith
  · have h5 : (((cellSites c ε Θ 𝓔₀ m).card - rank cdens Θ + 1 : ℕ) : ℝ) ≤
        (((cellSites c ε Θ 𝓔₀ m).filter fun x =>
          M8.logRowSize ccut w x ≤ cellU c ε Θ cdens ccut w 𝓔₀ m).card : ℝ) := by exact_mod_cast h3
    rw [Nat.cast_add, Nat.cast_sub hr, Nat.cast_one] at h5
    linarith

/-- By the choice of `c_dens` a positive fraction of the cells have `u(Q) ≥ t` (proof of Lemma
13.13). -/
lemma card_good_cells {p : ℕ} {c ε : Fin 3 → ℤ} (hε : ∀ i, ε i = 1 ∨ ε i = -1) {Θ cdens cm t : ℝ}
    (hΛ : M8.countCube c ε Θ ⊆ Λ) (𝓔₀ : Fin p → Λ × Fin M) (hcd : 0 < cdens) (hcd1 : cdens ≤ 1 / 128)
    (hcm : cdens < cm / 8) (hk : 2 ≤ M8.cellSide Θ) (hp : (p : ℝ) ≤ (M8.cellSide Θ : ℝ) ^ 3 / 4) (ccut : ℝ)
    (w : Λ × Fin M → ℂ)
    (h : cm * ((M8.countCube c ε Θ).card : ℝ) ≤
      ((Finset.univ.filter fun x : Λ => x.1 ∈ M8.countCube c ε Θ ∧ x ∉ M8.pivotSites 𝓔₀ ∧
        t ≤ M8.logRowSize ccut w x).card : ℝ)) :
    cm / 2 * (⌊Θ ^ (1.05 : ℝ) / (M8.cellSide Θ : ℝ)⌋₊ : ℝ) ^ 3 ≤
      (((idxBox ⌊Θ ^ (1.05 : ℝ) / (M8.cellSide Θ : ℝ)⌋₊).filter fun m =>
        t ≤ cellU c ε Θ cdens ccut w 𝓔₀ m).card : ℝ) := by
  set n := ⌊Θ ^ (1.05 : ℝ) / (M8.cellSide Θ : ℝ)⌋₊ with hn
  set G := (idxBox n).filter fun m => t ≤ cellU c ε Θ cdens ccut w 𝓔₀ m with hG
  set F : (Fin 3 → ℕ) → Finset Λ := fun m =>
    (cellSites c ε Θ 𝓔₀ m).filter fun x => t ≤ M8.logRowSize ccut w x with hF
  set K := (M8.cellSide Θ : ℝ) ^ 3 with hK
  have hK0 : 0 < K := pow_pos (by exact_mod_cast (zero_lt_two.trans_le hk)) 3
  have h1 : (Finset.univ.filter fun x : Λ => x.1 ∈ M8.countCube c ε Θ ∧ x ∉ M8.pivotSites 𝓔₀ ∧
      t ≤ M8.logRowSize ccut w x) ⊆ (idxBox n).biUnion F := by
    intro x hx
    obtain ⟨-, h1, h2, h3⟩ := Finset.mem_filter.1 hx
    obtain ⟨m, hm, hxm⟩ := exists_cell (one_le_two.trans hk) h1
    exact Finset.mem_biUnion.2
      ⟨m, hm, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hxm, h2⟩, h3⟩⟩
  have h2 : ∀ m ∈ idxBox n, ((F m).card : ℝ) ≤ (if m ∈ G then K else 0) + 2 * cdens * K := by
    intro m hm
    split_ifs with hmG
    · have h3 : (F m).card ≤ M8.cellSide Θ ^ 3 :=
        (Finset.card_filter_le _ _).trans (card_cellSites_bounds hε hΛ 𝓔₀ hm).2
      have h4 : ((F m).card : ℝ) ≤ K := by
        rw [hK]
        exact_mod_cast h3
      have := mul_pos hcd hK0
      linarith
    · have h3 : (F m).card < rank cdens Θ := by
        by_contra h3
        exact hmG (Finset.mem_filter.2 ⟨hm, (cell_quantile hε hΛ 𝓔₀ hm hcd hcd1 hk hp ccut w).2.2.2 t
          (not_lt.1 h3)⟩)
      have h4 : ((F m).card : ℝ) + 1 ≤ rank cdens Θ := by exact_mod_cast h3
      have h5 : (rank cdens Θ : ℝ) < 2 * cdens * K + 1 :=
        Nat.ceil_lt_add_one (mul_nonneg (by linarith) hK0.le)
      linarith
  have h3 : ((Finset.univ.filter fun x : Λ => x.1 ∈ M8.countCube c ε Θ ∧ x ∉ M8.pivotSites 𝓔₀ ∧
      t ≤ M8.logRowSize ccut w x).card : ℝ) ≤ (G.card : ℝ) * K + (n : ℝ) ^ 3 * (2 * cdens * K) := by
    have h4 : ((Finset.univ.filter fun x : Λ => x.1 ∈ M8.countCube c ε Θ ∧ x ∉ M8.pivotSites 𝓔₀ ∧
        t ≤ M8.logRowSize ccut w x).card : ℝ) ≤ ∑ m ∈ idxBox n, ((F m).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card h1).trans Finset.card_biUnion_le
    refine h4.trans ((Finset.sum_le_sum h2).trans_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, card_idxBox, Finset.sum_ite_mem,
      Finset.inter_eq_right.2 (by rw [hG]; exact Finset.filter_subset _ _), Finset.sum_const, nsmul_eq_mul,
      nsmul_eq_mul, Nat.cast_pow]
  have h5 : ((M8.countCube c ε Θ).card : ℝ) = K * (n : ℝ) ^ 3 := by
    rw [M8.countCube, card_orientedBox hε, M8.countCubeSide, ← hn, hK]
    push_cast
    ring
  rw [h5] at h
  refine le_of_mul_le_mul_right ?_ hK0
  have h6 : 0 ≤ (cm / 2 - 2 * cdens) * ((n : ℝ) ^ 3 * K) :=
    mul_nonneg (by linarith) (mul_nonneg (by positivity) hK0.le)
  linarith [h.trans h3]

/-! ### Row sizes -/

lemma norm_le_siteRowNorm (w : Λ × Fin M → ℂ) (q : Λ × Fin M) : ‖w q‖ ≤ M8.siteRowNorm w q.1 := by
  unfold M8.siteRowNorm
  refine Real.le_sqrt_of_sq_le ?_
  exact Finset.single_le_sum (f := fun o => ‖w (q.1, o)‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ q.2)

lemma exp_logRowSize {ccut : ℝ} (h : 0 < ccut) (w : Λ × Fin M → ℂ) (x : Λ) :
    Real.exp (M8.logRowSize ccut w x) = max ccut (M8.siteRowNorm w x) :=
  Real.exp_log (lt_max_of_lt_left h)

lemma abs_logRowSize_le {a : ℝ} (ha : 0 ≤ a) (w : Λ × Fin M → ℂ) (x : Λ)
    (hw : M8.siteRowNorm w x ≤ (Real.exp (-a))⁻¹) : |M8.logRowSize (Real.exp (-a)) w x| ≤ a := by
  have h1 : max (Real.exp (-a)) (M8.siteRowNorm w x) ≤ Real.exp a := by
    rw [← Real.exp_neg, neg_neg] at hw
    exact max_le (Real.exp_le_exp.2 (by linarith)) hw
  rw [abs_le]
  constructor
  · exact (Real.log_exp (-a)).symm.le.trans (Real.log_le_log (Real.exp_pos _) (le_max_left _ _))
  · exact (Real.log_le_log (lt_max_of_lt_left (Real.exp_pos _)) h1).trans_eq (Real.log_exp a)

/-! ### (13.36) for the cells (proof of Lemma 13.13) -/

/-- The sum of the decreases of the quantiles over separated good pairs, on the events of Lemma 13.11 and Lemma 13.12. -/
lemma cell_drop (hX : QD.ExteriorPowerFormula.Stmt) {p mc mr : ℕ} {c ε : Fin 3 → ℤ}
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) {Θ cdens a lB CM C Cj η : ℝ} (hΘ : 1 ≤ Θ) (hΛ : M8.countCube c ε Θ ⊆ Λ)
    (hcd : 0 < cdens) (hcd1 : cdens ≤ 1 / 128) (hk : 2 ≤ M8.cellSide Θ)
    (hp : (p : ℝ) ≤ (M8.cellSide Θ : ℝ) ^ 3 / 4) (hpmr : p ≤ mr) (ha : 0 ≤ a) (hlB : 0 ≤ lB) (hCM : 0 ≤ CM)
    (hC : 0 ≤ C) (hCj : 0 ≤ Cj) (hlog : 1 ≤ Real.log Θ)
    (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (hG : ∀ v, ‖Matrix.toEuclideanLin G v‖ ≤ Real.exp lB * ‖v‖)
    (A : Matrix (Fin (p + 1)) (Λ × Fin M) ℂ) (𝓔₀ : Fin p → Λ × Fin M)
    (hw : ∀ x : Λ, x.1 ∈ M8.countCube c ε Θ → M8.siteRowNorm (M8.interpRow η G A 𝓔₀) x ≤ (Real.exp (-a))⁻¹)
    (hbal : M8.IsBalanced Θ (M8.countCube c ε Θ) (M8.interpRow η G A 𝓔₀) 𝓔₀)
    (pr : Fin mc → (Fin 3 → ℕ) × (Fin 3 → ℕ))
    (hpr : ∀ j, (pr j).1 ∈ idxBox ⌊Θ ^ (1.05 : ℝ) / (M8.cellSide Θ : ℝ)⌋₊ ∧
      (pr j).2 ∈ idxBox ⌊Θ ^ (1.05 : ℝ) / (M8.cellSide Θ : ℝ)⌋₊)
    (hmin : ∀ m, 1 ≤ m → m ≤ mc → ∀ σ : Fin m → Fin mc, Function.Injective σ →
      ∀ Q Q' : Fin m → Finset (Fin 3 → ℤ),
      (∀ i, Q i ⊆ M8.countCell c ε Θ (pr (σ i)).1 ∧ Q' i ⊆ M8.countCell c ε Θ (pr (σ i)).2 ∧
        cdens * (M8.cellSide Θ : ℝ) ^ 3 ≤ (Q i).card ∧ cdens * (M8.cellSide Θ : ℝ) ^ 3 ≤ (Q' i).card) →
      ∃ e e' : Fin m × Fin mr → Λ × Fin M, Function.Injective e ∧ Function.Injective e' ∧
        (∀ i s, (e (i, s)).1.1 ∈ Q i ∧ (e' (i, s)).1.1 ∈ Q' i) ∧
        Real.exp (-(CM * (Θ + m * Θ ^ (0.28 : ℝ))) - C * m * mr * Real.log Θ) ≤ ‖(G.submatrix e e').det‖)
    (hjac : ∀ (N : ℕ) (e e' : Fin N → Λ × Fin M), N ≤ mc * mr → Function.Injective e → Function.Injective e' →
      (∀ i, (e i).1.1 ∈ M8.countCube c ε Θ ∧ (e' i).1.1 ∈ M8.countCube c ε Θ) →
      (∀ i, ‖M8.interpRow η G A 𝓔₀ (e' i)‖ ≤ (Real.exp (-a))⁻¹) →
      ‖((M8.interpResolvent η G A 𝓔₀).submatrix e e').det‖ * ∏ i, ‖M8.interpRow η G A 𝓔₀ (e i)‖ ≤
        Real.exp (Cj * Θ) * ∏ i, max (Real.exp (-a)) ‖M8.interpRow η G A 𝓔₀ (e' i)‖) :
    (mr : ℝ) * ∑ j, max 0 (cellU c ε Θ cdens (Real.exp (-a)) (M8.interpRow η G A 𝓔₀) 𝓔₀ (pr j).1 -
        cellU c ε Θ cdens (Real.exp (-a)) (M8.interpRow η G A 𝓔₀) 𝓔₀ (pr j).2) ≤
      Cj * Θ + 2 * p * a + 20 * (mc * mr : ℕ) * Real.log Θ + CM * (Θ + mc * Θ ^ (0.28 : ℝ)) +
        C * mc * mr * Real.log Θ + p * lB + (mc * mr : ℕ) * Real.log Θ := by
  set w := M8.interpRow η G A 𝓔₀ with hwdef
  set U := cellU c ε Θ cdens (Real.exp (-a)) w 𝓔₀ with hU
  have hq := fun (m : Fin 3 → ℕ) (hm : m ∈ idxBox ⌊Θ ^ (1.05 : ℝ) / (M8.cellSide Θ : ℝ)⌋₊) =>
    cell_quantile hε hΛ 𝓔₀ hm hcd hcd1 hk hp (Real.exp (-a)) w
  have hcell : ∀ m ∈ idxBox ⌊Θ ^ (1.05 : ℝ) / (M8.cellSide Θ : ℝ)⌋₊, ∀ x ∈ cellSites c ε Θ 𝓔₀ m,
      x.1 ∈ M8.countCube c ε Θ := fun m hm x hx =>
    QD.Lib.CountCells.countCell_subset_countCube c ε Θ m (mem_idxBox.1 hm) (Finset.mem_filter.1 hx).2.1
  have hUb : ∀ m ∈ idxBox ⌊Θ ^ (1.05 : ℝ) / (M8.cellSide Θ : ℝ)⌋₊, |U m| ≤ a := by
    intro m hm
    obtain ⟨x, hx, h⟩ := (hq m hm).1
    rw [hU, ← h]
    exact abs_logRowSize_le ha w x (hw x (hcell m hm x hx))
  have hlo : ∀ m ∈ idxBox ⌊Θ ^ (1.05 : ℝ) / (M8.cellSide Θ : ℝ)⌋₊, -a ≤ U m := fun m hm =>
    (abs_le.1 (hUb m hm)).1
  set S := Finset.univ.filter fun j => U (pr j).2 < U (pr j).1 with hS
  have hsum : ∑ j, max 0 (U (pr j).1 - U (pr j).2) = ∑ j ∈ S, (U (pr j).1 - U (pr j).2) := by
    rw [hS, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · exact max_eq_right (sub_nonneg.2 h.le)
    · exact max_eq_left (sub_nonpos.2 (not_lt.1 h))
  set m := S.card with hm
  have hmmc : m ≤ mc := (Finset.card_le_univ S).trans_eq (Fintype.card_fin mc)
  have hlog0 : 0 ≤ Real.log Θ := zero_le_one.trans hlog
  have hΘ0 : (0 : ℝ) ≤ Θ := zero_le_one.trans hΘ
  have h28 : (0 : ℝ) ≤ Θ ^ (0.28 : ℝ) := Real.rpow_nonneg hΘ0 _
  rcases Nat.eq_zero_or_pos m with hm0 | hm1
  · rw [hsum, Finset.card_eq_zero.1 hm0, Finset.sum_empty, mul_zero]
    positivity
  set σ : Fin m → Fin mc := fun i => (S.equivFin.symm i).1 with hσ
  have hσi : Function.Injective σ := Subtype.val_injective.comp S.equivFin.symm.injective
  have hσS : ∀ i, U (pr (σ i)).2 < U (pr (σ i)).1 := fun i => (Finset.mem_filter.1 (S.equivFin.symm i).2).2
  have hsum' : ∑ j ∈ S, (U (pr j).1 - U (pr j).2) = ∑ i, (U (pr (σ i)).1 - U (pr (σ i)).2) := by
    rw [← Finset.sum_coe_sort]
    exact (Equiv.sum_comp S.equivFin.symm fun j : S => U (pr j.1).1 - U (pr j.1).2).symm
  set T : Fin m → Finset Λ := fun i => (cellSites c ε Θ 𝓔₀ (pr (σ i)).1).filter fun x =>
    U (pr (σ i)).1 ≤ M8.logRowSize (Real.exp (-a)) w x with hT
  set T' : Fin m → Finset Λ := fun i => (cellSites c ε Θ 𝓔₀ (pr (σ i)).2).filter fun x =>
    M8.logRowSize (Real.exp (-a)) w x ≤ U (pr (σ i)).2 with hT'
  have hsites : ∀ (V : Finset Λ) (n : Fin 3 → ℕ), V ⊆ cellSites c ε Θ 𝓔₀ n →
      M8.sitesOf V ⊆ M8.countCell c ε Θ n := by
    intro V n hV y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hy
    exact (Finset.mem_filter.1 (hV hx)).2.1
  obtain ⟨e, e', he, he', hmem, hdet⟩ := hmin m hm1 hmmc σ hσi (fun i => M8.sitesOf (T i))
    (fun i => M8.sitesOf (T' i)) fun i => by
      refine ⟨hsites _ _ (Finset.filter_subset _ _), hsites _ _ (Finset.filter_subset _ _), ?_, ?_⟩
      · rw [M8.sitesOf, Finset.card_map]
        exact (hq _ (hpr (σ i)).1).2.1
      · rw [M8.sitesOf, Finset.card_map]
        exact (hq _ (hpr (σ i)).2).2.2.1
  have hx : ∀ b : Fin m × Fin mr, (e b).1 ∈ T b.1 := fun b =>
    (Finset.mem_map' (Function.Embedding.subtype _)).1 (hmem b.1 b.2).1
  have hy : ∀ b : Fin m × Fin mr, (e' b).1 ∈ T' b.1 := fun b =>
    (Finset.mem_map' (Function.Embedding.subtype _)).1 (hmem b.1 b.2).2
  have hxΛ : ∀ b, (e b).1.1 ∈ M8.countCube c ε Θ := fun b =>
    hcell _ (hpr (σ b.1)).1 _ (Finset.mem_filter.1 (hx b)).1
  have hyΛ : ∀ b, (e' b).1.1 ∈ M8.countCube c ε Θ := fun b =>
    hcell _ (hpr (σ b.1)).2 _ (Finset.mem_filter.1 (hy b)).1
  have hdep : ∀ b : Fin m × Fin mr, Θ ^ (-20 : ℝ) * Real.exp (U (pr (σ b.1)).1) ≤ ‖w (e b)‖ := by
    intro b
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 (hx b)
    have h3 : -a < M8.logRowSize (Real.exp (-a)) w (e b).1 :=
      lt_of_le_of_lt (hlo _ (hpr (σ b.1)).2) (lt_of_lt_of_le (hσS b.1) h2)
    have h4 : Real.exp (-a) < M8.siteRowNorm w (e b).1 := by
      have h5 := Real.exp_lt_exp.2 h3
      rw [exp_logRowSize (Real.exp_pos _)] at h5
      exact (lt_max_iff.1 h5).resolve_left (lt_irrefl _)
    have h6 : Real.exp (U (pr (σ b.1)).1) ≤ M8.siteRowNorm w (e b).1 := by
      have h7 := Real.exp_le_exp.2 h2
      rwa [exp_logRowSize (Real.exp_pos _), max_eq_right h4.le] at h7
    exact (mul_le_mul_of_nonneg_left h6 (Real.rpow_nonneg hΘ0 _)).trans
      (hbal (e b).1 (hxΛ b) (Finset.mem_filter.1 h1).2.2 (e b).2)
  have harr : ∀ b : Fin m × Fin mr, max (Real.exp (-a)) ‖w (e' b)‖ ≤ Real.exp (U (pr (σ b.1)).2) := by
    intro b
    refine (max_le_max le_rfl (norm_le_siteRowNorm w (e' b))).trans ?_
    rw [← exp_logRowSize (Real.exp_pos _)]
    exact Real.exp_le_exp.2 (Finset.mem_filter.1 (hy b)).2
  have hpN : p ≤ m * mr := hpmr.trans (Nat.le_mul_of_pos_left mr hm1)
  have h := drop_of_minor hX G (M8.interpResolvent η G A 𝓔₀)
    (G.submatrix id 𝓔₀ * (((A * (((Real.sqrt η : ℝ) : ℂ) • G)).submatrix Fin.castSucc id).submatrix id 𝓔₀)⁻¹)
    ((A * (((Real.sqrt η : ℝ) : ℂ) • G)).submatrix Fin.castSucc id) (sub_sub_cancel _ _) e e' he he' hpN hG
    (X := CM * (Θ + m * Θ ^ (0.28 : ℝ)) + C * m * mr * Real.log Θ)
    (le_of_eq_of_le (by rw [neg_add, ← sub_eq_add_neg]) hdet) hΘ w (Real.exp (-a)) (fun i => U (pr (σ i)).1)
    (fun i => U (pr (σ i)).2) (fun i => hUb _ (hpr (σ i)).1) (fun i => hUb _ (hpr (σ i)).2) hdep harr
    (Real.exp_pos _).le (Cj := Cj) fun n f g hn hf hg => by
      refine hjac n (e ∘ f) (e' ∘ g) ?_ (he.comp hf) (he'.comp hg) (fun i => ⟨hxΛ _, hyΛ _⟩) fun i => ?_
      · exact (Nat.le.intro hn).trans (Nat.mul_le_mul_right _ hmmc)
      · exact (norm_le_siteRowNorm w _).trans (hw _ (hyΛ _))
  rw [hsum, hsum']
  refine h.trans ?_
  have hmr : ((m * mr : ℕ) : ℝ) ≤ ((mc * mr : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul_right mr hmmc
  have hmc' : (m : ℝ) ≤ mc := by exact_mod_cast hmmc
  have h1 := mul_le_mul_of_nonneg_right hmr hlog0
  have h2 : ((m * mr : ℕ) : ℝ) * Real.log 2 ≤ ((mc * mr : ℕ) : ℝ) * Real.log Θ := by
    refine mul_le_mul hmr ?_ (Real.log_nonneg one_le_two) (Nat.cast_nonneg _)
    exact (Real.log_le_sub_one_of_pos two_pos).trans (le_trans (by norm_num) hlog)
  have h3 : CM * (Θ + m * Θ ^ (0.28 : ℝ)) ≤ CM * (Θ + mc * Θ ^ (0.28 : ℝ)) :=
    mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right hmc' h28)) hCM
  have h4 : C * m * mr * Real.log Θ ≤ C * mc * mr * Real.log Θ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmc' hC)
      (Nat.cast_nonneg _)) hlog0
  linarith

end QD.M8Transport
