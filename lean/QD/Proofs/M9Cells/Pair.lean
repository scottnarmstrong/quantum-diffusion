module

public import QD.Statements.M5.GPairs
public import QD.Proofs.M9Cells.Good
public import QD.Proofs.M9Cells.Region
public import QD.Proofs.M9Cells.Geometry
public import QD.Proofs.M9Cells.BMEmbed
public import QD.Proofs.M9Cells.Embed
public import QD.Proofs.M9Cells.Convert
public import QD.Lib.M6Path
public import QD.Lib.RangeOne
public import QD.Lib.BlockRunDeter

/-!
# A good pair from the auxiliary estimates

proof of Lemma 14.5: on the auxiliary cube `Λ_aux ⊆ Λ`, Lemma 9.13 applies to `H_aux` at `E_* + ik^{-2}`
once the `X⁺` estimate, the block bounds from the cells to `∂Ω ∪ ∂⁺Ω`, and `‖H_aux‖ ≤ k` hold; its conclusions are the two
clauses of the good pair for `H`, since `H_aux` and `H` agree on `Ω⁺` (`QD.M9Cells.goodPair_of_aux`).
-/

@[expose] public section

open Matrix
open QD.Lib.SupDist
open scoped NNReal Matrix.Norms.L2Operator

namespace QD.M9Cells

/-- The deterministic step: the auxiliary estimates and the norm bound give a good pair. -/
theorem pair_good (hGP : QD.GPairs.Stmt) {β cstar ρ : ℝ} (hβ : -2 < -β) (hββ : -β ≤ β) (hβ2 : β < 2)
    (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) (hρ : 0 < ρ) :
    ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
    ∀ (Λ Λa : Finset (Fin 3 → ℤ)) (n' : ℕ), IsCubeOfSide Λa n' → Λa ⊆ Λ →
    ∀ (a₀ : Fin 3 → ℤ) (i : Fin 3) (sg : ℤ), (sg = 1 ∨ sg = -1) →
    cube a₀ k ∪ cube (a₀ + (sg * k) • coordVec i) k ⊆ Λ →
    (∀ y ∈ Λ, supDist y a₀ ≤ 2 * k + ⌈(k : ℝ) ^ (1.02 : ℝ)⌉₊ + 2 → y ∈ Λa) →
    ((2 * ((2 * k + ⌈(k : ℝ) ^ (1.02 : ℝ)⌉₊ + 1 : ℕ) : ℝ) + 1) ^ 3 ≤ (k : ℝ) ^ (3.1 : ℝ)) →
    ∀ cd : Cond, (∀ x j, cstar ≤ cd x j) → (∀ x, cd.degree x ≤ 1 / 2) →
    ∀ E : ℝ, E ∈ Set.Icc (-β) β → ∀ M : ℕ, 1 ≤ M →
    ∀ {Ωt : Type} (W : LatticeDirection M → ℝ≥0 → Ωt → ℝ) (ω : Ωt),
      AuxGood (walkMatrix cd Λa) (hermitianBM (walkMatrix cd Λa) W 1 ω) E k c ⌈(k : ℝ) ^ (1.02 : ℝ)⌉₊ →
      matOpNorm (hermitianBM (walkMatrix cd Λa) W 1 ω) ≤ k →
      M8.IsGoodPair ρ c E k Λ (cube a₀ k) (cube (a₀ + (sg * k) • coordVec i) k)
        (hermitianBM (walkMatrix cd Λ) W 1 ω) := by
  obtain ⟨c, hc, k₀, hk⟩ := hGP (-β) β hβ hββ hβ2 cstar hc0 hc1 (min ρ 1) (lt_min hρ one_pos) (min_le_right _ _)
  refine ⟨c, hc, k₀, fun k hk₀ Λ Λa n' hΛa hsub a₀ i sg hsg hQΛ hball hcard cd hcl hcd E hE M hM Ωt W ω hX hN => ?_⟩
  set Q := cube a₀ k with hQdef
  set Q' := cube (a₀ + (sg * k) • coordVec i) k with hQ'def
  set R : ℕ := ⌈(k : ℝ) ^ (1.02 : ℝ)⌉₊ with hR
  set Ω : Finset Λ := M8.pairRegion Λ Q Q' k with hΩ
  have hQ : ∀ y ∈ Q ∪ Q', supDist y a₀ ≤ 2 * k := fun y hy => supDist_pair_le hsg hy
  have hΩa : ∀ x ∈ Ω, x.1 ∈ Λa := fun x hx => pair_sub hQ hball hx
  have hnb : ∀ x ∈ Ω, ∀ y : Λ, (IsNNBond x.1 y.1 ∨ IsNNBond y.1 x.1) → y.1 ∈ Λa :=
    fun x hx y hxy => pair_nb hQ hball hx y hxy
  set Sa := walkMatrix cd Λa with hSa
  set Ha := hermitianBM Sa W 1 ω with hHa
  set H := hermitianBM (walkMatrix cd Λ) W 1 ω with hH
  have hag : ∀ p q : Λa × Fin M, siteIncl hsub p.1 ∈ M8.regionPlus Ω → siteIncl hsub q.1 ∈ M8.regionPlus Ω →
      Ha p q = H (incl hsub p) (incl hsub q) := by
    intro p q hp hq
    refine hermitianBM_incl hsub _ _ W 1 ω p q fun x y hx _ => walkMatrix_incl hsub cd x y ?_
    rcases hx with rfl | rfl
    · exact plus_nb hsub hQ hball hp
    · exact plus_nb hsub hQ hball hq
  set Ωs := M8.sitesOf Ω with hΩs
  set Ωa := toA Λa Ωs with hΩadef
  have hsubΩ : Q ∪ Q' ⊆ Ωs := by
    intro y hy
    have hyΛ : y ∈ Λ := hQΛ hy
    refine (mem_sitesOf (x := ⟨y, hyΛ⟩)).2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, y, hy, ?_⟩)
    rw [QD.Lib.BlockRun.supDist_self']
    exact Nat.zero_le _
  have hΩsub : Ωs ⊆ Λa := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hy
    exact hΩa x hx
  have hmemΩa : ∀ y : Λa, y ∈ Ωa ↔ siteIncl hsub y ∈ Ω := fun y => mem_toA_sitesOf hsub
  have hfarΩ : ∀ y : Λa, y ∉ Ωa → ∀ x ∈ Q ∪ Q', R < supDist y.1 x := by
    intro y hy x hx
    by_contra hcon
    push Not at hcon
    exact hy ((hmemΩa y).2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, x, hx, hcon⟩))
  have hplus : ∀ y : Λa, y ∈ Ωa ∪ outerBoundary (nnGraph Λa) Ωa → siteIncl hsub y ∈ M8.regionPlus Ω := by
    intro y hy
    rcases Finset.mem_union.1 hy with h | h
    · exact Finset.mem_union_left _ ((hmemΩa y).1 h)
    · exact Finset.mem_union_right _ ((mem_outer_iff hsub hΩa y).1 h)
  have hHerm : Ha.IsHermitian := QD.Lib.M6Path.isHermitian_input Sa _
  have hrange : ∀ x y : Λa, x ∈ Ωa → y ∉ Ωa ∪ outerBoundary (nnGraph Λa) Ωa → block Ha x y = 0 := by
    intro x y hx hy
    have hxy : x ≠ y := fun h => hy (Finset.mem_union_left _ (h ▸ hx))
    refine QD.Lib.RangeOne.isRangeOne_sum_direction Sa _ x y hxy fun hnn => hy (Finset.mem_union_right _ ?_)
    unfold outerBoundary
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, nnGraph, SimpleGraph.fromRel_adj]
    exact ⟨fun h => hy (Finset.mem_union_left _ h), x, hx, hxy, Or.inl hnn⟩
  have hcard' : ((Ωa ∪ outerBoundary (nnGraph Λa) Ωa).card : ℝ) ≤ (k : ℝ) ^ (3.1 : ℝ) := by
    refine le_trans ?_ hcard
    refine card_ball_le a₀ _ _ fun x hx => ?_
    exact near_plus (Λ := Λ) hQ (hplus x hx)
  have hnorm : ‖rectBlock Ha (orbitalsOf M Ωa) (orbitalsOf M ((Ωa ∪ outerBoundary (nnGraph Λa) Ωa) \ Ωa))‖ ≤ k :=
    (norm_submatrix_le Ha Subtype.val_injective Subtype.val_injective).trans hN
  have hfar : ∀ x y : Λa, x.1 ∈ Q ∪ Q' →
      y ∈ innerBoundary (nnGraph Λa) Ωa ∪ ((Ωa ∪ outerBoundary (nnGraph Λa) Ωa) \ Ωa) →
      matOpNorm (block (matResolvent Ha (zk E k)) x y) ≤ (k : ℝ) ^ (-100 : ℝ) := by
    intro x y hx hy
    refine hX.2 x y ?_
    rw [supDist_comm]
    rcases Finset.mem_union.1 hy with h | h
    · unfold innerBoundary at h
      simp only [Finset.mem_filter] at h
      obtain ⟨-, w, hw, hadj⟩ := h
      have h1 := hfarΩ w hw x.1 hx
      have h2 := QD.Lib.Walk.supDist_triangle w.1 y.1 x.1
      have h3 : supDist w.1 y.1 ≤ 1 := by
        rw [nnGraph, SimpleGraph.fromRel_adj] at hadj
        rw [supDist_comm]
        exact supDist_le_one_of_nn hadj.2
      omega
    · obtain ⟨-, hyn⟩ := Finset.mem_sdiff.1 h
      exact (hfarΩ y hyn x.1 hx).le
  obtain ⟨-, C1, C2⟩ := hk k hk₀ n' Λa hΛa cd hcl hcd a₀ i sg hsg Ωs hsubΩ hΩsub E hE.1 hE.2 M hM Ha hHerm
    hrange hcard' hX.1 hnorm hfar
  refine goodPair_of_aux hsub hΩa hnb hag hΩ (min_le_left ρ 1) (z := zk E k) ?_ C1 C2
  unfold zk
  congr 2
  rw [Real.rpow_neg (Nat.cast_nonneg _), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  push_cast
  rfl

end QD.M9Cells
