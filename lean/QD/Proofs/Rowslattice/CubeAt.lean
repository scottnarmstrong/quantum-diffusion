module

public import QD.Proofs.Rowslattice.Blocks
public import QD.Proofs.Rowslattice.CubeLists
public import QD.Lib.LatticeSelfAdjoint
public import QD.Lib.LatticeSupport

/-!
# Proposition 18.2, piece (a): the conditions of `goodSet` other than the observations, at one sample

proof of Proposition 18.2. At a fixed field and sample:
* `good_latticeBM`: the almost sure clause of Proposition 15.1 (logarithmic growth of the blocks) makes the realization `Good`;
* `boundaryOk_of`: the comparison clause of Proposition 15.2 (`‖G_{xy}(E + iη) - G_{xy}(E + iη_J)‖ ≤ C J^{-1/4}`, `0 < η ≤ η_J`) at
  the
  sites `x` of a finite set gives `BoundaryOk` (its rational points are points of `[a, b] × (0, η₀]`);
* `meshList_pos`: an entry of positive height of the list at a mesh energy has `J^{-ν₁} ≤ r²η ≤ J^{ν₁}` and parameters of
  height `η` (`η ≤ 1` for `r ≥ 1 ≤ J^{ν₁} ≤ r²`).
-/

@[expose] public section

open scoped Matrix

namespace QD.Rowslattice

variable {M : ℕ}

/-- **The realization is `Good`** under the almost sure growth clause of Proposition 15.1. -/
lemma good_latticeBM {Ω : Type*} (cf : Cond) (W : LatticeDirection M → NNReal → Ω → ℝ) (ω : Ω)
    (hgr : ∃ CH : ℝ, ∀ R : ℝ, 1 ≤ R → ∀ x y : Site, ((supDist x 0 : ℝ) ≤ R ∨ (supDist y 0 : ℝ) ≤ R) →
      matOpNorm (Matrix.of fun o o' => latticeBM cf W 1 ω (x, o) (y, o')) ≤ CH * √(Real.log (2 + R))) :
    QD.Lib.ResolventLimit.Good (latticeBM cf W 1 ω) :=
  QD.Lib.ResolventLimit.good_of_growth (QD.Lib.LatticeSelfAdjoint.latticeBM_herm cf W 1 ω)
    (fun _ _ huv => QD.Lib.LatticeSupport.latticeBM_eq_zero_of_notMem_starSites cf W 1 ω huv) hgr

/-- **`BoundaryOk` from the comparison clause of Proposition 15.2** at the sites of `S`. -/
lemma boundaryOk_of {h : Mat M} (g : QD.Lib.ResolventLimit.Good h) {a b η₀ δ : ℝ} {S : Finset Site} (hη₀ : 0 < η₀)
    (hab : a ≤ b)
    (hbd : ∀ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, UnboundedSpectral.IsBorelCalculus (hamOp h).closure Φ →
      ∀ x ∈ S, ∀ E ∈ Set.Icc a b, ∀ y : Site, ∀ η : ℝ, 0 < η → η ≤ η₀ →
        matOpNorm (latticeResolventBlock Φ ((E : ℂ) + (η : ℂ) * Complex.I) x y -
          latticeResolventBlock Φ ((E : ℂ) + (η₀ : ℂ) * Complex.I) x y) ≤ δ) :
    BoundaryOk a b η₀ δ S h := by
  intro x hx y _ t u ht0 ht1 hu0 hu1
  obtain ⟨Φ, hΦ⟩ := g.exists_calculus
  have hz : ∀ η : ℝ, 0 < η → (((a + t * (b - a) : ℝ) : ℂ) + (η : ℂ) * Complex.I).im ≠ 0 := fun η hη => by
    simpa using hη.ne'
  have ht0' : (0 : ℝ) ≤ t := by exact_mod_cast ht0
  have ht1' : (t : ℝ) ≤ 1 := by exact_mod_cast ht1
  have hu0' : (0 : ℝ) < u := by exact_mod_cast hu0
  have hu1' : (u : ℝ) ≤ 1 := by exact_mod_cast hu1
  have hE : a + t * (b - a) ∈ Set.Icc a b := by
    constructor <;> nlinarith
  have huη : 0 < (u : ℝ) * η₀ := mul_pos hu0' hη₀
  rw [resBlk_eq g hΦ (hz _ huη), resBlk_eq g hΦ (hz _ hη₀)]
  exact hbd Φ hΦ x hx _ hE y _ huη (by nlinarith)

/-- **An entry of positive height** of the list at a mesh energy: height bounds and parameters of that height. -/
lemma meshList_pos {r J ν₁ E : ℝ} (hr : 1 ≤ r) (hJ : 1 ≤ J) (hν₁ : 0 < ν₁) {e : ℝ × ℝ × List ℂ}
    (he : e ∈ meshList r J ν₁ E) (hη : 0 < e.2.1) :
    J ^ (-ν₁) ≤ r ^ 2 * e.2.1 ∧ r ^ 2 * e.2.1 ≤ J ^ ν₁ ∧ ∀ z ∈ e.2.2, z.im = e.2.1 := by
  classical
  have hr2 : 0 < r ^ 2 := by positivity
  have hJν : 1 ≤ J ^ ν₁ := Real.one_le_rpow hJ hν₁.le
  have hJν' : J ^ (-ν₁) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ (by linarith)
  rcases mem_meshList.1 he with rfl | rfl | ⟨p, hp, rfl⟩
  · exact absurd hη (lt_irrefl _)
  · refine ⟨?_, ?_, fun z hz => ?_⟩
    · rw [mul_inv_cancel₀ hr2.ne']; exact hJν'
    · rw [mul_inv_cancel₀ hr2.ne']; exact hJν
    · rw [List.mem_singleton] at hz
      subst hz
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re,
        Complex.I_im, mul_zero, mul_one, zero_add, add_zero]
  · simp only [meshPoints, Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨⟨hpη, -, -⟩, -⟩ := hp
    obtain ⟨η, E₁, E₂⟩ := p
    have hlohi : J ^ (-ν₁) * (r ^ 2)⁻¹ ≤ J ^ ν₁ * (r ^ 2)⁻¹ :=
      mul_le_mul_of_nonneg_right (hJν'.trans hJν) (by positivity)
    have hI := mem_Icc_of_mem_grid hlohi (by positivity) hpη
    have hfst : (meshEntry E (η, E₁, E₂)).2.1 = η := by
      unfold meshEntry; split_ifs <;> rfl
    rw [hfst]
    refine ⟨?_, ?_, fun z hz => ?_⟩
    · have := hI.1
      rw [mul_inv_le_iff₀ hr2] at this
      linarith
    · have := hI.2
      rw [le_mul_inv_iff₀ hr2] at this
      linarith
    · unfold meshEntry at hz
      split_ifs at hz
      · rw [List.mem_singleton] at hz
        subst hz
        simp
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl <;> simp

end QD.Rowslattice
