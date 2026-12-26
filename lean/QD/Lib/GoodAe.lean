module

public import QD.Lib.ResolventLimit
public import QD.Lib.BrownianExists
public import QD.Statements.M10.PCut

/-!
# Library: under the conditional law of (H) the matrix is almost surely good

proof of Proposition 15.1: by the growth clause of Proposition 15.1, `hamLaw M c`-almost every matrix is Hermitian, has
nearest-neighbour blocks and entries of logarithmic growth, so that the lattice resolvent is a measurable function of the matrix
(`QD.Lib.ResolventLimit`). The Brownian realization used by Proposition 15.1 is taken from `QD.Lib.BrownianExists`, so the
statement is
about the law alone.
-/

@[expose] public section

open MeasureTheory

namespace QD.Lib.GoodAe

/-- For a field satisfying (C3), almost every matrix under the conditional law (H) is good. -/
theorem ae_good_hamLaw {M : ℕ} (hPC : QD.PCut.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) {c : Cond}
    (h1 : ∀ x j, cstar ≤ c x j) (h2 : ∀ x, c.degree x ≤ 1 / 2) (hM : 1 ≤ M) :
    ∀ᵐ A ∂hamLaw M c, QD.Lib.ResolventLimit.Good (M := M) A := by
  obtain ⟨Ω, mΩ, P, ℱ, W, hW⟩ := QD.Lib.BrownianExists.exists_isBrownianFamily (LatticeDirection M)
  have hWm : Measurable fun ω => fun ι => W ι 1 ω :=
    Measurable.of_eval fun ι => (hW.2.2.2.1 ι 1).mono (ℱ.le 1) le_rfl
  have hm : Measurable fun ω => latticeBM c W 1 ω := by
    have e : (fun ω => latticeBM c W 1 ω) = QD.Lib.LatticeNoise.noiseMatrix c ∘ fun ω => fun ι => W ι 1 ω := by
      funext ω
      rfl
    rw [e]
    exact (QD.Lib.LatticeNoise.measurable_noiseMatrix_right c).comp hWm
  rw [QD.Lib.ResolventLimit.hamLaw_eq_map_latticeBM hW c,
    ae_map_iff hm.aemeasurable QD.Lib.ResolventLimit.measurableSet_good]
  obtain ⟨C, cc, -, -, CD, h⟩ := hPC
  refine (h cstar hc0 hc1 c h1 h2 M hM Ω mΩ P ℱ W hW).2.1.mono fun ω hω => ?_
  exact QD.Lib.ResolventLimit.good_of_growth (QD.Lib.LatticeSelfAdjoint.latticeBM_herm c W 1 ω)
    (fun a b hab => QD.Lib.LatticeSupport.latticeBM_eq_zero_of_notMem_starSites c W 1 ω hab) hω.2

end QD.Lib.GoodAe
