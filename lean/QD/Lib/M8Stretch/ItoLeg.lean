module

public import QD.Lib.M8Stretch.ItoSetup
public import QD.Lib.ResolventDrift
public import QD.Lib.PersistShared
public import QD.Statements.M2.M2Ito

/-!
# `QD.Lib.M8Stretch`: the two factors of `X = 𝒳(G, G^*)` as Itô processes

On a stretch (`QD.Lib.M8Stretch.ItoSetup`), Lemma 6.1 (with no input drift) gives the decomposition of the resolvent
`G_t = G_t(z)`; `QD.Lib.PairIncrement.exists_leg` turns it into one of `G` (the upper side) or of `G^*` (the lower side), with
progressive versions, noise coefficients, drift `𝒲 = QD.M3.resolventDriftOn … univ` and continuous paths on the stopped interval
(`exists_legs`).
-/

@[expose] public section

open MeasureTheory
open scoped NNReal Matrix

namespace QD.Lib.M8Stretch

open QD.Lib.PairIncrement

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}

/-- Orbital matrices as plain functions of their entries. -/
abbrev OrbE (Λ : Finset (Fin 3 → ℤ)) (M : ℕ) : Type :=
  Λ × Fin M → Λ × Fin M → ℂ

/-- `A^*` on the lower side (`l`), `A` on the upper side. -/
def side {n : Type*} (l : Bool) (A : Matrix n n ℂ) : Matrix n n ℂ :=
  if l then Aᴴ else A

lemma drift_sideRes {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) (S : Matrix Λ Λ ℝ) (s : ℝ) (l : Bool)
    (z : ℂ) (g : Λ → ℂ) :
    resolventDrift S s (sideRes H S s l z g) + inputDrift S s (sideRes H S s l z g) 0 =
      M3.resolventDriftOn S s (side l (shiftedResolvent H S s z g)) Finset.univ := by
  rw [sideRes_eq hH, QD.Lib.PersistShared.inputDrift_zero, add_zero, QD.Lib.resolventDrift_eq]
  rfl

/-- The facts on one factor `side l G` of `X` at a live time `t` of the path `ω`: its progressive version `e`, its noise `n`, its
drift over all roots integrable, its decomposition with the Itô integral `N`, and continuous paths on `[s_in, t]`. -/
def LegAt (S : Matrix Λ Λ ℝ) (z : ℂ) (sIn : ℝ≥0) (H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (g : ℝ≥0 → Ω → Λ → ℂ) (l : Bool) (e N : ℝ≥0 → Ω → OrbE Λ M) (n : CubeDirection Λ M → ℝ≥0 → Ω → OrbE Λ M)
    (t : ℝ≥0) (ω : Ω) : Prop :=
  e t ω = Matrix.of.symm (side l (shiftedResolvent (H' t ω) S t z (g t ω))) ∧
    (∀ ι, n ι t ω = Matrix.of.symm (resolventNoise S t (side l (shiftedResolvent (H' t ω) S t z (g t ω))) ι)) ∧
    IntervalIntegrable (fun r : ℝ => Matrix.of.symm (M3.resolventDriftOn S r.toNNReal
      (side l (shiftedResolvent (H' r.toNNReal ω) S r.toNNReal z (g r.toNNReal ω))) Finset.univ)) volume sIn t ∧
    Matrix.of.symm (side l (shiftedResolvent (H' t ω) S t z (g t ω))) =
      Matrix.of.symm (side l (shiftedResolvent (H' sIn ω) S sIn z (g sIn ω))) + (N t ω - N sIn ω) +
        timeIntegral (fun s => Matrix.of.symm (M3.resolventDriftOn S s
          (side l (shiftedResolvent (H' s ω) S s z (g s ω))) Finset.univ)) sIn t ∧
    ContinuousOn (fun r : ℝ => side l (shiftedResolvent (H' r.toNNReal ω) S r.toNNReal z (g r.toNNReal ω)))
      (Set.uIcc (sIn : ℝ) t) ∧
    ∀ ι, ContinuousOn (fun r : ℝ => resolventNoise S r.toNNReal
      (side l (shiftedResolvent (H' r.toNNReal ω) S r.toNNReal z (g r.toNNReal ω))) ι) (Set.uIcc (sIn : ℝ) t)

namespace ItoSetup

variable {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} {S : Matrix Λ Λ ℝ} {z : ℂ}
  {sIn sFin : ℝ≥0} {σ : Ω → ℝ≥0} {H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : ℝ≥0 → Ω → Λ → ℂ}

lemma le_toNNReal_of_mem {t : ℝ≥0} (ht : sIn ≤ t) {r : ℝ} (hr : r ∈ Set.uIcc (sIn : ℝ) t) : sIn ≤ r.toNNReal := by
  rw [Set.uIcc_of_le (NNReal.coe_le_coe.2 ht)] at hr
  exact NNReal.le_toNNReal_of_coe_le hr.1

/-- One factor `side l G` of `X` from the decomposition of `G` given by Lemma 6.1. -/
lemma exists_legSide (h : ItoSetup P ℱ W S z sIn sFin σ H' g) {H₀ : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {g₀ : ℝ≥0 → Ω → Λ → ℂ} (hH₀ : IsStronglyProgressive ℱ fun t ω => Matrix.of.symm (H₀ t ω))
    (hg₀ : IsStronglyProgressive ℱ g₀)
    (hv : ∀ᵐ ω ∂P, ∀ t, sIn ≤ t ∧ t ≤ sFin ∧ (t : WithTop ℝ≥0) ≤ (σ ω : WithTop ℝ≥0) →
      H₀ t ω = H' t ω ∧ g₀ t ω = g t ω)
    {NG : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hNG : IsItoIntegral P ℱ (fun ι : CubeDirection Λ M => W ι.toLattice) (fun ι s ω =>
      {ω' | sIn ≤ s ∧ s ≤ sFin ∧ (s : WithTop ℝ≥0) ≤ (σ ω' : WithTop ℝ≥0)}.indicator
        (fun ω' => resolventNoise S s (shiftedResolvent (H₀ s ω') S s z (g₀ s ω')) ι) ω) NG)
    (hdec : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, sIn ≤ t ∧ t ≤ sFin ∧ (t : WithTop ℝ≥0) ≤ (σ ω : WithTop ℝ≥0) →
      IntervalIntegrable (fun r : ℝ => Matrix.of.symm
        (resolventDrift S r.toNNReal (shiftedResolvent (H' r.toNNReal ω) S r.toNNReal z (g r.toNNReal ω)) +
          inputDrift S r.toNNReal (shiftedResolvent (H' r.toNNReal ω) S r.toNNReal z (g r.toNNReal ω)) 0)) volume sIn t ∧
      shiftedResolvent (H' t ω) S t z (g t ω) = shiftedResolvent (H' sIn ω) S sIn z (g sIn ω) +
        (NG t ω - NG sIn ω) + Matrix.of (timeIntegral (fun s => Matrix.of.symm
          (resolventDrift S s (shiftedResolvent (H' s ω) S s z (g s ω)) +
            inputDrift S s (shiftedResolvent (H' s ω) S s z (g s ω)) 0)) sIn t))
    (l : Bool) :
    ∃ (e N : ℝ≥0 → Ω → OrbE Λ M) (n : CubeDirection Λ M → ℝ≥0 → Ω → OrbE Λ M),
      IsStronglyProgressive ℱ e ∧ IsItoIntegral P ℱ (fun ι : CubeDirection Λ M => W ι.toLattice) n N ∧
      (∀ ι t ω, ¬(sIn ≤ t ∧ t ≤ σ ω) → n ι t ω = 0) ∧
      ∀ᵐ ω ∂P, ∀ t, sIn ≤ t → t ≤ σ ω → LegAt S z sIn H' g l e N n t ω := by
  obtain ⟨hp, -, N, hN, hleg⟩ := exists_leg (P := P) (fun ι : CubeDirection Λ M => W ι.toLattice) S sIn sFin
    (fun ω => (σ ω : WithTop ℝ≥0)) h.isStopping H' (fun _ _ => 0) H₀ H₀ g g₀ l z hH₀ hg₀ NG hNG (by
      filter_upwards [hv] with ω hω t ht
      exact ⟨(hω t ht).1, (hω t ht).1, (hω t ht).2, h.hermitian ω ht.1, Matrix.isHermitian_zero,
        (h.branch t ω ht.1 (WithTop.coe_le_coe.1 ht.2.2)).2⟩) hdec
  refine ⟨_, N, _, hp, hN, fun ι t ω ht => Set.indicator_of_notMem
    (fun h' => ht ⟨h'.1, WithTop.coe_le_coe.1 h'.2.2⟩) _, ?_⟩
  filter_upwards [hleg] with ω hω t h1 h2
  have ht : sIn ≤ t ∧ t ≤ sFin ∧ (t : WithTop ℝ≥0) ≤ (σ ω : WithTop ℝ≥0) :=
    ⟨h1, h.le_sFin h2, WithTop.coe_le_coe.2 h2⟩
  obtain ⟨a1, a2, a3, a4, a5⟩ := hω t ht
  have hside : ∀ s : ℝ≥0, sIn ≤ s →
      sideRes (H' s ω) S s l z (g s ω) = side l (shiftedResolvent (H' s ω) S s z (g s ω)) :=
    fun s hs => sideRes_eq (h.hermitian ω hs) S s l z (g s ω)
  have hD : ∀ s : ℝ≥0, sIn ≤ s →
      resolventDrift S s (sideRes (H' s ω) S s l z (g s ω)) + inputDrift S s (sideRes (H' s ω) S s l z (g s ω)) 0 =
        M3.resolventDriftOn S s (side l (shiftedResolvent (H' s ω) S s z (g s ω))) Finset.univ :=
    fun s hs => drift_sideRes (h.hermitian ω hs) S s l z (g s ω)
  have e1 : sideRes (H₀ t ω) S t l z (g₀ t ω) = side l (shiftedResolvent (H' t ω) S t z (g t ω)) :=
    a1.trans (hside t h1)
  refine ⟨congrArg Matrix.of.symm e1, fun ι => ?_, ?_, ?_, ?_, fun ι => ?_⟩
  · dsimp only
    rw [Set.indicator_of_mem (s := {ω' | sIn ≤ t ∧ t ≤ sFin ∧ (t : WithTop ℝ≥0) ≤ (σ ω' : WithTop ℝ≥0)}) ht]
    simp only [e1]
  · exact a2.congr fun r hr => congrArg Matrix.of.symm (hD _ (le_toNNReal_of_mem h1 (Set.uIoc_subset_uIcc hr)))
  · rw [← hside t h1, ← hside sIn le_rfl, a3]
    congr 1
    exact intervalIntegral.integral_congr fun r hr => congrArg Matrix.of.symm (hD _ (le_toNNReal_of_mem h1 hr))
  · exact a4.congr fun r hr => (hside _ (le_toNNReal_of_mem h1 hr)).symm
  · exact (a5 ι).congr fun r hr => by dsimp only; rw [hside _ (le_toNNReal_of_mem h1 hr)]

/-- The constants of Lemma 6.1 for the walk matrix of `c` on `Λ` and the upper parameter `z`. -/
def ItoParams (Λ : Finset (Fin 3 → ℤ)) (M : ℕ) (c : Cond) (z : ℂ) : Prop :=
  ∃ cstar a b : ℝ, 0 < cstar ∧ cstar ≤ 1 / 12 ∧ -2 < a ∧ a ≤ b ∧ b < 2 ∧ (∃ n : ℕ, IsCubeOfSide Λ n) ∧
    (∀ x j, cstar ≤ c x j) ∧ (∀ x, c.degree x ≤ 1 / 2) ∧ 1 ≤ M ∧ z.re ∈ Set.Icc a b ∧ 0 ≤ z.im ∧ z.im ≤ 1

/-- **The two factors.** Lemma 6.1 on the stretch, and one factor `side l G` of `X`. -/
lemma exists_legs (hIto : QD.M2Ito.Stmt) {c : Cond} (hpar : ItoParams Λ M c z)
    (h : ItoSetup P ℱ W (walkMatrix c Λ) z sIn sFin σ H' g) (l : Bool) :
    ∃ (e N : ℝ≥0 → Ω → OrbE Λ M) (n : CubeDirection Λ M → ℝ≥0 → Ω → OrbE Λ M),
      IsStronglyProgressive ℱ e ∧ IsItoIntegral P ℱ (fun ι : CubeDirection Λ M => W ι.toLattice) n N ∧
      (∀ ι t ω, ¬(sIn ≤ t ∧ t ≤ σ ω) → n ι t ω = 0) ∧
      ∀ᵐ ω ∂P, ∀ t, sIn ≤ t → t ≤ σ ω → LegAt (walkMatrix c Λ) z sIn H' g l e N n t ω := by
  obtain ⟨cstar, a, b, hc0, hc1, ha, hab, hb, ⟨n, hΛ⟩, hcl, hcd, hM, hz, hz0, hz1⟩ := hpar
  obtain ⟨H₀, g₀, hH₀, hg₀, hv, NG, Ng, hNG, -, hdec⟩ := hIto cstar hc0 hc1 a b ha hab hb n Λ hΛ c hcl hcd M hM z hz hz0
    hz1 Ω mΩ P ℱ W h.brownian sIn sFin (fun ω => (σ ω : WithTop ℝ≥0)) h.start_le_fin h.fin_le_one h.isStopping H'
    (fun _ _ => 0) g h.measurable_start (ae_of_all _ h.hermitian_start) (isStronglyProgressive_const ℱ _)
    (fun _ _ => Matrix.isHermitian_zero) (ae_of_all _ fun _ _ => intervalIntegrable_const)
    (ae_of_all _ fun ω t h1 _ => by rw [h.input t ω h1]; simp [timeIntegral])
    (ae_of_all _ fun ω t ht => h.branch_ito ht.1 (WithTop.coe_le_coe.1 ht.2.2))
  exact h.exists_legSide hH₀ hg₀ hv hNG (by
    filter_upwards [hdec] with ω hω t ht
    exact ⟨(hω t ht).1, (hω t ht).2.2.1⟩) l

end ItoSetup

end QD.Lib.M8Stretch
