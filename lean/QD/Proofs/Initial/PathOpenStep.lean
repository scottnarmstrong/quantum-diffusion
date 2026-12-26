module

public import QD.Proofs.Initial.PathStep
public import QD.Proofs.Initial.PathClauses
public import QD.Proofs.Initial.PathOpen
public import QD.Proofs.Initial.PathBranch

/-!
# Proposition 10.3: the open step of the continuity argument

If the branch holds at a time `t < 1` and the stopping bounds hold strictly there, then the branch and the bounds hold near
`t`: the branch continues continuously (`QD.Initial.exists_local_branch`) and is the selected one by uniqueness; the strict
bounds persist (`QD.Initial.eventually_easyBounds`, `QD.Initial.eventually_distFromWalk`, `QD.Initial.eventually_relError`),
and the transfer is defined by `QD.Initial.isUnit_transfer_of_distFromWalk`.
-/

@[expose] public section

open Filter Topology Set
open scoped Matrix ComplexConjugate NNReal ENNReal Matrix.Norms.L2Operator

namespace QD.Initial

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The open step.** -/
theorem open_step (hstab : QD.Stability.Stmt) (hPL : QD.M6PoleLevelClaim.Stmt) {cstar : ℝ} (hc0 : 0 < cstar)
    (hc1 : cstar ≤ 1 / 12) (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    (hM : 1 ≤ M) {E η : ℝ} (hE : E ^ 2 < 4) (hη : 0 ≤ η) {z m : ℂ} (hz : z = ⟨E, η⟩)
    (hm : m = if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E)
    {Cpr q CH Cpos Cmom Cop : ℝ} (hCpr : 1 ≤ Cpr) (hq : 0 < q) (hCop : 16 < Cop)
    (hμ : (M : ℝ) ^ (-0.49 : ℝ) < 1 / 2)
    {Hp : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {gp : ℝ≥0 → Λ → ℂ} (hHc : Continuous Hp)
    (hHerm : ∀ t, (Hp t).IsHermitian)
    (hsel : ∀ u, (∃ g, BranchOf (walkMatrix c Λ) E η (Hp u) u g) → BranchOf (walkMatrix c Λ) E η (Hp u) u (gp u))
    {t : ℝ≥0} (ht1 : (t : ℝ) < 1) (hbt : BranchOf (walkMatrix c Λ) E η (Hp t) t (gp t))
    (hstr : StrictBounds (walkMatrix c Λ) Cpr q CH Cpos Cmom Cop t η z m (Hp t) (gp t)) :
    ∀ᶠ u in 𝓝 t, BranchOf (walkMatrix c Λ) E η (Hp u) u (gp u) ∧
      M6.StoppingBounds (walkMatrix c Λ) Cpr q CH Cpos Cmom Cop u η z m (Hp u) (gp u) := by
  set S := walkMatrix c Λ with hSdef
  have hM0 : 0 < M := hM
  have hc' : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  obtain ⟨U, hU, φ', hφc, hφb⟩ := exists_local_branch hstab hc0 hc1 hbox hc hdeg hM0 hHc hHerm ht1 hbt
  have hbr : ∀ x ∈ U, BranchOf S E η (Hp x) x (gp x) := fun x hx => hsel x ⟨_, (hφb x hx).2⟩
  have heq : ∀ x ∈ U, gp x = φ' x := fun x hx =>
    branch_eq hstab hc0 hc1 hbox hc hdeg hM0 (hHerm x) x.2 (hφb x hx).1.le hη (hbr x hx) (hφb x hx).2
  have hgc : ContinuousOn gp U := hφc.congr heq
  have hs01 : ∀ x ∈ U, 0 ≤ (x : ℝ) ∧ (x : ℝ) < 1 := fun x hx => ⟨x.2, (hφb x hx).1⟩
  have hu : ∀ x ∈ U, IsUnit (shiftedArg (Hp x) S x z (gp x)) := fun x hx => by
    rw [hz]
    exact ((hbr x hx).solves hη).1
  obtain ⟨him, hm1⟩ := m_facts (η := η) hE
  rw [← hm] at him hm1
  have hzim : z.im = η := by rw [hz]
  have hK : ∀ x : ℝ≥0, (x : ℝ) < 1 → ContinuousAt (fun u : ℝ => walkKernel S u m m) x ∧
      ContinuousAt (fun u : ℝ => walkKernel S u m (conj m)) x := fun x hx => by
    have h := kernels_continuousAt (Λ := Λ) hc' hdeg hE hη x.2 hx.le (fun _ => hx)
    rw [← hm] at h
    exact h
  have hτ := tau_pos hη ht1.le (fun _ => ht1)
  have hs : Tendsto (fun u : ℝ≥0 => (u : ℝ)) (𝓝 t) (𝓝 (t : ℝ)) := NNReal.continuous_coe.tendsto t
  -- the pointwise clauses
  have he := eventually_easyBounds (l := 𝓝 t) hs (hHc.tendsto t) (hgc.continuousAt hU) (hu t (mem_of_mem_nhds hU))
    ((hK t ht1).1.tendsto.comp hs) ((QD.Lib.BranchRegularity.continuousAt_heightLength hτ).tendsto.comp hs)
    (QD.Lib.BranchRegularity.heightLength_pos hτ) hPL hM (by linarith) hq hCop (easyStrict_of_strict hstr)
  -- the distance
  have hW : z.im = 0 → ∀ x ∈ U, WardPair S (1 - (x : ℝ)) 0 (fun a => ((gp x a).im : ℂ))
      (twoRes (shiftedResolvent (Hp x) S x z (gp x)) (shiftedResolvent (Hp x) S x z (gp x))ᴴ) := fun h0 x hx => by
    rw [hz]
    exact (BranchOf.real hstab hc0 hc1 hbox hc hdeg hM0 (hzim ▸ h0) (hHerm x) x.2 (hbr x hx)).2
  have hKon : ContinuousOn (fun x : ℝ≥0 => walkKernel S x m (conj m)) U := fun x hx =>
    ((hK x (hs01 x hx).2).2.comp NNReal.continuous_coe.continuousAt).continuousWithinAt
  have hd := eventually_distFromWalk hc0 hbox hc hdeg (M6.singletonGrid Λ) (hzim ▸ hη) him
    (fun h0 => hm1 (hzim ▸ h0)) hU NNReal.continuous_coe.continuousOn hHc.continuousOn hgc hs01 hu hKon hW hstr.2.1
  -- the relative error
  have hrel : ∀ᶠ x : ℝ≥0 in 𝓝 t, η = 0 → (IsUnit (1 + ((1 - (x : ℝ) : ℝ) : ℂ) •
      (twoRes (shiftedResolvent (Hp x) S x z (gp x)) (shiftedResolvent (Hp x) S x z (gp x))ᴴ * (1 - cplx S))) ∧
      relError S (1 - (x : ℝ)) (pairT (cellAverage (M6.singletonGrid Λ)) x z (conj z) m (conj m) (gp x)
        (fun a => conj (gp x a))) (twoRes (shiftedResolvent (Hp x) S x z (gp x))
          (shiftedResolvent (Hp x) S x z (gp x))ᴴ) ≤ ENNReal.ofReal ((M : ℝ) ^ (-0.49 : ℝ))) := by
    by_cases h0 : η = 0
    · have hz0 : z.im = 0 := hzim.trans h0
      set U₂ : Set ℝ≥0 := {x | x ∈ U ∧ distFromWalk S (cellAverage (M6.singletonGrid Λ)) x z (conj z) m (conj m) (gp x)
        (fun a => conj (gp x a)) (twoRes (shiftedResolvent (Hp x) S x z (gp x))
          (shiftedResolvent (Hp x) S x z (gp x))ᴴ) ≤ ENNReal.ofReal ((M : ℝ) ^ (-0.49 : ℝ))} with hU₂
      have hU₂n : U₂ ∈ 𝓝 t := by
        filter_upwards [hU, hd] with x h1 h2 using ⟨h1, h2⟩
      have hN : ∀ x ∈ U₂, IsUnit (1 + ((1 - (x : ℝ) : ℝ) : ℂ) •
          (twoRes (shiftedResolvent (Hp x) S x z (gp x)) (shiftedResolvent (Hp x) S x z (gp x))ᴴ * (1 - cplx S))) :=
        fun x hx => isUnit_transfer_of_distFromWalk hc' hdeg (hs01 x hx.1).1 (hs01 x hx.1).2 _ hz0 (hm1 h0) _ _ _ hμ
          hx.2
      have hgim : ∀ x ∈ U₂, ∀ a, 0 < (gp x a).im := fun x hx =>
        (BranchOf.real hstab hc0 hc1 hbox hc hdeg hM0 h0 (hHerm x) x.2 (hbr x hx.1)).1
      have hr := eventually_relError hc0 hbox hc hdeg (M6.singletonGrid Λ) hz0 him hU₂n
        (NNReal.continuous_coe.continuousOn) hHc.continuousOn (hgc.mono fun x hx => hx.1)
        (fun x hx => hs01 x hx.1) (fun x hx => hu x hx.1) (fun x hx => hW hz0 x hx.1) hgim hN
        ((hstr.2.2.1 h0))
      filter_upwards [hr, hU₂n] with x h1 h2 using fun _ => ⟨hN x h2, h1⟩
    · exact Eventually.of_forall fun x h => absurd h h0
  filter_upwards [hU, he, hd, hrel] with x hxU k1 k2 k3
  exact ⟨hbr x hxU, k1.1, k2, k3, k1.2.1, k1.2.2.1, k1.2.2.2.1, k1.2.2.2.2.1, k1.2.2.2.2.2⟩

end QD.Initial
