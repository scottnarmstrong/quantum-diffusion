module

public import QD.Proofs.M8Tail.LiveSet
public import QD.Proofs.M8Tail.LiveAssembly
public import QD.Lib.BlockDecay
public import QD.Lib.BranchRegularity.RightClosed
public import QD.Lib.M8TailShared
public import QD.Lib.M8GoodSet.Cap

/-!
# The live conditions hold where the stop clauses hold, and give the inputs of `pair_ito` and §7 (proof of Lemma 13.9)

* `liveAt_of_clauses`: at a time-side where the strict stop clauses hold for the upper solution `g` (`M8.StopClausesAt` at one
  parameter: `distFromWalk < μ`, `distSame < μ`, the blocks of `G - G₀` `< b`, `M8.JumpTestsStrict`), with the reference the
  initial data `G₀` at `s₀`, the closed conditions `LiveAt` hold with `J = 𝓘`, `K = K⁺⁺`, `g_r = g₀`, `G_r = G₀`;
* `LiveAt.spec`: conversely the unknowns of `LiveAt` are the resolvent, `𝓘` and `K⁺⁺`, `g` is the upper solution, and
  `1 - τX⁺⁺S` is invertible (the branch hypothesis of `pair_ito`);
* `LiveAt.dataBounds`: `M3.DataBounds` (the hypothesis of Lemma 7.8).
-/

@[expose] public section

open scoped Matrix ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace QD.M8Tail

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

open QD.Lib.BranchRegularity

/-- `λ - tS` is invertible at a bulk parameter, for `0 ≤ t ≤ 1`. -/
lemma isUnit_walk_lam {cf : Cond} (hcf : ∀ x j, 0 ≤ cf x j) (hdeg : ∀ x, cf.degree x ≤ 1 / 2) {z : ℂ}
    (him : 0 < z.im) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    IsUnit (walkLambda (scStieltjes z) (scStieltjes z) • (1 : Matrix Λ Λ ℂ) - (t : ℂ) • cplx (walkMatrix cf Λ)) := by
  obtain ⟨B, hSB, hB, -, -⟩ := walk_facts (Λ := Λ) hcf hdeg
  obtain ⟨hm0, hm1⟩ := scStieltjes_mem him
  exact isUnit_lam_sub hSB hB ht ht1 (lam_far_of_norm_lt hm0 hm1)

lemma mul_inv_of_isUnit {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} (h : IsUnit A) : A * A⁻¹ = 1 :=
  Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).1 h)

variable {cf : Cond} {H Hin : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {𝒬 : Matrix Λ Λ ℂ} {t tr A μ R b L B : ℝ} {z : ℂ}
  {g g₀ : Λ → ℂ} {Cpr qin : ℝ} {qpol qstar qmax : ℕ}

/-- **The live conditions from the strict stop clauses** at one parameter, with the initial data as the reference. -/
theorem liveAt_of_clauses (hM : 0 < M) (hcf : ∀ x j, 0 ≤ cf x j) (hdeg : ∀ x, cf.degree x ≤ 1 / 2) (hA : A < 2)
    (hre : |z.re| ≤ A) (him1 : z.im ≤ 1) (ht : 1 / 2 ≤ t) (ht1 : t ≤ 1) (htr1 : tr ≤ 1)
    (hτ : (1 - t) * (256 / (4 - A ^ 2)) ≤ 1 / 4) (hμ : μ ≤ 1 / 4) {ε₂ : ℝ} (hμ₂ : μ ≤ ε₂) (hR : 1 ≤ R)
    (hb : R + b ≤ R ^ 2) (hb' : b ≤ R⁻¹ - (R ^ 2)⁻¹) (hL : 0 < L) (hq : 0 ≤ qin)
    (hH : H.IsHermitian) (hHin : Hin.IsHermitian) (hup : IsUpperSolution H (walkMatrix cf Λ) t z g)
    (hup₀ : IsUpperSolution Hin (walkMatrix cf Λ) tr z g₀) {Hcr : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hcr : CrudeBoundsCore Cpr qin L R Hcr (shiftedResolvent Hin (walkMatrix cf Λ) tr z g₀)) (hC : 0 ≤ Cpr)
    (hd1 : distFromWalk (walkMatrix cf Λ) 𝒬 t z (conj z) (scStieltjes z) (scStieltjes (conj z)) g (fun x => conj (g x))
      (twoRes (shiftedResolvent H (walkMatrix cf Λ) t z g) (shiftedResolvent H (walkMatrix cf Λ) t z g)ᴴ) <
        ENNReal.ofReal μ)
    (hd2 : distSame (1 - t) z.im (twoRes (shiftedResolvent H (walkMatrix cf Λ) t z g)
      (shiftedResolvent H (walkMatrix cf Λ) t z g)) (walkKernel (walkMatrix cf Λ) t (scStieltjes z) (scStieltjes z)) < μ)
    (hd3 : ∀ x y, matOpNorm (block (shiftedResolvent H (walkMatrix cf Λ) t z g -
      shiftedResolvent Hin (walkMatrix cf Λ) tr z g₀) x y) < b)
    (hJ : M8.JumpTestsStrict (walkMatrix cf Λ) g₀ (shiftedResolvent Hin (walkMatrix cf Λ) tr z g₀)
      (shiftedResolvent H (walkMatrix cf Λ) t z g) L z.im t qpol qstar qmax)
    (hB : z.im⁻¹ ≤ B) (hBR : R ^ 2 ≤ B) (hBK : 256 / (4 - A ^ 2) ≤ B) :
    let S := walkMatrix cf Λ
    let G := shiftedResolvent H S t z g
    LiveAt S z (scStieltjes z) tr R ε₂ (L ^ (-(4 / 100 : ℝ))) b B t (heightLength (1 - t) z.im) H Hin g G
      (traceSolve S t G) (walkKernel S t (scStieltjes z) (scStieltjes z)) g₀ (shiftedResolvent Hin S tr z g₀) := by
  intro S G
  have him := hup.1
  have hg := hup.2.1.2
  have hg₀ := hup₀.2.1.2
  obtain ⟨hblk, him', -, hunit, hI, h4⟩ := live_noise hM hcf hdeg hA hre him him1 ht ht1 hτ hμ hR hb hb' hL hq hg hg₀
    hcr hC hd1 hd2 hd3 hJ
  have hsame := (opNorm_sub_le_of_distSame (by linarith) hd2).trans
    (mul_le_mul_of_nonneg_right hμ₂ (sq_nonneg (heightLength (1 - t) z.im)))
  have hR0 : 0 ≤ R := by linarith
  have hblk₀ := block_le_of_crude hC hq hL.le hR0 hcr
  have hRB : R ≤ B := (le_self_pow₀ hR two_ne_zero).trans hBR
  have hpi : ∀ {v : Λ → ℂ} {r : ℝ}, 0 ≤ r → (∀ x, ‖v x‖ ≤ r) → ‖v‖ ≤ r := fun hr h => (pi_norm_le_iff_of_nonneg hr).2 h
  refine ⟨mul_inv_of_isUnit hup.2.1.1, hg, hup.2.2, mul_inv_of_isUnit hunit, ?_, mul_inv_of_isUnit
    (isUnit_walk_lam hcf hdeg him (by linarith) ht1), fun x y => (matOpNorm_eq_norm _).symm.trans_le (hblk x y),
    fun x => (him' x).1, fun x => (him' x).2, ?_, ?_, fun x₀ ψ hψ => h4 G (Set.mem_insert _ _) x₀ ψ hψ,
    fun x₀ ψ hψ => h4 Gᴴ (Set.mem_insert_of_mem _ rfl) x₀ ψ hψ, mul_inv_of_isUnit hup₀.2.1.1, hg₀, hup₀.2.2,
    fun x => ?_, ?_, (QD.Lib.M8GoodSet.norm_shifted_le_inv_im hcf hdeg hH ht1 hup).trans hB, ?_, ?_,
    (QD.Lib.M8GoodSet.norm_shifted_le_inv_im hcf hdeg hHin htr1 hup₀).trans hB⟩
  · rw [← matOpNorm_eq_norm]; exact hI
  · rw [← matOpNorm_eq_norm]
    exact (live_noise hM hcf hdeg hA hre him him1 ht ht1 hτ hμ hR hb hb' hL hq hg hg₀ hcr hC hd1 hd2 hd3 hJ).2.2.1
  · rw [← matOpNorm_eq_norm]; exact hsame
  · rw [hg x, hg₀ x, ← siteTrace_sub]
    exact ((QD.Lib.BranchRegularity.norm_siteTrace_le hM _ x).trans (hd3 x x).le)
  · refine hpi (hR0.trans hRB) fun x => ?_
    rw [hg x]
    exact (QD.Lib.BranchRegularity.norm_siteTrace_le hM _ x).trans ((hblk x x).trans hBR)
  · exact (QD.Lib.WalkKernelSame.norm_walkKernel_same_le hA hre him him1 hcf hdeg ht ht1).trans hBK
  · refine hpi (hR0.trans hRB) fun x => ?_
    rw [hg₀ x]
    exact (QD.Lib.BranchRegularity.norm_siteTrace_le hM _ x).trans ((hblk₀ x x).trans hRB)

variable {S : Matrix Λ Λ ℝ} {m : ℂ} {ε₂ υ h : ℝ} {G Gr : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {J K : Matrix Λ Λ ℂ}
  {gr : Λ → ℂ}

/-- The unknowns of `LiveAt` are the resolvents, `𝓘` and the walk kernel; `g`, `g_r` are the upper solutions, and the branch
hypothesis of `pair_ito` holds. -/
theorem LiveAt.spec (hL : LiveAt S z m tr R ε₂ υ b B t h H Hin g G J K gr Gr) (him : 0 < z.im) :
    G = shiftedResolvent H S t z g ∧ Gr = shiftedResolvent Hin S tr z gr ∧ J = traceSolve S t G ∧
      K = walkKernel S t m m ∧ IsUpperSolution H S t z g ∧ IsUpperSolution Hin S tr z gr ∧
      IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes G G * cplx S)) := by
  have hG : G = shiftedResolvent H S t z g := (Matrix.inv_eq_right_inv hL.inv).symm
  have hGr : Gr = shiftedResolvent Hin S tr z gr := (Matrix.inv_eq_right_inv hL.refInv).symm
  have hu : ∀ {n : Type} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ}, A * B = 1 → IsUnit A :=
    fun h => (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_right_inverse h)
  refine ⟨hG, hGr, (Matrix.inv_eq_right_inv hL.invJ).symm, (Matrix.inv_eq_right_inv hL.invK).symm,
    ⟨him, ⟨hu hL.inv, fun x => hG ▸ hL.solves x⟩, hL.upper⟩,
    ⟨him, ⟨hu hL.refInv, fun x => hGr ▸ hL.refSolves x⟩, hL.refUpper⟩, hu hL.invJ⟩

/-- The size hypotheses of `QD.M3Noise.Stmt` and `M3.DataBounds` from `LiveAt` (`h` the length at `t`). -/
theorem LiveAt.m3 (hL : LiveAt S z m tr R ε₂ υ b B t h H Hin g G J K gr Gr) (him : 0 < z.im) {n : ℕ} {Lr : ℝ}
    (hlog : Real.log ((n : ℝ) + M) ≤ R) (hLh : Lr / 2 ≤ h) (hh : h = heightLength (1 - t) z.im) :
    ((∀ x y, matOpNorm (QD.block G x y) ≤ R ^ 2) ∧ (∀ x, (R ^ 2)⁻¹ ≤ (g x).im ∧ (g x).im ≤ R ^ 2) ∧
      matOpNorm (twoRes G Gᴴ) ≤ 4 * h ^ 2 ∧ IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes G G * cplx S)) ∧
      matOpNorm (traceSolve S t G) ≤ 2 ∧ M3.FourthPowerHyp υ h G) ∧
    M3.DataBounds S t z.im m n Lr R ε₂ G g := by
  obtain ⟨-, -, hJ, hK, -, -, hU⟩ := hL.spec him
  have hblk : ∀ x y, matOpNorm (QD.block G x y) ≤ R ^ 2 := fun x y => (matOpNorm_eq_norm _).trans_le (hL.block x y)
  have him' : ∀ x, (R ^ 2)⁻¹ ≤ (g x).im ∧ (g x).im ≤ R ^ 2 := fun x => ⟨hL.imLow x, hL.imUp x⟩
  have hw : matOpNorm (twoRes G Gᴴ) ≤ 4 * h ^ 2 := (matOpNorm_eq_norm _).trans_le hL.ward
  refine ⟨⟨hblk, him', hw, hU, ?_, ?_⟩, hlog, hh ▸ hLh, hblk, him', hh ▸ hw, ?_⟩
  · rw [← hJ, matOpNorm_eq_norm]; exact hL.normJ
  · rintro G' hG' x₀ ψ hψ
    rcases hG' with rfl | hG'
    · exact hL.fourth x₀ ψ hψ
    · rw [Set.mem_singleton_iff.1 hG']; exact hL.fourthH x₀ ψ hψ
  · rw [← hK, matOpNorm_eq_norm, ← hh]; exact hL.same

end QD.M8Tail
