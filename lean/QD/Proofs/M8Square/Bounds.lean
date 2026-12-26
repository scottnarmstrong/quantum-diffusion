module

public import QD.Proofs.M8Square.PhiCalc
public import QD.Lib.CoeffContinuity
public import QD.Lib.ModDirection

/-!
# Lemma 13.10, Step 3: bounded coefficients up to stopping

Source: ("The stopped stochastic integrals have zero expectation, since the finite volume and positive
imaginary parts give bounded coefficients up to stopping"). In finite volume, `φ = b + C_f Q_f` and its Itô noise are continuous
functions of the time `s ∈ [0, 1]`, of the resolvent `G` and of `𝓘 = traceSolve`; on the compact set `‖G‖ ≤ L` (`L = η⁻¹` by
`norm_shifted_le_inv_im`), `‖𝓘‖ ≤ 2` (`QD.Lib.M8GoodSet.norm_traceSolve_le_two_bulk` on the good set) they are bounded.

* `modDirT`, `resNoiseT`, `noiseT`: the modified direction, the martingale coefficient and the noise of `φ` with `𝓘` replaced by a
  free matrix `T` (and `𝓘(G^*) = 𝓘(G)^*`, `QD.Lib.traceSolve_conjTranspose`); `noiseV_eq_noiseT`.
* `exists_phi_bound`: `|φ(s, 𝒳(G, G^*))| ≤ K` for `s ∈ [0, 1]`, `‖G‖ ≤ L`.
* `exists_noise_bound`: `|noiseV(s, 𝒳(G, G^*), N_ι)| ≤ K_n` for `s ∈ [0, 1]`, `‖G‖ ≤ L`, `‖𝓘(G)‖ ≤ 2`, all `ι`.
-/

@[expose] public section

open Set Metric
open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M8Square

open QD.Lib.CoeffContinuity

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The modified direction with `𝓘` replaced by `T`. -/
noncomputable def modDirT (S : Matrix Λ Λ ℝ) (s : ℝ) (G V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (T : Matrix Λ Λ ℂ) :
    Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  V - ((1 - s : ℝ) : ℂ) • orbDiag (cplx S *ᵥ -(T *ᵥ siteTraces (G * V * G)))

/-- The martingale coefficient of `G` with `𝓘` replaced by `T`. -/
noncomputable def resNoiseT (S : Matrix Λ Λ ℝ) (s : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (T : Matrix Λ Λ ℂ)
    (ι : CubeDirection Λ M) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  -(G * modDirT S s G (direction S ι) T * G)

/-- The noise of `φ` in direction `ι` at `(s, G, T)`, `T` in place of `𝓘(G)`. -/
noncomputable def noiseT (f : Λ → ℂ) (cf a₀ : ℝ) (S : Matrix Λ Λ ℝ) (ι : CubeDirection Λ M)
    (p : ℝ × Matrix (Λ × Fin M) (Λ × Fin M) ℂ × Matrix Λ Λ ℂ) : ℝ :=
  noiseV f cf a₀ p.1 (Matrix.of.symm (twoRes p.2.1 p.2.1ᴴ))
    (Matrix.of.symm (twoRes (resNoiseT S p.1 p.2.1 p.2.2 ι) p.2.1ᴴ +
      twoRes p.2.1 (resNoiseT S p.1 p.2.1ᴴ (p.2.2.map star) ι)))

lemma noiseV_eq_noiseT (f : Λ → ℂ) (cf a₀ : ℝ) (S : Matrix Λ Λ ℝ) (ι : CubeDirection Λ M) (s : ℝ)
    (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    noiseV f cf a₀ s (Matrix.of.symm (twoRes G Gᴴ)) (Matrix.of.symm (pairNoise S s G Gᴴ ι)) =
      noiseT f cf a₀ S ι (s, G, traceSolve S s G) := by
  have e1 : resolventNoise S s G ι = resNoiseT S s G (traceSolve S s G) ι := rfl
  have e2 : resolventNoise S s Gᴴ ι = resNoiseT S s Gᴴ ((traceSolve S s G).map star) ι := by
    rw [← QD.Lib.traceSolve_conjTranspose]
    rfl
  simp only [noiseT, pairNoise, e1, e2]

lemma continuous_ofSymm {m n : Type*} : Continuous (Matrix.of.symm : Matrix m n ℂ → (m → n → ℂ)) := continuous_id

lemma continuousOn_modDirT {X : Type*} [TopologicalSpace X] {u : Set X} {S : Matrix Λ Λ ℝ} {s : X → ℝ}
    {G : X → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {T : X → Matrix Λ Λ ℂ} (hs : ContinuousOn s u) (hG : ContinuousOn G u)
    (hT : ContinuousOn T u) (V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    ContinuousOn (fun x => modDirT S (s x) (G x) V (T x)) u :=
  continuousOn_const.sub ((continuousOn_tau hs).smul (continuousOn_orbDiag (continuousOn_mulVec continuousOn_const
    (continuousOn_mulVec hT (continuousOn_siteTraces ((hG.mul continuousOn_const).mul hG))).neg)))

lemma continuousOn_resNoiseT {X : Type*} [TopologicalSpace X] {u : Set X} {S : Matrix Λ Λ ℝ} {s : X → ℝ}
    {G : X → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {T : X → Matrix Λ Λ ℂ} (hs : ContinuousOn s u) (hG : ContinuousOn G u)
    (hT : ContinuousOn T u) (ι : CubeDirection Λ M) :
    ContinuousOn (fun x => resNoiseT S (s x) (G x) (T x) ι) u :=
  ((hG.mul (continuousOn_modDirT hs hG hT _)).mul hG).neg

lemma continuous_noiseT (f : Λ → ℂ) (cf a₀ : ℝ) (S : Matrix Λ Λ ℝ) (ι : CubeDirection Λ M) :
    Continuous (noiseT (M := M) f cf a₀ S ι) := by
  rw [← continuousOn_univ]
  have hs : ContinuousOn (fun p : ℝ × Matrix (Λ × Fin M) (Λ × Fin M) ℂ × Matrix Λ Λ ℂ => p.1) univ :=
    continuous_fst.continuousOn
  have hG : ContinuousOn (fun p : ℝ × Matrix (Λ × Fin M) (Λ × Fin M) ℂ × Matrix Λ Λ ℂ => p.2.1) univ :=
    continuous_snd.fst.continuousOn
  have hT : ContinuousOn (fun p : ℝ × Matrix (Λ × Fin M) (Λ × Fin M) ℂ × Matrix Λ Λ ℂ => p.2.2) univ :=
    continuous_snd.snd.continuousOn
  have hT' : ContinuousOn (fun p : ℝ × Matrix (Λ × Fin M) (Λ × Fin M) ℂ × Matrix Λ Λ ℂ => p.2.2.map star) univ :=
    continuousOn_of_entries fun i j => (continuousOn_entry hT i j).star
  have hGc := continuousOn_conjTranspose hG
  have hX := continuous_ofSymm.comp_continuousOn (continuousOn_twoRes hG hGc)
  have hN := continuous_ofSymm.comp_continuousOn ((continuousOn_twoRes (continuousOn_resNoiseT (S := S) hs hG hT ι) hGc).add
    (continuousOn_twoRes hG (continuousOn_resNoiseT (S := S) hs hGc hT' ι)))
  exact ((massL f).continuous.comp_continuousOn hN).add (continuousOn_const.mul ((continuousOn_const.sub hs).mul
    (continuousOn_const.mul (((sqForm f).continuous.comp_continuousOn hX).clm_apply hN))))

lemma continuous_phiTwoRes (f : Λ → ℂ) (cf a₀ : ℝ) :
    Continuous fun p : ℝ × Matrix (Λ × Fin M) (Λ × Fin M) ℂ => phiV f cf a₀ (p.1, Matrix.of.symm (twoRes p.2 p.2ᴴ)) := by
  rw [← continuousOn_univ]
  have hG : ContinuousOn (fun p : ℝ × Matrix (Λ × Fin M) (Λ × Fin M) ℂ => p.2) univ := continuous_snd.continuousOn
  exact (contDiff_phiV f cf a₀).continuous.comp_continuousOn (continuous_fst.continuousOn.prodMk
    (continuous_ofSymm.comp_continuousOn (continuousOn_twoRes hG (continuousOn_conjTranspose hG))))

/-- A continuous real function is bounded in absolute value on a compact set, by a nonnegative constant. -/
lemma exists_abs_le_of_compact {X : Type*} [TopologicalSpace X] {F : X → ℝ} (hF : Continuous F) {K : Set X}
    (hK : IsCompact K) : ∃ C, 0 ≤ C ∧ ∀ x ∈ K, |F x| ≤ C := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hF.continuousOn
  exact ⟨max C 0, le_max_right _ _, fun x hx => ((Real.norm_eq_abs _).symm.le.trans (hC x hx)).trans (le_max_left _ _)⟩

instance properSpace_orbMatrix : ProperSpace (Matrix (Λ × Fin M) (Λ × Fin M) ℂ) := FiniteDimensional.proper ℂ _

instance properSpace_siteMatrix : ProperSpace (Matrix Λ Λ ℂ) := FiniteDimensional.proper ℂ _

/-- **`φ` is bounded** for `s ∈ [0, 1]` and `‖G‖ ≤ L`. -/
theorem exists_phi_bound (f : Λ → ℂ) (cf a₀ L : ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ (s : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ), 0 ≤ s → s ≤ 1 → ‖G‖ ≤ L →
      |phiV f cf a₀ (s, Matrix.of.symm (twoRes G Gᴴ))| ≤ K := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_le_of_compact (continuous_phiTwoRes (M := M) f cf a₀)
    (isCompact_Icc.prod (isCompact_closedBall (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) L))
  exact ⟨C, hC0, fun s G h0 h1 hG => hC (s, G) ⟨⟨h0, h1⟩, mem_closedBall_zero_iff.2 hG⟩⟩

/-- **The noise of `φ` is bounded** for `s ∈ [0, 1]`, `‖G‖ ≤ L` and `‖𝓘(G)‖ ≤ 2`. -/
theorem exists_noise_bound (f : Λ → ℂ) (cf a₀ : ℝ) (S : Matrix Λ Λ ℝ) (L : ℝ) :
    ∃ Kn, 0 ≤ Kn ∧ ∀ (ι : CubeDirection Λ M) (s : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ), 0 ≤ s → s ≤ 1 →
      ‖G‖ ≤ L → ‖traceSolve S s G‖ ≤ 2 →
      |noiseV f cf a₀ s (Matrix.of.symm (twoRes G Gᴴ)) (Matrix.of.symm (pairNoise S s G Gᴴ ι))| ≤ Kn := by
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ (closedBall (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) L ×ˢ
      closedBall (0 : Matrix Λ Λ ℂ) 2)) :=
    isCompact_Icc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  choose C hC0 hC using fun ι : CubeDirection Λ M => exists_abs_le_of_compact (continuous_noiseT f cf a₀ S ι) hK
  refine ⟨∑ ι, C ι, Finset.sum_nonneg fun ι _ => hC0 ι, fun ι s G h0 h1 hG hT => ?_⟩
  have hmem : ((s, G, traceSolve S s G) : ℝ × Matrix (Λ × Fin M) (Λ × Fin M) ℂ × Matrix Λ Λ ℂ) ∈
      Icc (0 : ℝ) 1 ×ˢ (closedBall (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) L ×ˢ closedBall (0 : Matrix Λ Λ ℂ) 2) := by
    exact ⟨⟨h0, h1⟩, mem_closedBall_zero_iff.2 hG, mem_closedBall_zero_iff.2 hT⟩
  have e := noiseV_eq_noiseT f cf a₀ S ι s G
  have h2 : |noiseT f cf a₀ S ι (s, G, traceSolve S s G)| ≤ C ι := hC ι _ hmem
  have h3 : C ι ≤ ∑ ι, C ι := Finset.single_le_sum (fun ι _ => hC0 ι) (Finset.mem_univ ι)
  rw [e]
  exact h2.trans h3

end QD.M8Square
