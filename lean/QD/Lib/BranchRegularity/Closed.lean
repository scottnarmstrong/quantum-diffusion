module

public import QD.Lib.BranchRegularity.Branch
public import QD.Defs.M4.Tests
public import QD.Lib.SchattenNorm

/-!
# Persistence: the orbital tests are closed conditions

Proposition 8.11, Definition 8.10 ("The test maxima are continuous between the finitely many
changes of data and tests, by compactness of the unit spheres"). Each test is a family, over the unit vectors, the sites and
the tested multi-indices, of inequalities between continuous functions of the resolvent and of the thresholds; the Schatten norms
are continuous since the singular values are `1`-Lipschitz (`QD.Lib.SchattenNorm.sv_le_norm_sub`). Hence the tests pass to limits
of the resolvent and of the thresholds, along tested pairs that converge.
(Moved from the proof of Proposition 8.11.)
-/

public section

open Filter Topology
open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Lib.BranchRegularity

open QD.Lib.SchattenNorm

section Continuity

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- The singular values are `1`-Lipschitz. -/
lemma sv_sub_le (X Y : Matrix m n ℂ) (k : ℕ) : sv X k - sv Y k ≤ ‖X - Y‖ := by
  obtain ⟨R, hR, hYR⟩ := exists_rank_le_norm_sub_le Y k
  have h := sv_le_norm_sub X R hR
  have e : X - R = (X - Y) + (Y - R) := by abel
  rw [e] at h
  linarith [norm_add_le (X - Y) (Y - R)]

lemma continuous_sv (k : ℕ) : Continuous fun X : Matrix m n ℂ => sv X k := by
  refine (LipschitzWith.of_dist_le_mul fun X Y => ?_).continuous (K := 1)
  rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm, abs_le]
  constructor
  · have := sv_sub_le Y X k
    rw [← norm_neg, neg_sub] at this
    linarith
  · exact sv_sub_le X Y k

lemma continuous_schattenNorm {p : ℝ} (hp : 0 < p) : Continuous fun X : Matrix m n ℂ => schattenNorm p X := by
  have e : (fun X : Matrix m n ℂ => schattenNorm p X) =
      fun X => (∑ k ∈ Finset.range (Fintype.card n), sv X k ^ p) ^ (1 / p) :=
    funext fun X => schattenNorm_eq_sum_sv hp X le_rfl
  rw [e]
  refine Continuous.rpow_const (continuous_finsetSum _ fun k _ => ?_) fun _ => Or.inr (by positivity)
  exact (continuous_sv k).rpow_const fun _ => Or.inr hp.le

end Continuity

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma continuous_columnWeight (x₀ : Λ) (ψ : Fin M → ℂ) (x : Λ) :
    Continuous fun G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ => M3.columnWeight G x₀ ψ x := by
  unfold M3.columnWeight M3.euclidNormSq
  refine continuous_finsetSum _ fun i _ => ?_
  refine (continuous_norm.comp ?_).pow 2
  simp only [Matrix.mulVec, dotProduct]
  exact continuous_finsetSum _ fun j _ => ((continuous_apply j).comp ((continuous_apply i).comp
    (continuous_block (M := M) x x₀))).mul continuous_const

lemma continuous_orbDisplace (k : Fin 3 → ℕ) :
    Continuous fun G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ => orbDisplace k G := by
  unfold orbDisplace
  exact continuous_pi fun p => continuous_pi fun q => continuous_const.mul
    ((continuous_apply q).comp (continuous_apply p))

/-- The normalized displacement converges with the resolvent and the denominator. -/
lemma tendsto_orbDisplaceNorm {γk : ℕ → ℕ → ℝ} {γ : ℕ → ℝ} {κ : Fin 3 → ℕ} {Gk : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hγ : Tendsto (fun k => γk k (multiIndexAbs κ)) atTop (𝓝 (γ (multiIndexAbs κ))))
    (hγ0 : γ (multiIndexAbs κ) ≠ 0) (hG : Tendsto Gk atTop (𝓝 G)) :
    Tendsto (fun k => orbDisplaceNorm (γk k) κ (Gk k)) atTop (𝓝 (orbDisplaceNorm γ κ G)) := by
  unfold orbDisplaceNorm
  have h1 : Tendsto (fun k => (((γk k (multiIndexAbs κ))⁻¹ : ℝ) : ℂ)) atTop (𝓝 (((γ (multiIndexAbs κ))⁻¹ : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp (hγ.inv₀ hγ0)
  simp only [Complex.ofReal_inv] at h1
  exact h1.smul (((continuous_orbDisplace κ).tendsto G).comp hG)

lemma continuous_weightField (S : Matrix Λ Λ ℝ) (x : Λ) : Continuous fun g₀ : Λ → ℂ => M4.weightField S g₀ x := by
  unfold M4.weightField
  simp only [Matrix.mulVec, dotProduct]
  exact continuous_finsetSum _ fun y _ => continuous_const.mul (Complex.continuous_im.comp (continuous_apply y))

lemma continuous_testU (x₀ : Λ) (ψ : Fin M → ℂ) :
    Continuous fun G₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ => M4.testU G₀ x₀ ψ := by
  unfold M4.testU matImPart
  refine Complex.continuous_re.comp ?_
  simp only [Matrix.mulVec, dotProduct]
  refine continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_finsetSum _ fun j _ => ?_)
  refine Continuous.mul ?_ continuous_const
  have hb := continuous_block (M := M) x₀ x₀
  have hc : Continuous fun G₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ =>
      (2 * Complex.I)⁻¹ • (block G₀ x₀ x₀ - (block G₀ x₀ x₀)ᴴ) :=
    (continuous_const_smul ((2 * Complex.I)⁻¹)).comp (show Continuous fun G₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ =>
      block G₀ x₀ x₀ - (block G₀ x₀ x₀)ᴴ from hb.sub hb.matrix_conjTranspose)
  exact (continuous_apply j).comp ((continuous_apply i).comp hc)

lemma continuous_weightedDisplaced_aux (S : Matrix Λ Λ ℝ) :
    Continuous fun p : (Λ → ℂ) × Matrix (Λ × Fin M) (Λ × Fin M) ℂ =>
      (orbDiag (fun x => ((√(M4.weightField S p.1 x) : ℝ) : ℂ)) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) * p.2 *
        orbDiag (fun x => ((√(M4.weightField S p.1 x) : ℝ) : ℂ)) := by
  have hD : Continuous fun p : (Λ → ℂ) × Matrix (Λ × Fin M) (Λ × Fin M) ℂ =>
      (orbDiag (fun x => ((√(M4.weightField S p.1 x) : ℝ) : ℂ)) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) := by
    unfold orbDiag
    refine Continuous.matrix_diagonal (continuous_pi fun a => ?_)
    exact Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
      ((continuous_weightField S a.1).comp continuous_fst))
  exact (hD.matrix_mul continuous_snd).matrix_mul hD

/-- **The orbital tests pass to the limit.** Along resolvents `G_k → G` and thresholds converging to those at the limit, with
the same boxes, every tested pair at the limit is approached by tested pairs along the sequence (same multi-index, converging
nonzero denominator). -/
theorem orbitalTestsAt_of_tendsto {θ : ℝ} {S : Matrix Λ Λ ℝ} {g₀ : Λ → ℂ} {G₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {g₀k : ℕ → Λ → ℂ} {G₀k : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hg₀ : Tendsto g₀k atTop (𝓝 g₀))
    (hG₀ : Tendsto G₀k atTop (𝓝 G₀)) {Gk : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {hk bk fk : ℕ → ℝ} {h b f : ℝ}
    {wk : ℕ → ℝ → ℝ} {w : ℝ → ℝ} {qpol : ℕ} (hqpol : 0 < qpol) {𝒯k : ℕ → Set ((ℕ → ℝ) × (Fin 3 → ℕ))}
    {𝒯 : Set ((ℕ → ℝ) × (Fin 3 → ℕ))} {𝒦 : Set (Finset (Fin 3 → ℤ))} (hG : Tendsto Gk atTop (𝓝 G))
    (hh : Tendsto hk atTop (𝓝 h)) (hb : Tendsto bk atTop (𝓝 b)) (hf : Tendsto fk atTop (𝓝 f))
    (hw : ∀ (Uk : ℕ → ℝ) (U : ℝ), Tendsto Uk atTop (𝓝 U) → Tendsto (fun k => wk k (Uk k)) atTop (𝓝 (w U)))
    (h𝒯 : ∀ p ∈ 𝒯, ∃ γk : ℕ → ℕ → ℝ, (∀ k, (γk k, p.2) ∈ 𝒯k k) ∧
      Tendsto (fun k => γk k (multiIndexAbs p.2)) atTop (𝓝 (p.1 (multiIndexAbs p.2))) ∧ p.1 (multiIndexAbs p.2) ≠ 0)
    (htest : ∀ k, M4.OrbitalTestsAt θ S (g₀k k) (G₀k k) (Gk k) (hk k) (bk k) (fk k) (wk k) qpol (𝒯k k) 𝒦) :
    M4.OrbitalTestsAt θ S g₀ G₀ G h b f w qpol 𝒯 𝒦 := by
  intro G' hG'
  -- the approximating sequence in the same orientation
  obtain ⟨Gk', hGk', hmem⟩ : ∃ Gk' : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ, Tendsto Gk' atTop (𝓝 G') ∧
      ∀ k, Gk' k ∈ ({Gk k, (Gk k)ᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) := by
    rcases hG' with h1 | h1
    · exact ⟨Gk, h1 ▸ hG, fun k => Or.inl rfl⟩
    · rw [Set.mem_singleton_iff] at h1
      refine ⟨fun k => (Gk k)ᴴ, h1 ▸ ((continuous_id.matrix_conjTranspose.tendsto G).comp hG), fun k => Or.inr rfl⟩
  have hT := fun k => htest k (Gk' k) (hmem k)
  have hU : ∀ x₀ ψ, Tendsto (fun k => M4.testU (G₀k k) x₀ ψ) atTop (𝓝 (M4.testU G₀ x₀ ψ)) := fun x₀ ψ =>
    ((continuous_testU x₀ ψ).tendsto _).comp hG₀
  have hwf : ∀ x, Tendsto (fun k => M4.weightField S (g₀k k) x) atTop (𝓝 (M4.weightField S g₀ x)) := fun x =>
    ((continuous_weightField S x).tendsto _).comp hg₀
  refine ⟨fun x₀ ψ hψ => ⟨?_, fun p hp => ?_⟩, fun p hp => ⟨?_, fun Λ' hΛ' => ?_⟩⟩
  · -- the fourth-power test
    unfold M4.FourthPowerTest
    refine le_of_tendsto_of_tendsto' ?_ ((hw _ _ (hU x₀ ψ)).const_mul θ) fun k => (hT k).1 x₀ ψ hψ |>.1
    refine tendsto_finsetSum _ fun x _ => ?_
    exact (((continuous_columnWeight x₀ ψ x).tendsto G').comp hGk').pow 2
  · -- the column test
    obtain ⟨γk, hγmem, hγ, hγ0⟩ := h𝒯 p hp
    have hD := tendsto_orbDisplaceNorm hγ hγ0 hGk'
    unfold M4.ColumnTest
    refine le_of_tendsto_of_tendsto' ?_ (((hh.pow 2).mul (hU x₀ ψ)).const_mul θ)
      fun k => ((hT k).1 x₀ ψ hψ).2 (γk k, p.2) (hγmem k)
    refine tendsto_finsetSum _ fun x _ => (hwf x).mul ?_
    exact ((continuous_columnWeight x₀ ψ x).tendsto _).comp hD
  · -- the block test
    obtain ⟨γk, hγmem, hγ, hγ0⟩ := h𝒯 p hp
    have hD := tendsto_orbDisplaceNorm hγ hγ0 hGk'
    intro x y
    refine le_of_tendsto_of_tendsto' ?_ (hb.const_mul θ) fun k => ((hT k).2 (γk k, p.2) (hγmem k)).1 x y
    exact ((continuous_matOpNorm.comp (continuous_block x y)).tendsto _).comp hD
  · -- the Schatten test
    obtain ⟨γk, hγmem, hγ, hγ0⟩ := h𝒯 p hp
    have hD := tendsto_orbDisplaceNorm hγ hγ0 hGk'
    have hW : Tendsto (fun k => M4.weightedDisplaced S (g₀k k) (γk k) p.2 (Gk' k)) atTop
        (𝓝 (M4.weightedDisplaced S g₀ p.1 p.2 G')) := by
      have := ((continuous_weightedDisplaced_aux (M := M) S).tendsto (g₀, orbDisplaceNorm p.1 p.2 G')).comp
        (hg₀.prodMk_nhds hD)
      unfold M4.weightedDisplaced
      exact this
    have hp2 : (0 : ℝ) < 2 * qpol := by positivity
    unfold M4.SchattenTest
    refine le_of_tendsto_of_tendsto' ?_ ((hf.mul (hh.pow 2)).const_mul θ)
      fun k => ((hT k).2 (γk k, p.2) (hγmem k)).2 Λ' hΛ'
    refine Tendsto.max ?_ ?_
    · exact ((continuous_schattenNorm hp2).tendsto _).comp ((continuous_const.mul continuous_id).tendsto _ |>.comp hW)
    · exact ((continuous_schattenNorm hp2).tendsto _).comp ((continuous_id.mul continuous_const).tendsto _ |>.comp hW)

end QD.Lib.BranchRegularity
