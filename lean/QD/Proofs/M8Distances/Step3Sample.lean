module

public import QD.Proofs.M8Distances.CBound
public import QD.Proofs.M8Distances.Step3Horizon
public import QD.Lib.BranchRegularity.RightClosed
public import QD.Lib.DistOppSelf

/-!
# Lemma 13.8, Step 3, Step 3 (deterministic part): the failure of `IntervalConcl` at one sample

At one sample, once the upper solutions at `c` and at `t` are unique (Proposition 5.1, `branch_unique`), the failure of
`IntervalConcl` is the failure of one of its three bounds at the two branches `g₀`, `g₁` (`not_intervalConcl_cases`); at
`t = c` it never fails (`intervalConcl_self`). The distance `distOpp` at the horizon is split by `distOpp_horizon_le` into three
terms; if it exceeds `T₁ + T₂ + T₃`, one of the terms exceeds its share (`lt_of_three_le`). The distance terms are bounded by the
rescaled increments of `cont_tail` (`distSame_le_smul`, `tau_mul_le_smul`).
-/

@[expose] public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.M8Distances

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The failure of `IntervalConcl` at unique branches**: one of the block bounds, or (for `t ≤ s'`) one of the two
distance bounds, fails at the branches `g₀` at `c` and `g₁` at `t`. -/
lemma not_intervalConcl_cases {S : Matrix Λ Λ ℝ} {𝒬 : Matrix Λ Λ ℂ} {ℓin Kc : ℝ} {z : ℂ} {c t s' : ℝ}
    {H' H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₀ g₁ : Λ → ℂ}
    (hu₀ : ∀ g, IsUpperSolution H' S c z g → g = g₀) (hu₁ : ∀ g, IsUpperSolution H S t z g → g = g₁)
    (hnot : ¬ IntervalConcl S 𝒬 ℓin Kc z c t s' H' H) :
    let G' := shiftedResolvent H' S c z g₀
    let G := shiftedResolvent H S t z g₁
    (∃ x y : Λ, ℓin ^ (-0.02 : ℝ) / (2 * Kc) < matOpNorm (block (G - G') x y)) ∨
    (t ≤ s' ∧
      (ENNReal.ofReal (ℓin ^ (-0.014 : ℝ) / Kc) <
          distOpp S 𝒬 (1 - s') (specGap z (conj z)) (vStarPair (scStieltjes z) (scStieltjes (conj z)))
            (traceGap g₀ (fun x => conj (g₀ x))) (continuation S (s' - c) (twoRes G' G'ᴴ))
            (traceGap g₁ (fun x => conj (g₁ x))) (continuation S (s' - t) (twoRes G Gᴴ)) ∨
        ℓin ^ (-0.014 : ℝ) / Kc <
          distSame (1 - s') z.im (continuation S (s' - c) (twoRes G' G')) (continuation S (s' - t) (twoRes G G)))) := by
  intro G' G
  by_contra hcon
  apply hnot
  intro g' hg' g hg
  obtain rfl := hu₀ g' hg'
  obtain rfl := hu₁ g hg
  simp only [not_or, not_exists, not_and, not_lt] at hcon
  exact ⟨hcon.1, fun hts => hcon.2 hts⟩

/-- **`IntervalConcl` at `t = c`**: with one upper solution, the two resolvents coincide. -/
lemma intervalConcl_self {S : Matrix Λ Λ ℝ} {𝒬 : Matrix Λ Λ ℂ} {ℓin Kc : ℝ} {z : ℂ} {c s' : ℝ}
    {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hℓ : 0 ≤ ℓin) (hK : 0 ≤ Kc)
    (hu : ∀ g₁ g₂, IsUpperSolution H S c z g₁ → IsUpperSolution H S c z g₂ → g₁ = g₂) :
    IntervalConcl S 𝒬 ℓin Kc z c c s' H H := by
  intro g' hg' g hg
  obtain rfl := hu g' g hg' hg
  intro G' G
  refine ⟨fun x y => ?_, fun _ => ⟨?_, ?_⟩⟩
  · have h0 : block (G - G') x y = 0 := by
      simp only [G, G', sub_self]
      ext i j
      rfl
    rw [h0]
    have : matOpNorm (0 : Matrix (Fin M) (Fin M) ℂ) = 0 := by simp [matOpNorm]
    rw [this]
    exact div_nonneg (Real.rpow_nonneg hℓ _) (by positivity)
  · rw [QD.Lib.distOpp_self]
    exact bot_le
  · have : distSame (1 - s') z.im (continuation S (s' - c) (twoRes G' G'))
        (continuation S (s' - c) (twoRes G G)) = 0 := by
      simp only [distSame, G, G', sub_self]
      have : matOpNorm (0 : Matrix Λ Λ ℂ) = 0 := by simp [matOpNorm]
      rw [this, mul_zero]
    rw [this]
    exact div_nonneg (Real.rpow_nonneg hℓ _) hK

/-- **Three shares**: if `ofReal T < d ≤ ofReal u + ofReal v + r` and `T₁ + T₂ + T₃ ≤ T`, then `T₁ < u`, `T₂ < v`
or `ofReal T₃ < r`. -/
lemma lt_of_three_le {d r : ENNReal} {u v T₁ T₂ T₃ T : ℝ} (h₁ : 0 ≤ T₁) (h₂ : 0 ≤ T₂) (h₃ : 0 ≤ T₃)
    (hT : T₁ + T₂ + T₃ ≤ T) (hd : d ≤ ENNReal.ofReal u + ENNReal.ofReal v + r) (hlt : ENNReal.ofReal T < d) :
    T₁ < u ∨ T₂ < v ∨ ENNReal.ofReal T₃ < r := by
  by_contra hcon
  simp only [not_or, not_lt] at hcon
  obtain ⟨hu, hv, hr⟩ := hcon
  have : d ≤ ENNReal.ofReal T := by
    calc d ≤ ENNReal.ofReal u + ENNReal.ofReal v + r := hd
      _ ≤ ENNReal.ofReal T₁ + ENNReal.ofReal T₂ + ENNReal.ofReal T₃ := by
          gcongr
      _ = ENNReal.ofReal (T₁ + T₂ + T₃) := by
          rw [ENNReal.ofReal_add (add_nonneg h₁ h₂) h₃, ENNReal.ofReal_add h₁ h₂]
      _ ≤ ENNReal.ofReal T := ENNReal.ofReal_le_ofReal hT
  exact absurd hlt (not_lt.2 this)

/-- **The second term of `distOpp_horizon_le` by a rescaled increment**: for `h₀ ≤ h(τ, η)`,
`(τ + η)‖A - B‖ ≤ ‖h₀⁻²(B - A)‖`. -/
lemma tau_mul_le_smul {σ : Type*} [Fintype σ] [DecidableEq σ] {τ η h₀ : ℝ} (hpos : 0 < τ + η) (hh₀ : 0 < h₀)
    (hh : h₀ ≤ heightLength τ η) (A B : Matrix σ σ ℂ) :
    (τ + η) * matOpNorm (A - B) ≤ matOpNorm ((((h₀ ^ 2)⁻¹ : ℝ) : ℂ) • (B - A)) := by
  have e : matOpNorm (A - B) = matOpNorm (B - A) := norm_sub_rev A B
  rw [e]
  exact tau_mul_le_of_heightLength hpos hh₀ hh _

/-- **`distSame` by a rescaled increment** (`distSame` of `IntervalConcl` from `cont_tail` with `l = false`). -/
lemma distSame_le_smul {σ : Type*} [Fintype σ] [DecidableEq σ] {τ η h₀ : ℝ} (hpos : 0 < τ + η) (hh₀ : 0 < h₀)
    (hh : h₀ ≤ heightLength τ η) (A B : Matrix σ σ ℂ) :
    distSame τ η A B ≤ matOpNorm ((((h₀ ^ 2)⁻¹ : ℝ) : ℂ) • (B - A)) :=
  tau_mul_le_smul hpos hh₀ hh A B

end QD.M8Distances
