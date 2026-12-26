module

public import QD.Statements.M3.Increments
public import QD.Proofs.M8Distances.Step3Pair

/-!
# Lemma 13.8, Step 3 (Step 3 ): Proposition 7.1 at one parameter, from the live clauses

`QD.Increments.Stmt` is applied with `ζ₁ = ζ₂ = z_j = E + iη` (`η > 0`), `up₁ = true` and `up₂` free (the repeated pair for
`up₂ = true`, the conjugate pair for `up₂ = false`), the trace field `gf ζ = g` for both parameters, and the fourth-power
parameter `υ = υ_* = L^{-0.04}`. Its per-time hypotheses are `LiveAt` (the five conclusions of
`QD.M8Distances.paramClauses_of_stop`) at every time of `[s_in, σ ∧ s']`; `realPair` and the condition `η = 0 → s' < 1` are vacuous.
The result `increments_of_live` is the per-interval probability bound with `w` free: (the continuation to `s'`
is defined), the increments over every group of `h₀⁻²𝒴` and (conjugate pair) of `C°_{τ'}`, and the block change.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexConjugate NNReal

namespace QD.M8Distances

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The per-time hypotheses of Proposition 7.1 at one parameter `ζ = E + iη` with the trace field `g` (the conclusions
of
`paramClauses_of_stop`): branch, fourth power with `υ = L^{-0.04}`, `DataBounds`, both distances at most `ε₂`. -/
def LiveAt (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (n : ℕ) (L R ε₂ E η t : ℝ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (g : Λ → ℂ) : Prop :=
  M4.IsStabilityBranch H S t ⟨E, η⟩ g ∧
    M3.FourthPowerHyp (L ^ (-(4 / 100 : ℝ))) (heightLength (1 - t) η) (shiftedResolvent H S t ⟨E, η⟩ g) ∧
    M3.DataBounds S t η (scStieltjes ⟨E, η⟩) n L R ε₂ (shiftedResolvent H S t ⟨E, η⟩ g) g ∧
    distFromWalk S 𝒬 t ⟨E, η⟩ (conj ⟨E, η⟩) (scStieltjes ⟨E, η⟩) (conj (scStieltjes ⟨E, η⟩)) g (fun x => conj (g x))
      (twoRes (shiftedResolvent H S t ⟨E, η⟩ g) (shiftedResolvent H S t ⟨E, η⟩ g)ᴴ) ≤ ENNReal.ofReal ε₂ ∧
    distSame (1 - t) η (twoRes (shiftedResolvent H S t ⟨E, η⟩ g) (shiftedResolvent H S t ⟨E, η⟩ g))
      (walkKernel S t (scStieltjes ⟨E, η⟩) (scStieltjes ⟨E, η⟩)) ≤ ε₂

/-- **Proposition 7.1 at one parameter from the live clauses** (proof of Lemma 13.8). See the module docstring.
-/
theorem increments_of_live (hInc : QD.Increments.Stmt) {cstar a b : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) :
    ∃ C c' L₀ ε₂₀ : ℝ, 0 < C ∧ 0 < c' ∧ 2 ≤ L₀ ∧ 0 < ε₂₀ ∧
    ∀ ν₀ : ℝ, 0 < ν₀ → ν₀ ≤ 1 / 10 ^ 16 → ∀ L : ℝ, L₀ ≤ L → ∀ ε₂ : ℝ, 0 < ε₂ → ε₂ ≤ ε₂₀ →
    ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ M : ℕ, 1 ≤ M → ∀ E η : ℝ, E ∈ Set.Icc a b → 0 < η → η ≤ 1 → ∀ (up₂ : Bool) (𝒢 : Finpartition Λ),
    ∀ (sIn s' : ℝ≥0) (h₀ : ℝ), sIn ≤ s' → (s' : ℝ) ≤ 1 →
      (∀ t : ℝ≥0, sIn ≤ t → t ≤ s' → h₀ ≤ heightLength (1 - t) η ∧ heightLength (1 - t) η ≤ 2 * h₀) →
    ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
    ∀ σ : Ω → ℝ≥0, IsStoppingTime ℱ (fun ω => (σ ω : WithTop ℝ≥0)) → (∀ ω, sIn ≤ σ ω) →
    ∀ (H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : ℝ≥0 → Ω → Λ → ℂ),
    Measurable[ℱ sIn] (H' sIn) → (∀ ω, (H' sIn ω).IsHermitian) →
    (∀ t ω, sIn ≤ t → H' t ω = H' sIn ω + ∑ ι : CubeDirection Λ M,
      ((W ι.toLattice t ω - W ι.toLattice sIn ω : ℝ) : ℂ) • direction (walkMatrix c Λ) ι) →
    StronglyAdapted ℱ g → (∀ ω, ContinuousOn (fun t => g t ω) (Set.Icc sIn (min (σ ω) s'))) →
    (∀ t ω, sIn ≤ t → t ≤ min (σ ω) s' →
      LiveAt (walkMatrix c Λ) (cellAverage 𝒢) n L (M3.lengthR L ν₀) ε₂ E η t (H' t ω) (g t ω)) →
    ∀ w : ℝ, 1 ≤ w →
    let S := walkMatrix c Λ
    let G : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => shiftedResolvent (H' t ω) S t ⟨E, η⟩ (g t ω)
    let G₂ : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => if up₂ then G t ω else (G t ω)ᴴ
    let σ' : Ω → ℝ≥0 := fun ω => min (σ ω) s'
    let R := M3.lengthR L ν₀
    let bnd : ℝ := M3.incrementBound C R w (L ^ (-(4 / 100 : ℝ)))
    let big : (ℝ≥0 → Ω → Matrix Λ Λ ℂ) → Set Ω := fun I =>
      {ω | ∃ t₁ t₂ : ℝ≥0, sIn ≤ t₁ ∧ t₁ ≤ t₂ ∧ t₂ ≤ σ' ω ∧ bnd < matOpNorm (I t₂ ω - I t₁ ω)}
    let ζ : ℂ := ⟨E, η⟩
    let mz : ℂ := scStieltjes ζ
    (∀ t ω, sIn ≤ t → t ≤ σ' ω → IsUnit (1 - (((s' : ℝ) - t : ℝ) : ℂ) • (twoRes (G t ω) (G₂ t ω) * cplx S))) ∧
    (∀ 𝒮 : Finset (Root Λ),
      (∀ I : ℝ≥0 → Ω → Matrix Λ Λ ℂ, M3.IsGroupIncrement P ℱ (fun ι => W ι.toLattice) 𝒮 sIn σ'
          (fun ι t ω => (((h₀ ^ 2)⁻¹ : ℝ) : ℂ) • M7.contNoise S t s' (G t ω) (G₂ t ω) ι)
          (fun t ω => (((h₀ ^ 2)⁻¹ : ℝ) : ℂ) • ∑ r ∈ 𝒮, M7.contRootDrift S t s' (G t ω) (G₂ t ω) r) I →
        ∀ A : Set Ω, MeasurableSet[ℱ sIn] A →
          P (A ∩ big I) ≤ ENNReal.ofReal (C * (n : ℝ) ^ 3 * Real.exp (-(c' * w))) * P A) ∧
      (up₂ = false → ∀ I : ℝ≥0 → Ω → Matrix Λ Λ ℂ, M3.IsGroupIncrement P ℱ (fun ι => W ι.toLattice) 𝒮 sIn σ'
          (fun ι t ω => M7.centredCircNoise S (cellAverage 𝒢) (specGap ζ (conj ζ)) (vStarPair mz (conj mz)) t s'
            (G t ω) (G t ω)ᴴ ι)
          (fun t ω => ∑ r ∈ 𝒮, M7.centredCircRootDrift S (cellAverage 𝒢) (specGap ζ (conj ζ)) (vStarPair mz (conj mz)) t
            s' (G t ω) (G t ω)ᴴ r) I →
        ∀ A : Set Ω, MeasurableSet[ℱ sIn] A →
          P (A ∩ big I) ≤ ENNReal.ofReal (C * (n : ℝ) ^ 3 * Real.exp (-(c' * w))) * P A)) ∧
    ∀ x y : Λ, ∀ A : Set Ω, MeasurableSet[ℱ sIn] A →
      P (A ∩ {ω | ∃ t₁ t₂ : ℝ≥0, sIn ≤ t₁ ∧ t₁ ≤ t₂ ∧ t₂ ≤ σ' ω ∧
          C * R ^ 200 * L ^ (-(4 / 100 : ℝ)) * (1 + √(w / M)) < matOpNorm (block (G t₂ ω - G t₁ ω) x y)}) ≤
        ENNReal.ofReal (C * Real.exp (C * M - c' * w)) * P A := by
  obtain ⟨C, c', L₀, ε₂₀, hC, hc', hL₀, hε₂₀, hmain⟩ := hInc cstar hc0 hc1 a b ha hab hb
  refine ⟨C, c', L₀, ε₂₀, hC, hc', hL₀, hε₂₀, ?_⟩
  intro ν₀ hν₀ hν₀' L hL ε₂ hε₂ hε₂' n Λ hΛ c hc hdeg M hM E η hE hη hη1 up₂ 𝒢 sIn s' h₀ hss hs1 hh Ω mΩ P ℱ W hW σ
    hσ hsσ H' g hH0 hherm hform hgad hgc hlive w hw
  have hLpos : 0 < L := by linarith
  have hυ1 : L ^ (-(4 / 100 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hυ0 : 0 < L ^ (-(4 / 100 : ℝ)) := Real.rpow_pos_of_pos hLpos _
  have key := hmain ν₀ hν₀ hν₀' L hL ε₂ hε₂ hε₂' n Λ hΛ c hc hdeg M hM E E η hE hE hη.le hη1 true up₂
    (fun h => absurd h (by decide)) 𝒢 sIn s' h₀ hss hs1 (fun h => absurd h hη.ne') hh Ω mΩ P ℱ W hW σ hσ
    hsσ H' (fun _ => g) (fun _ _ => L ^ (-(4 / 100 : ℝ))) (fun _ => L ^ (-(4 / 100 : ℝ))) hH0 hherm hform
    (fun _ _ => ⟨hgad, hgc⟩) measurable_const (fun _ => ⟨hυ0, hυ1⟩) (fun t ω hl => by
      have h := liveClause_of_param (M := M) (𝒬 := cellAverage 𝒢) (gf := fun _ => g t ω) (up₂ := up₂) hη hLpos rfl rfl
        (hlive t ω hl.1 hl.2)
      exact ⟨h.1.1, h.1.2, h.2.1, h.2.2.1, h.2.2.2, fun hr => absurd hr.1 hη.ne'⟩) w hw
  obtain ⟨h2, h3⟩ := key
  have hm : (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary (⟨E, η⟩ : ℂ).re) = scStieltjes ⟨E, η⟩ := ite_eq_left hη
  refine ⟨fun t ω h1 h2' => (h2 t ω ⟨h1, h2'⟩).1, fun 𝒮 => ⟨(h3 𝒮).1, fun hu I hI A hA => ?_⟩,
    fun x y A hA => (h3 ∅).2.2.2 ⟨E, η⟩ (Set.mem_insert _ _) x y A hA⟩
  subst hu
  rw [← hm] at hI
  exact (h3 𝒮).2.1 (by decide) I hI A hA

end QD.M8Distances
