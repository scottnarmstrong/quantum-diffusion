module

public import QD.Proofs.M8Distances.CBound
public import QD.Proofs.M8Distances.FirstFail
public import QD.Proofs.M8Distances.RightOpen
public import QD.Proofs.M8Distances.LeftStep

/-!
# Lemma 13.8, the assembly: one sample (§13.4)

The per-sample predicates of the assembly and the first-failure argument at one sample.
* `EarlierGood … t`: the bounds `Good … K` hold at every reached side of `[s₀, t)` for every `j ≤ j_fin` and upper solution (the
  hypothesis of Step 3's event, verbatim up to the `let`s).
* `SideGood … H t`, `SideGoodLt … H t`: the bounds (strict bounds) at one side of `t`, input `H`, for every `j ≤ j_fin` and every
  upper solution.
* `CSample … Cm`: the sample lies outside every event of `CIntervalBound` (every correction interval, `j ≤ j_fin`, horizon).
* **`sample_all_good`**: at a sample with continuous `Ĥ` (Hermitian paths, Hermitian corrections), if the strict bounds hold at the
  right side of every reached `t ∈ [s₀, s_fin]` whose earlier sides and left side are good (`hR`, parts C and D), then every
  reached side of `[s₀, s_fin]` is good: `all_sides_good` with `hstep` from `good_left_step` and `hR`, `hopen` from
  `eventually_good_right` (finitely many `j`), and vacuously when `t⁺` is not reached (then no later side is reached).
-/

@[expose] public section

open Filter Topology
open scoped Matrix ComplexConjugate

namespace QD.M8Distances

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The bounds hold at every reached side of `[s₀, t)`, for every `j ≤ j_fin` and every upper solution. -/
def EarlierGood (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (E ℓ ℓin K : ℝ) (RL RR : ℝ → Prop)
    (Hh Yt : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (G0 : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (t : ℝ) : Prop :=
  ∀ u, M8.startTime ℓin ≤ u → u < t → ∀ side : Bool, (if side = true then RR u else RL u) →
    ∀ j', j' ≤ M8.jFin ℓ ℓin → ∀ g : Λ → ℂ,
      IsUpperSolution (if side = true then M8.comparisonPath ℓ ℓin Hh Yt u else M8.comparisonPathLeft ℓ ℓin Hh Yt u)
        S u (M8.param E ℓ j') g →
      Good S 𝒬 E ℓ ℓin K (G0 j')
        (if side = true then M8.comparisonPath ℓ ℓin Hh Yt u else M8.comparisonPathLeft ℓ ℓin Hh Yt u) u j' g

/-- The bounds at one side of `t` (input `H`), for every `j ≤ j_fin` and every upper solution. -/
def SideGood (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (E ℓ ℓin K : ℝ) (G0 : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (t : ℝ) : Prop :=
  ∀ j, j ≤ M8.jFin ℓ ℓin → ∀ g : Λ → ℂ, IsUpperSolution H S t (M8.param E ℓ j) g → Good S 𝒬 E ℓ ℓin K (G0 j) H t j g

/-- The strict bounds at one side of `t` (input `H`), for every `j ≤ j_fin` and every upper solution. -/
def SideGoodLt (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (E ℓ ℓin K : ℝ) (G0 : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (t : ℝ) : Prop :=
  ∀ j, j ≤ M8.jFin ℓ ℓin → ∀ g : Λ → ℂ, IsUpperSolution H S t (M8.param E ℓ j) g → GoodLt S 𝒬 E ℓ ℓin K (G0 j) H t j g

/-- The sample lies outside every event of `CIntervalBound` (mesh exponent `C_m`, distance bound `K`). -/
def CSample (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (E ℓ ℓin K : ℝ) (Cm : ℕ) (RL RR : ℝ → Prop)
    (Hh Yt : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (G0 : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  ∀ c' c'', IsCorrectionInterval ℓ ℓin c' c'' → ∀ j, j ≤ M8.jFin ℓ ℓin → ∀ s' ∈ meshHorizons ℓ ℓin Cm, c' ≤ s' →
    ∀ t, c' ≤ t → t < c'' → RL t → EarlierGood S 𝒬 E ℓ ℓin K RL RR Hh Yt G0 t →
      IntervalConcl S 𝒬 ℓin (kCorr ℓ ℓin) (M8.param E ℓ j) c' t s'
        (M8.comparisonPath ℓ ℓin Hh Yt c') (M8.comparisonPath ℓ ℓin Hh Yt t)

/-- Not reaching `t⁺` reaches no side of a later time. -/
lemma not_reached_after {S : Matrix Λ Λ ℝ} {𝒬 : Matrix Λ Λ ℂ} {Cpr qin μ₀ μ E ℓ ℓin : ℝ} {Λobs : Finset (Fin 3 → ℤ)}
    {qpol qstar : ℕ} {Hh Yt : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₀ : ℕ → Λ → ℂ} {t u : ℝ}
    (ht0 : M8.startTime ℓin ≤ t) (hut : t < u)
    (hR : ¬ M8.IsReachedRight S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar Hh Yt g₀ t) :
    ¬ M8.IsReachedLeft S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar Hh Yt g₀ u :=
  fun h => hR ⟨QD.Lib.M8DistShared.isReachedLeft_anti hut.le h, (h.2.2 t ht0 hut).1⟩

/-- **The first failure at one sample.** -/
theorem sample_all_good (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    {𝒬 : Matrix Λ Λ ℂ} {Cpr qin μ₀ μ E ℓ ℓin K : ℝ} {Λobs : Finset (Fin 3 → ℤ)} {qpol qstar : ℕ}
    {Hh Yt : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₀ : ℕ → Λ → ℂ}
    (hz : ∀ j, 0 < (M8.param E ℓ j).im) (hre : ∀ j, |(M8.param E ℓ j).re| < 2) (hL : 1 ≤ ℓin) (hLℓ : ℓin ≤ ℓ)
    (hHc : Continuous Hh) (hHh : ∀ u, (Hh u).IsHermitian) (hY : ∀ s, M8.IsCorrectionTime ℓ ℓin s → (Yt s).IsHermitian)
    (hs0 : 0 ≤ M8.startTime ℓin) (hsF : M8.finTime ℓ < 1) (hK : μ₀ ≤ K)
    (hR : ∀ t, M8.startTime ℓin ≤ t → t ≤ M8.finTime ℓ →
      M8.IsReachedRight (walkMatrix c Λ) 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar Hh Yt g₀ t →
      EarlierGood (walkMatrix c Λ) 𝒬 E ℓ ℓin K
        (M8.IsReachedLeft (walkMatrix c Λ) 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar Hh Yt g₀)
        (M8.IsReachedRight (walkMatrix c Λ) 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar Hh Yt g₀) Hh Yt
        (fun j => shiftedResolvent (Hh (M8.startTime ℓin)) (walkMatrix c Λ) (M8.startTime ℓin) (M8.param E ℓ j) (g₀ j))
        t →
      SideGood (walkMatrix c Λ) 𝒬 E ℓ ℓin K
        (fun j => shiftedResolvent (Hh (M8.startTime ℓin)) (walkMatrix c Λ) (M8.startTime ℓin) (M8.param E ℓ j) (g₀ j))
        (M8.comparisonPathLeft ℓ ℓin Hh Yt t) t →
      SideGoodLt (walkMatrix c Λ) 𝒬 E ℓ ℓin K
        (fun j => shiftedResolvent (Hh (M8.startTime ℓin)) (walkMatrix c Λ) (M8.startTime ℓin) (M8.param E ℓ j) (g₀ j))
        (M8.comparisonPath ℓ ℓin Hh Yt t) t) :
    ∀ t, M8.startTime ℓin ≤ t → t ≤ M8.finTime ℓ →
      (M8.IsReachedLeft (walkMatrix c Λ) 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar Hh Yt g₀ t →
        SideGood (walkMatrix c Λ) 𝒬 E ℓ ℓin K
          (fun j => shiftedResolvent (Hh (M8.startTime ℓin)) (walkMatrix c Λ) (M8.startTime ℓin) (M8.param E ℓ j) (g₀ j))
          (M8.comparisonPathLeft ℓ ℓin Hh Yt t) t) ∧
      (M8.IsReachedRight (walkMatrix c Λ) 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar Hh Yt g₀ t →
        SideGood (walkMatrix c Λ) 𝒬 E ℓ ℓin K
          (fun j => shiftedResolvent (Hh (M8.startTime ℓin)) (walkMatrix c Λ) (M8.startTime ℓin) (M8.param E ℓ j) (g₀ j))
          (M8.comparisonPath ℓ ℓin Hh Yt t) t) := by
  have hc' : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  set G0 : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
    fun j => shiftedResolvent (Hh (M8.startTime ℓin)) (walkMatrix c Λ) (M8.startTime ℓin) (M8.param E ℓ j) (g₀ j) with hG0
  refine all_sides_good
    (GRs := fun t => SideGoodLt (walkMatrix c Λ) 𝒬 E ℓ ℓin K G0 (M8.comparisonPath ℓ ℓin Hh Yt t) t)
    (fun t ht0 ht1 hbef => ?_) (fun t h j hj g hg => (h j hj g hg).good) ?_
  · have hleft : M8.IsReachedLeft (walkMatrix c Λ) 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar Hh Yt g₀ t →
        SideGood (walkMatrix c Λ) 𝒬 E ℓ ℓin K
          (fun j => shiftedResolvent (Hh (M8.startTime ℓin)) (walkMatrix c Λ) (M8.startTime ℓin) (M8.param E ℓ j) (g₀ j))
          (M8.comparisonPathLeft ℓ ℓin Hh Yt t) t := fun hRL =>
      good_left_step hM hc' hdeg hz hre hL hLℓ hHc hHh hY hs0 hK ht0 (by linarith) hRL
        fun u hu0 hut hRLu => (hbef u hu0 hut).1 hRLu
    refine ⟨hleft, fun hRR => hR t ht0 ht1 hRR ?_ (hleft hRR.1)⟩
    intro u hu0 hut side hside j' hj' g hg
    cases side
    · exact (hbef u hu0 hut).1 hside j' hj' g hg
    · exact (hbef u hu0 hut).2 hside j' hj' g hg
  · intro t ht0 htF hRs
    by_cases hRR : M8.IsReachedRight (walkMatrix c Λ) 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar Hh Yt g₀ t
    · have hev : ∀ᶠ u in 𝓝[>] t, ∀ j ∈ Finset.range (M8.jFin ℓ ℓin + 1),
          (∀ g, IsUpperSolution (M8.comparisonPath ℓ ℓin Hh Yt u) (walkMatrix c Λ) u (M8.param E ℓ j) g →
            Good (walkMatrix c Λ) 𝒬 E ℓ ℓin K
              (shiftedResolvent (Hh (M8.startTime ℓin)) (walkMatrix c Λ) (M8.startTime ℓin) (M8.param E ℓ j) (g₀ j))
              (M8.comparisonPath ℓ ℓin Hh Yt u) u j g) ∧
          (∀ g, IsUpperSolution (M8.comparisonPathLeft ℓ ℓin Hh Yt u) (walkMatrix c Λ) u (M8.param E ℓ j) g →
            Good (walkMatrix c Λ) 𝒬 E ℓ ℓin K
              (shiftedResolvent (Hh (M8.startTime ℓin)) (walkMatrix c Λ) (M8.startTime ℓin) (M8.param E ℓ j) (g₀ j))
              (M8.comparisonPathLeft ℓ ℓin Hh Yt u) u j g) := by
        refine (eventually_all_finset _).2 fun j hj => ?_
        exact eventually_good_right hstab hc0 hc1 hbox hc hdeg hM (hz j) hL hHc hHh hY (hs0.trans ht0)
          (htF.trans hsF) fun g hg => hRs hRR j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) g hg
      obtain ⟨u₁, hu₁, hu₁p⟩ := (nhdsGT_basis t).eventually_iff.1 hev
      refine ⟨u₁ - t, by linarith, fun u htu hu => ?_⟩
      have hp := hu₁p ⟨htu, by linarith⟩
      exact ⟨fun _ j hj g hg => (hp j (Finset.mem_range.2 (Nat.lt_succ_of_le hj))).2 g hg,
        fun _ j hj g hg => (hp j (Finset.mem_range.2 (Nat.lt_succ_of_le hj))).1 g hg⟩
    · exact ⟨1, one_pos, fun u htu _ => ⟨fun h => absurd h (not_reached_after ht0 htu hRR),
        fun h => absurd h.1 (not_reached_after ht0 htu hRR)⟩⟩

end QD.M8Distances
