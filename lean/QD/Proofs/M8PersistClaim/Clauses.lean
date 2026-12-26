module

public import QD.Proofs.M8PersistClaim.Frame

/-!
# Splitting the stopped reached sides by clause (§13.2, §13.5)

At a reached side that is stopped, either no upper solution exists at some `z_j` (`badNoSol`; excluded by Proposition 5.1, the
path being Hermitian), or for some upper solution one group of clauses fails: (i)-(ii), the distances, the block change and the
displacement errors (`badDist`; Lemma 13.8); (iii) the strict tests with jumps (`badTests`; Proposition 8.11 with factor `3/4`);
(iii) (8.11) strictly for `G` and `G^*` (`badWeighted`; `M8O11Claim`). `shape_badReached` is the union bound over the four.
-/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace QD.M8PersistClaim

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The input at a side of `t` (`true`: the right value, `false`: the left limit). -/
noncomputable def sideInput (ℓ ℓin : ℝ) (Hhat Ytilde : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (t : ℝ) (side : Bool) :
    Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  if side then M8.comparisonPath ℓ ℓin Hhat Ytilde t else M8.comparisonPathLeft ℓ ℓin Hhat Ytilde t

/-- The top order at a side of `t`. -/
noncomputable def sideQmax (ℓ ℓin : ℝ) (qstar : ℕ) (t : ℝ) (side : Bool) : ℕ :=
  if side then M8.qMax qstar (M8.correctionsAfter ℓ ℓin t) else M8.qMax qstar (M8.correctionsFrom ℓ ℓin t)

/-- The side of `t` is reached. -/
def SideReached (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (Cpr qin μ₀ μ E ℓ ℓin : ℝ) (Λobs : Finset (Fin 3 → ℤ))
    (qpol qstar : ℕ) (Hhat Ytilde : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g₀ : ℕ → Λ → ℂ) (t : ℝ) (side : Bool) : Prop :=
  if side then M8.IsReachedRight S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar Hhat Ytilde g₀ t
  else M8.IsReachedLeft S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar Hhat Ytilde g₀ t

/-- Clauses (i)-(ii) at `z_j` for the upper solution `g` of `H` at `t`. -/
def DistClauses (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (E ℓ ℓin μ : ℝ) (H₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (g₀ : ℕ → Λ → ℂ) (t : ℝ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (j : ℕ) (g : Λ → ℂ) : Prop :=
  let z := M8.param E ℓ j
  let G := shiftedResolvent H S t z g
  let G₀ := shiftedResolvent H₀ S (M8.startTime ℓin) z (g₀ j)
  distFromWalk S 𝒬 t z (conj z) (scStieltjes z) (scStieltjes (conj z)) g (fun x => conj (g x)) (twoRes G Gᴴ) <
      ENNReal.ofReal μ ∧
    distSame (1 - t) z.im (twoRes G G) (walkKernel S t (scStieltjes z) (scStieltjes z)) < μ ∧
    (∀ x y : Λ, matOpNorm (block (G - G₀) x y) < ℓin ^ (-0.01 : ℝ)) ∧
    (heightLength (1 - t) 0 ≤ 2 * heightLength (1 - t) z.im →
      ∀ i : Fin 3, displacementError (1 - t) z.im i (twoRes G Gᴴ)
        (walkKernel S t (scStieltjes z) (scStieltjes (conj z))) < 1)

/-- The strict tests with jumps at `z_j` for the upper solution `g` of `H` at `t`, top order `qm`. -/
def TestClauses (S : Matrix Λ Λ ℝ) (E ℓ ℓin : ℝ) (qpol qstar : ℕ) (H₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (g₀ : ℕ → Λ → ℂ) (t : ℝ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (qm j : ℕ) (g : Λ → ℂ) : Prop :=
  M8.JumpTestsStrict S (g₀ j) (shiftedResolvent H₀ S (M8.startTime ℓin) (M8.param E ℓ j) (g₀ j))
    (shiftedResolvent H S t (M8.param E ℓ j) g) ℓin (M8.param E ℓ j).im t qpol qstar qm

/-- (8.11) strictly at `z_j` for `G` and `G^*`, with the upper solution `g` of `H` at `t`. -/
def WeightedClauses (S : Matrix Λ Λ ℝ) (E ℓ ℓin : ℝ) (qstar : ℕ) (g₀ : ℕ → Λ → ℂ) (t : ℝ)
    (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (j : ℕ) (g : Λ → ℂ) : Prop :=
  M8.JumpWeightedStrict S ℓin t (M8.param E ℓ j).im qstar (g₀ j) (shiftedResolvent H S t (M8.param E ℓ j) g) ∧
    M8.JumpWeightedStrict S ℓin t (M8.param E ℓ j).im qstar (g₀ j) (shiftedResolvent H S t (M8.param E ℓ j) g)ᴴ

/-- Some reached side of a time in `[s₀, s_fin]` has an upper solution at some `z_j` for which `Q` fails. -/
def ReachedSideWith (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (Cpr qin μ₀ μ E ℓ ℓin : ℝ) (Λobs : Finset (Fin 3 → ℤ))
    (qpol qstar : ℕ) (Hhat Ytilde : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g₀ : ℕ → Λ → ℂ) (sF : ℝ)
    (Q : ℝ → Bool → ℕ → (Λ → ℂ) → Prop) : Prop :=
  ∃ t, M8.startTime ℓin ≤ t ∧ t ≤ sF ∧ ∃ side : Bool,
    SideReached S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar Hhat Ytilde g₀ t side ∧ ∃ j ≤ M8.jFin ℓ ℓin, ∃ g : Λ → ℂ,
      IsUpperSolution (sideInput ℓ ℓin Hhat Ytilde t side) S t (M8.param E ℓ j) g ∧ ¬ Q t side j g

/-- Some reached side has no upper solution at some `z_j`. -/
def badNoSol : BadPred := fun S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar Hhat Ytilde g₀ sF =>
  ∃ t, M8.startTime ℓin ≤ t ∧ t ≤ sF ∧ ∃ side : Bool,
    SideReached S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar Hhat Ytilde g₀ t side ∧ ∃ j ≤ M8.jFin ℓ ℓin,
      ¬ ∃ g, IsUpperSolution (sideInput ℓ ℓin Hhat Ytilde t side) S t (M8.param E ℓ j) g

/-- Clauses (i)-(ii) fail at a reached side. -/
def badDist : BadPred := fun S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar Hhat Ytilde g₀ sF =>
  ReachedSideWith S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar Hhat Ytilde g₀ sF fun t side j g =>
    DistClauses S 𝒬 E ℓ ℓin μ (Hhat (M8.startTime ℓin)) g₀ t (sideInput ℓ ℓin Hhat Ytilde t side) j g

/-- The strict tests fail at a reached side. -/
def badTests : BadPred := fun S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar Hhat Ytilde g₀ sF =>
  ReachedSideWith S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar Hhat Ytilde g₀ sF fun t side j g =>
    TestClauses S E ℓ ℓin qpol qStar (Hhat (M8.startTime ℓin)) g₀ t (sideInput ℓ ℓin Hhat Ytilde t side)
      (sideQmax ℓ ℓin qStar t side) j g

/-- (8.11) fails strictly at a reached side. -/
def badWeighted : BadPred := fun S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar Hhat Ytilde g₀ sF =>
  ReachedSideWith S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar Hhat Ytilde g₀ sF fun t side j g =>
    WeightedClauses S E ℓ ℓin qStar g₀ t (sideInput ℓ ℓin Hhat Ytilde t side) j g

/-- The clauses of the stopping rule from existence and the three groups for every upper solution. -/
lemma stopClauses_of_groups {S : Matrix Λ Λ ℝ} {𝒬 : Matrix Λ Λ ℂ} {E ℓ ℓin μ : ℝ} {qpol qstar qm : ℕ}
    {H₀ H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₀ : ℕ → Λ → ℂ} {t : ℝ}
    (hex : ∀ j ≤ M8.jFin ℓ ℓin, ∃ g, IsUpperSolution H S t (M8.param E ℓ j) g)
    (hcl : ∀ j ≤ M8.jFin ℓ ℓin, ∀ g, IsUpperSolution H S t (M8.param E ℓ j) g →
      DistClauses S 𝒬 E ℓ ℓin μ H₀ g₀ t H j g ∧ TestClauses S E ℓ ℓin qpol qstar H₀ g₀ t H qm j g ∧
        WeightedClauses S E ℓ ℓin qstar g₀ t H j g) :
    M8.StopClausesAt S 𝒬 E ℓ ℓin μ qpol qstar H₀ g₀ t H qm := by
  intro j hj
  obtain ⟨g, hg⟩ := hex j hj
  obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7⟩ := hcl j hj g hg
  exact ⟨g, hg, h1, h2, h3, h4, h5, h6, h7⟩

/-- A stopped reached side falls in one of the four predicates. -/
theorem badReached_cases {S : Matrix Λ Λ ℝ} {𝒬 : Matrix Λ Λ ℂ} {Cpr qin μ₀ μ E ℓ ℓin : ℝ} {Λobs : Finset (Fin 3 → ℤ)}
    {qpol qstar : ℕ} {Hhat Ytilde : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₀ : ℕ → Λ → ℂ} {sF : ℝ}
    (h : badReached S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar Hhat Ytilde g₀ sF) :
    ((badNoSol S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar Hhat Ytilde g₀ sF ∨
        badDist S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar Hhat Ytilde g₀ sF) ∨
      badTests S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar Hhat Ytilde g₀ sF) ∨
      badWeighted S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar Hhat Ytilde g₀ sF := by
  by_contra hne
  simp only [not_or] at hne
  obtain ⟨⟨⟨hn0, hn1⟩, hn2⟩, hn3⟩ := hne
  obtain ⟨t, ht0, htF, hside⟩ := h
  have key : ∀ side : Bool, SideReached S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar Hhat Ytilde g₀ t side →
      ¬ M8.StopClausesAt S 𝒬 E ℓ ℓin μ qpol qstar (Hhat (M8.startTime ℓin)) g₀ t (sideInput ℓ ℓin Hhat Ytilde t side)
        (sideQmax ℓ ℓin qstar t side) → False := by
    intro side hR hns
    refine hns (stopClauses_of_groups (fun j hj => ?_) fun j hj g hg => ⟨?_, ?_, ?_⟩)
    · by_contra hng
      exact hn0 ⟨t, ht0, htF, side, hR, j, hj, hng⟩
    · by_contra hng
      exact hn1 ⟨t, ht0, htF, side, hR, j, hj, g, hg, hng⟩
    · by_contra hng
      exact hn2 ⟨t, ht0, htF, side, hR, j, hj, g, hg, hng⟩
    · by_contra hng
      exact hn3 ⟨t, ht0, htF, side, hR, j, hj, g, hg, hng⟩
  rcases hside with ⟨hR, hU⟩ | ⟨hR, hU⟩
  · exact key false hR hU
  · exact key true hR hU

/-- The union bound over the four predicates. -/
theorem shape_badReached (h₀ : Shape badNoSol) (h₁ : Shape badDist) (h₂ : Shape badTests) (h₃ : Shape badWeighted) :
    Shape badReached :=
  Shape.of_two (Shape.of_two (Shape.of_two h₀ h₁ fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h)
      h₂ fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h)
    h₃ fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => badReached_cases h

end QD.M8PersistClaim
