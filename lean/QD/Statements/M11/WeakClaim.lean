module

public import QD.Defs.M9.Parameters
public import QD.Defs.M11.Forms
public import QD.Defs.M11.Response
public import QD.Defs.Setting.Inputs

/-!
# Claim `WeakClaim` (§16.3, the weak equation (16.16)): the exact statement
-/

@[expose] public section

open scoped Matrix

namespace QD.WeakClaim

/-- **Claim `WeakClaim`**, §16.3 ("For `u = v + Jw` and tests `u' = v' + Jw'`, the weak equation we use
is (16.16) `r²⟨(∂v',w'), B^Λ(∂v,w)⟩_{(r)} + ζ⟨u', ϖu⟩_{(r)} = ⟨u', Tᵗf_r⟩_{(r)}`. Testing with `u' = 0` gives precisely the
minimizing split of (16.12), since the last term there is constant at fixed `u`. The split is unique and linear in `u`.
Testing with the minimizing split of each `u'` and polarizing (16.12) gives the second equation of (16.5). Conversely,
these two classes of tests span all pairs, so a solution of that equation with its minimizing split solves (16.16).").

Clause map (paper clause; Lean form; difference and reason):

* Setting: `B^Λ` is defined from `𝓡` at the positive branch, which needs the real branch and the inverse in (16.2), and
  its minimizing split needs coercivity (16.15); the paper uses the claim on the event `Good` of Lemma 16.7. **Reading**
  (DET lemmas on `Good`, as `QD.M11Form`, `QD.EllipticClaim`): the Theorem 3.3 prefix through L1 item 15, `∃ M₀`
  (no constant occurs), `Λ = cube a₀ n` with a datum `Z = ∅`, `a ≤ M^{-0.45}`, `e ≤ M^{-0.41}`, `Good`, the positive branch `g`.
  Added conclusion: the inverse in (16.2) exists (`B^Λ`, `𝒞_s` presuppose it).
* Complex fields: `u, v, w : Λ → ℂ`; `(∂v, w)` the complex edge and scalar field (internal bonds of `Λ`, zero elsewhere); "its
  sesquilinear extension" (§16.3): `⟨p', B^Λp⟩ = B(Re p', Re p) + B(Im p', Im p) + i(B(Re p', Im p) - B(Im p', Re p))` with
  `B = QD.cubeB`; `⟨·,·⟩_{(r)} = QD.scaledInner r`, so the first term is `r² · r^{-3}⟨(∂v',w'), B^Λ(∂v,w)⟩`.
* "the minimizing split of (16.12)": `(v,w)` with `v + Jw = u` minimizing `⟨(∂v,w), B^Λ(∂v,w)⟩` (the bracket of
  (16.12) is this form, `J^{-2} = τ`; the last term is constant at fixed `u`) among all splits of `u`.
* "Testing with `u' = 0` gives precisely the minimizing split": for a split `(v,w)` of `u`, it is minimizing iff `⟨(∂v',w'),
  B^Λ(∂v,w)⟩ = 0` for every split `(v',w')` of `0`.
* "The split is unique and linear in `u`": a ℂ-linear map `L` with `L u` minimizing for every `u`, and every minimizing split of
  `u` equals `L u`.
* "a solution of that equation with its minimizing split solves (16.16)" and the converse ("testing … gives the second
  equation of (16.5)"): for every `r > 0`, `ζ`, `f`, `u` and its minimizing split, (16.16) for all tests `(v',w')` iff
  `QD.IsCubeResponse r τ 𝒞_s T ζ f u` (`𝒞_s = QD.symPart` of `QD.slidingComparison`, `T` the sliding transform, `ϖ = Tᵗ𝟙`).

Satisfiable: as for `QD.M11Form`.

Uses: Proposition 16.3 (the two-scale expansion is tested in (16.16)).

Words of the paper's justification: testing with `u' = 0`; the last term of (16.12) is constant at fixed `u`; polarizing
(16.12); the two classes of tests span all pairs. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ lo hi : ℝ, -2 < lo → lo ≤ hi → hi < 2 →
  -- L0 (Theorem 3.3 prefix)
  ∃ Cpr₀ Cbulk₀ : ℝ, ∀ Cpr Cbulk : ℝ, Cpr₀ ≤ Cpr → Cbulk₀ ≤ Cbulk →
  -- L1 (Theorem 3.3 prefix)
  ∃ ν₀max γ₂max : ℝ, 0 < ν₀max ∧ 0 < γ₂max ∧
  ∃ (Cemp₀ : ℝ → ℝ → ℝ → ℝ) (qStar₀ m₀ : ℝ → ℝ),
  ∀ p : M9.Params, p.Admissible →
    (∃ k : ℕ, p.qStar = k) → (∃ k : ℕ, p.m = k) → (∃ k : ℕ, p.q₀ = k) → (∃ k : ℕ, p.qMid = k) →
    p.ν₀ ≤ ν₀max → p.γ₂ ≤ γ₂max →
  ∀ Cemp : ℝ, Cemp₀ p.ν₀ p.b p.b₃ ≤ Cemp → qStar₀ Cemp ≤ p.qStar → p.qStar ≤ p.m → m₀ p.qStar ≤ p.m →
  let ν₀ := p.ν₀
  let q₀ := p.q₀
  let B := p.B
  let γ₃ := p.γ₃
  -- L1 item 15 (Theorem 3.3 prefix)
  ∃ CG₀ : ℝ, ∀ CG : ℝ, CG₀ ≤ CG →
  ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
  ∀ cf : Cond, (∀ x j, cstar ≤ cf x j) → (∀ x, cf.degree x ≤ 1 / 2) →
  ∀ (j : ℕ) (E : ℝ) (a₀ : Site) (n : ℕ) (𝒢 : Finpartition (cube a₀ n)),
    IsDatumAtLevel (Set.Icc lo hi) M B Cbulk j (cube a₀ n) n E 𝒢 [] →
  ∀ a e : ℝ, 0 ≤ a → a ≤ (M : ℝ) ^ (-(0.45 : ℝ)) → 0 ≤ e → e ≤ (M : ℝ) ^ (-(0.41 : ℝ)) →
  ∀ H' : Matrix (cube a₀ n × Fin M) (cube a₀ n × Fin M) ℂ, GoodAtLevel Cpr ν₀ Cemp q₀ B γ₃ CG cf j E 𝒢 [] a e H' →
    let J := lengthJ M B j
    let Λ := cube a₀ n
    let S := walkMatrix cf Λ
    let τ := tauOf J
    ∀ g : Λ → ℂ, IsPositiveBranch H' S (timeOf J) E g →
      let G := shiftedResolvent H' S (timeOf J) (E : ℂ) g
      let 𝒬 := slidingAverage Λ (ellOf J)
      let T := slidingTransform 𝒬 (massRatio g (vStarReal E))
      let Cs := symPart (slidingComparison S 𝒬 τ (vStarReal E) g G)
      -- the complex field `(∂v, w)`
      let pOf : (Λ → ℂ) → (Λ → ℂ) → Site → Option (Fin 3) → ℂ := fun v w x c =>
        match c with
        | some i => if x ∈ Λ ∧ x + coordVec i ∈ Λ then siteValue v (x + coordVec i) - siteValue v x else 0
        | none => siteValue w x
      let Bre : (Site → Option (Fin 3) → ℂ) → (Site → Option (Fin 3) → ℝ) := fun p x c => (p x c).re
      let Bim : (Site → Option (Fin 3) → ℂ) → (Site → Option (Fin 3) → ℝ) := fun p x c => (p x c).im
      let b : (Site → Option (Fin 3) → ℝ) → (Site → Option (Fin 3) → ℝ) → ℝ := cubeB cf a₀ n J E H' g
      -- the sesquilinear extension `⟨p', B^Λ p⟩`
      let Bc : (Site → Option (Fin 3) → ℂ) → (Site → Option (Fin 3) → ℂ) → ℂ := fun p' p =>
        ((b (Bre p') (Bre p) + b (Bim p') (Bim p) : ℝ) : ℂ) +
          Complex.I * ((b (Bre p') (Bim p) - b (Bim p') (Bre p) : ℝ) : ℂ)
      let IsSplit : (Λ → ℂ) → (Λ → ℂ) × (Λ → ℂ) → Prop := fun u vw => vw.1 + (J : ℂ) • vw.2 = u
      let IsMinSplit : (Λ → ℂ) → (Λ → ℂ) × (Λ → ℂ) → Prop := fun u vw =>
        IsSplit u vw ∧ ∀ vw' : (Λ → ℂ) × (Λ → ℂ), IsSplit u vw' →
          (Bc (pOf vw.1 vw.2) (pOf vw.1 vw.2)).re ≤ (Bc (pOf vw'.1 vw'.2) (pOf vw'.1 vw'.2)).re
      IsUnit (1 + (τ : ℂ) • (twoRes G Gᴴ * (1 - cplx S))) ∧
      -- testing with `u' = 0` characterizes the minimizing split
      (∀ (u : Λ → ℂ) (vw : (Λ → ℂ) × (Λ → ℂ)), IsSplit u vw →
        (IsMinSplit u vw ↔ ∀ vw' : (Λ → ℂ) × (Λ → ℂ), IsSplit 0 vw' → Bc (pOf vw'.1 vw'.2) (pOf vw.1 vw.2) = 0)) ∧
      -- the split is unique and linear in `u`
      (∃ L : (Λ → ℂ) →ₗ[ℂ] (Λ → ℂ) × (Λ → ℂ), ∀ u : Λ → ℂ,
        IsMinSplit u (L u) ∧ ∀ vw : (Λ → ℂ) × (Λ → ℂ), IsMinSplit u vw → vw = L u) ∧
      -- (16.16) with the minimizing split is equivalent to the cube equation
      ∀ (r : ℝ), 0 < r → ∀ (ζ : ℂ) (f : EuclideanSpace ℝ (Fin 3) → ℂ) (u : Λ → ℂ) (vw : (Λ → ℂ) × (Λ → ℂ)),
        IsMinSplit u vw →
        ((∀ vw' : (Λ → ℂ) × (Λ → ℂ),
            let u' := vw'.1 + (J : ℂ) • vw'.2
            ((r ^ 2 * r ^ (-3 : ℤ) : ℝ) : ℂ) * Bc (pOf vw'.1 vw'.2) (pOf vw.1 vw.2) +
                ζ * scaledInner r u' (fun x => transposeSum T x * u x) =
              scaledInner r u' (cubeSource T r f)) ↔
          IsCubeResponse r τ Cs T ζ f u)

end QD.WeakClaim
