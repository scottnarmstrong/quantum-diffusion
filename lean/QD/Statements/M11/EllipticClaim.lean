module

public import QD.Defs.M9.Parameters
public import QD.Defs.M11.Forms
public import QD.Defs.Setting.Inputs

/-!
# Claim `EllipticClaim` (§16.3, the bounds (16.18), range and input radius of `B_J`): the exact statement
-/

@[expose] public section

namespace QD.EllipticClaim

/-- **Claim `EllipticClaim`**, §16.3 ("this gives a bounded self-adjoint operator … with
(16.18) `‖B_J - diag(c,1)‖ ≤ CM^{-0.39}log(eM) ≤ CM^{-0.389}`, `(c_*/2)Id ⪯ B_J ⪯ 2Id`. The last bounds hold for large
`M` by (C3), on every sample, and hold also for `B^Λ` on the event of Lemma 16.5. … a row at `x` has range and input
radius at most `J^{101}` … The same input radius suffices for `ϖ_J(x)`. Translation … translates the operator and mass.").

Clause map (paper clause; Lean form; difference and reason):

* `B_J` at the inputs `ω` is the form `QD.statFormB sol E J ω` with kernel `QD.statKernel` (rows by `QD.statApplyLattice`); `ϖ_J`
  is `QD.auxMass`; `sol` any choice of upper solutions at `(s_J, E + iJ^{-10})`; `E ∈ I_sym` (§16), `J = J_j` with `B = p.B` of
  the Theorem 3.3 prefix through L1 item 15 (`C_pr, C_bulk, C_emp, C_G` are used by the `B^Λ` part). "on every
  sample": for every input `ω` whose field satisfies (C3).
* Constants: `C, M₀` depend on `c_*`, `I` and the structural parameters (`∃` after the prefix); "for large `M`".
* (16.18), first bound: for finitely supported fields `p, p'`, `|B_J(p,p') - ⟨p, diag(c,1)p'⟩| ≤ CM^{-0.389}‖p‖‖p'‖`
  (operator norm of the difference, read on finitely supported fields: `B_J` is defined there first, §16.3); second:
  `(c_*/2)‖p‖² ≤
  B_J(p,p) ≤ 2‖p‖²`; self-adjointness: the kernel is symmetric.
* "a row at `x` has range and input radius at most `J^{101}`": `B_J(ω)_{(x,a),(y,b)} = 0` for `|x - y|_∞ >
  J^{101}`, and the row at `x` is unchanged when the inputs within distance `J^{101}` of `x` are unchanged (`QD.InputsAgreeNear`);
  the same for `ϖ_J(x)`.
* "Translation … translates the operator and mass": `B_J(τ_zω)_{(x,a),(y,b)} = B_J(ω)_{(x+z,a),(y+z,b)}` and `ϖ_J(τ_zω)(x) =
  ϖ_J(ω)(x+z)`.
* "hold also for `B^Λ` on the event of Lemma 16.5": with the hypotheses of `QD.M11Form` (the Theorem 3.3 prefix through
  L1 item 15, generalized `a, e`, a datum with `Z = ∅`, `Good`), `(c_*/2)‖p‖_Λ² ≤ B^Λ(p,p) ≤ 2‖p‖_Λ²` (`QD.cubeB` at
  the positive branch), with `‖·‖_Λ` over the components the cube form reads.

Satisfiable: inputs with (C3) exist; `Good` as in `QD.M11Form`.

Uses: Proposition 16.1 (the bounds pass to the stationary space), Lemma 16.9 (`𝒦`, input radii `J^{101}`),
Lemma 16.10 (input radii), Proposition 16.3 (coercivity on the cube, (16.32)).

Words of the paper's justification: Lemma 16.6 and the sum in (16.15) with the clipping (16.17); (C3);
paths within `CJ^{1.1}` of their end boxes; translation permutes the partitions. -/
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
  ∃ (C : ℝ) (M₀ : ℕ), ∀ M : ℕ, M₀ ≤ M → ∀ E ∈ intervalSym (Set.Icc lo hi), ∀ j : ℕ,
    let J := lengthJ M B j
    let fnorm : EdgeScalarField Site → ℝ := fun p => √(∑ᶠ x : Site, ∑ c, p x c ^ 2)
    let FS : EdgeScalarField Site → Prop := fun p => (Function.support fun x => ∑ c, p x c ^ 2).Finite
    (∀ sol : UpperSolMap M, IsUpperSolutionChoice (timeOf J) (auxParam E J) sol →
      ∀ ω : Input M, (∀ x i, cstar ≤ ω.1 x i) → (∀ x, ω.1.degree x ≤ 1 / 2) →
        (∀ p p', FS p → FS p' →
          |statFormB sol E J ω p p' - ∑ᶠ x : Site, ((∑ i : Fin 3, ω.1 x i * p x (some i) * p' x (some i)) + p x none * p' x none)|
            ≤ C * (M : ℝ) ^ (-(0.389 : ℝ)) * fnorm p * fnorm p') ∧
        (∀ p, FS p → cstar / 2 * fnorm p ^ 2 ≤ statQuadB sol E J ω p ∧ statQuadB sol E J ω p ≤ 2 * fnorm p ^ 2) ∧
        (∀ x a y b, statKernel sol E J ω x a y b = statKernel sol E J ω y b x a) ∧
        (∀ x a y b, J ^ (101 : ℝ) < (supDist x y : ℝ) → statKernel sol E J ω x a y b = 0) ∧
        (∀ x ω', InputsAgreeNear (J ^ (101 : ℝ)) x ω ω' →
          (∀ a y b, statKernel sol E J ω x a y b = statKernel sol E J ω' x a y b) ∧ auxMass sol E J ω x = auxMass sol E J ω' x) ∧
        ∀ z x, (∀ a y b, statKernel sol E J (inputShift z ω) x a y b = statKernel sol E J ω (x + z) a (y + z) b) ∧
          auxMass sol E J (inputShift z ω) x = auxMass sol E J ω (x + z)) ∧
    -- the same bounds for `B^Λ` on the event of Lemma 16.5
    ∀ cf : Cond, (∀ x j, cstar ≤ cf x j) → (∀ x, cf.degree x ≤ 1 / 2) →
    ∀ (a₀ : Site) (n : ℕ) (𝒢 : Finpartition (cube a₀ n)),
      IsDatumAtLevel (Set.Icc lo hi) M B Cbulk j (cube a₀ n) n E 𝒢 [] →
    ∀ a e : ℝ, 0 ≤ a → a ≤ (M : ℝ) ^ (-(0.45 : ℝ)) → 0 ≤ e → e ≤ (M : ℝ) ^ (-(0.41 : ℝ)) →
    ∀ H' : Matrix (cube a₀ n × Fin M) (cube a₀ n × Fin M) ℂ, GoodAtLevel Cpr ν₀ Cemp q₀ B γ₃ CG cf j E 𝒢 [] a e H' →
    ∀ g : cube a₀ n → ℂ, IsPositiveBranch H' (walkMatrix cf (cube a₀ n)) (timeOf J) E g →
      let Λ := cube a₀ n
      let cubeNorm : EdgeScalarField Site → ℝ := fun p =>
        √(∑ x ∈ Λ, (p x none ^ 2 + ∑ i : Fin 3, if x + coordVec i ∈ Λ then p x (some i) ^ 2 else 0))
      ∀ p : EdgeScalarField Site, cstar / 2 * cubeNorm p ^ 2 ≤ cubeB cf a₀ n J E H' g p p ∧
        cubeB cf a₀ n J E H' g p p ≤ 2 * cubeNorm p ^ 2

end QD.EllipticClaim
