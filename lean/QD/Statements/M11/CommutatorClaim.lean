module

public import QD.Defs.M9.Parameters
public import QD.Defs.M11.Forms
public import QD.Defs.M11.Fields
public import QD.Defs.Setting.Lengths

/-!
# Claim `CommutatorClaim` (§16.7, the commutator bound (16.32)): the exact statement
-/

@[expose] public section

namespace QD.CommutatorClaim

/-- **Claim `CommutatorClaim`**, §16.7 ("We will also commute `B_J` with multiplication by a scalar
function `Y`, acting on the four components at each site. For the output on a partition cell `Q`, let `Q⁺` be its enlargement in
`ℤ³` by `10⌈J^{101}⌉`. Then (16.32) `‖[B_J,Y]p‖_{2,Q} ≤ CJ^{101}Lip_{Q⁺}(Y)‖p‖_{2,Q⁺}`").

Clause map (paper clause; Lean form; difference and reason):

* Setting as in `QD.EllipticClaim`: `c_*`, `I = [lo,hi]`, the L1 prefix of Theorem 3.3 (`B = p.B`), `∃ C M₀`, `E ∈
  I_sym`, `J = J_j`, `sol`, every input `ω` whose field satisfies (C3); `B_J` acts on lattice fields by its rows
  (`QD.statApplyLattice`).
* "a partition cell `Q`": a box `Q = box lo hi` with sides at least `J^{150}` (the cells of §16.7; the bound `|Q⁺| ≤ C|Q|` of
  the
  proof needs sides `≥ cJ^{101}`); `Q⁺ = box (lo - L) (hi + L)`, `L = 10⌈J^{101}⌉`.
* `[B_J, Y]p = B_J(Yp) - Y B_Jp` with `Y : ℤ³ → ℝ` multiplying all four components; `Lip_{Q⁺}(Y)` is read as: for every `K` with
  `|Y(x) - Y(y)| ≤ K|x - y|` on `Q⁺` (Euclidean `|·|`), the bound holds with `K` (equivalent to the bound with the least such
  `K`). `‖·‖_{2,Q} = QD.boxRms Q`.

Satisfiable: `Y` constant (`K = 0`).

Uses: Proposition 16.3 (commuting `B_J` with the cutoff and the rescaled solution on the cells).

Words of the paper's justification: cubes of side `⌈J^{101}⌉`; only neighbouring cubes interact; subtract a common value of `Y`;
(16.18); bounded overlap. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ lo hi : ℝ, -2 < lo → lo ≤ hi → hi < 2 →
  -- L1 (Theorem 3.3 prefix)
  ∃ ν₀max γ₂max : ℝ, 0 < ν₀max ∧ 0 < γ₂max ∧
  ∃ (Cemp₀ : ℝ → ℝ → ℝ → ℝ) (qStar₀ m₀ : ℝ → ℝ),
  ∀ p : M9.Params, p.Admissible →
    (∃ k : ℕ, p.qStar = k) → (∃ k : ℕ, p.m = k) → (∃ k : ℕ, p.q₀ = k) → (∃ k : ℕ, p.qMid = k) →
    p.ν₀ ≤ ν₀max → p.γ₂ ≤ γ₂max →
  ∀ Cemp : ℝ, Cemp₀ p.ν₀ p.b p.b₃ ≤ Cemp → qStar₀ Cemp ≤ p.qStar → p.qStar ≤ p.m → m₀ p.qStar ≤ p.m →
  let B := p.B
  ∃ (C : ℝ) (M₀ : ℕ), ∀ M : ℕ, M₀ ≤ M → ∀ E ∈ intervalSym (Set.Icc lo hi), ∀ j : ℕ,
    let J := lengthJ M B j
    ∀ sol : UpperSolMap M, IsUpperSolutionChoice (timeOf J) (auxParam E J) sol →
    ∀ ω : Input M, (∀ x i, cstar ≤ ω.1 x i) → (∀ x, ω.1.degree x ≤ 1 / 2) →
    ∀ (qlo qhi : Site), IsBoxWithSidesAtLeast (J ^ (150 : ℝ)) (box qlo qhi) →
      let L : ℤ := 10 * ⌈J ^ (101 : ℝ)⌉₊
      let Q := box qlo qhi
      let Qp := box (fun i => qlo i - L) (fun i => qhi i + L)
      ∀ (Y : Site → ℝ) (K : ℝ), (∀ x ∈ Qp, ∀ y ∈ Qp, |Y x - Y y| ≤ K * Site.norm (x - y)) →
      ∀ p : EdgeScalarField Site,
        boxRms Q (fun x c => statApplyLattice sol E J ω (fun y c' => Y y * p y c') x c -
            Y x * statApplyLattice sol E J ω p x c) ≤
          C * J ^ (101 : ℝ) * K * boxRms Qp p

end QD.CommutatorClaim
