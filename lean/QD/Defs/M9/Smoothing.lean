module

public import QD.Defs.Setting.Lengths
public import QD.Defs.M1.Transforms

/-!
# The setting of the antisymmetric part: `b₊`, `𝒲`, `Ψ`, the local energy `ℰ_w(Q)`, the continued transfer (§14.6)

Source: §14.8 ( (14.13), `w'`, the energy `ℰ_w(Q)`), Lemma 14.11 (boxes `Q_r` of
radius `r` about a center; boxes are intersected with the cube, §14).

`𝒫` and `𝒞` are the forms of (3.1) at `τ = J_-^{-2}` (`QD.formP`, `QD.comparisonC`); `S` is the walk matrix of the cube.
-/

@[expose] public section

open scoped Matrix

namespace QD

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {Λ : Finset (Fin 3 → ℤ)}

/-- `b₊ = J_-²/J₊²` (§14.8, (14.13)). -/
noncomputable def smoothingRatio (Jm Jp : ℝ) : ℝ :=
  Jm ^ 2 / Jp ^ 2

/-- `𝒲 = b₊𝒫 + (1 - b₊)𝒞` (§14.8, (14.13)). -/
noncomputable def smoothingW (bp : ℝ) (P C : Matrix σ σ ℂ) : Matrix σ σ ℂ :=
  (bp : ℂ) • P + ((1 - bp : ℝ) : ℂ) • C

/-- `Ψ = b₊ 𝒲⁻¹` (§14.8, (14.13)). Statements assert that `𝒲` is invertible (on the event its
real part dominates `c(b₊ Id + Φ)` ). -/
noncomputable def smoothingPsi (bp : ℝ) (W : Matrix σ σ ℂ) : Matrix σ σ ℂ :=
  (bp : ℂ) • W⁻¹

/-- The smoothed potential `w' = (Id + J_-²(Id - S))⁻¹ w` (§14.8). The inverse exists for a walk matrix (`0 ⪯ Id - S`);
statements assert what they use. -/
noncomputable def smoothedPotential (Jm : ℝ) (S : Matrix σ σ ℝ) (w : σ → ℂ) : σ → ℂ :=
  (1 + ((Jm ^ 2 : ℝ) : ℂ) • (1 - cplx S))⁻¹ *ᵥ w

/-- `‖w‖²_Q = ∑_{x ∈ Q} |wₓ|²` for a site vector `w` on the cube `Λ` and a set `Q` of sites (§14.8). -/
noncomputable def siteNormSqOn (Q : Finset (Fin 3 → ℤ)) (w : Λ → ℂ) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x : Λ => x.1 ∈ Q), ‖w x‖ ^ 2

/-- `‖∇w‖²_Q`: the sum of `|w_y - w_x|²` over the internal unoriented nearest-neighbour bonds `{x, y}` of `Q` (both endpoints in
`Q` and in the cube), with unit weights (§14.8); each bond is counted once, as `y = x + eᵢ`. -/
noncomputable def gradNormSqOn (Q : Finset (Fin 3 → ℤ)) (w : Λ → ℂ) : ℝ :=
  ∑ x : Λ, ∑ y ∈ Finset.univ.filter (fun y : Λ => x.1 ∈ Q ∧ y.1 ∈ Q ∧ ∃ i : Fin 3, y.1 = x.1 + coordVec i),
    ‖w y - w x‖ ^ 2

/-- The local energy `ℰ_w(Q) = ‖w - w'‖²_Q + b₊‖w‖²_Q + J_-²‖∇w'‖²_Q`, `w' = (Id + J_-²(Id - S))⁻¹ w` (§14.8). -/
noncomputable def localEnergy (Jm bp : ℝ) (S : Matrix Λ Λ ℝ) (w : Λ → ℂ) (Q : Finset (Fin 3 → ℤ)) : ℝ :=
  siteNormSqOn Q (w - smoothedPotential Jm S w) + bp * siteNormSqOn Q w + Jm ^ 2 * gradNormSqOn Q (smoothedPotential Jm S w)

/-- The box `Q_r = {y ∈ Λ : |y - x|_∞ ≤ r}` of radius `r` about the center `x`, intersected with the cube `Λ` (§14, Lemma 14.11). -/
noncomputable def boxAbout (Λ : Finset (Fin 3 → ℤ)) (x : Fin 3 → ℤ) (r : ℝ) : Finset (Fin 3 → ℤ) :=
  Λ.filter fun y => (supDist x y : ℝ) ≤ r

/-- `𝓕_{J₊^{-2}}`, the transfer matrix of the deterministic continuation from `s_{J_-}` to `s_{J₊}` (§14.8): transfer
`QD.transfer` at the remaining time `J₊^{-2}` of the continuation `(Id - (s_{J₊} - s_{J_-}) X S)⁻¹ X` of `X` at `s_{J_-}`
(`QD.continuation`, (5.20)). Defined where the two inverses exist; statements assert it (Lemma 5.7 gives
the continuation of a real pair on the positive branch, proof of Lemma 14.12). -/
noncomputable def continuedTransfer (S : Matrix σ σ ℝ) (Jm Jp : ℝ) (X : Matrix σ σ ℂ) : Matrix σ σ ℂ :=
  transfer S (tauOf Jp) (continuation S (timeOf Jp - timeOf Jm) X)

end QD
