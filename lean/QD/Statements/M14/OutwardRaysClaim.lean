module

public import QD.Defs.M14.Shells

/-!
# Claim `OutwardRaysClaim` (outward rays from a shell): the exact statement
-/

@[expose] public section

namespace QD.OutwardRaysClaim

/-- **Claim `OutwardRaysClaim`**, proof of Lemma 19.6 (inside the proof of Lemma 19.6), used at the proof of Lemma 19.7
(proof of Lemma 19.7). Deterministic combinatorics of the shells `𝒮_k = shellSet x₀ k`.

Paper: "starting at each orbital, follow the first coordinate away from `x₀` to the edge of the central cube, retaining the
orbital index and choosing the positive direction at equality. These rays miss `𝖢` and are disjoint, since at fixed second and
third coordinates the two possible distinct first coordinates on a shell are on opposite sides of the center." and "For a
nonempty `𝒜 ⊂ 𝒮_k` let `𝒜⁺` be the sites on `𝒮_{k+1}` adjacent to `𝒜`. Then `|𝒜⁺| ≥ |𝒜| + 1`. Indeed, the first step of each
of the rays … gives an injection. At a site of `𝒜` with maximal absolute second coordinate relative to `x₀`, take a step
increasing that absolute value. Its endpoint lies outside the image."

Clause map (paper clause; Lean form; difference and reason):

* The ray from `x`: `x + m·d(x)·e₁`, `m ∈ ℕ`, with `d(x) = +1` if `x₁ ≥ (x₀)₁` and `-1` otherwise ("away from `x₀`", "the positive
  direction at equality"); `e₁ = coordVec 0`. The orbital index is carried along and plays no role, so the claim is about sites.
  The truncation "to the edge of the central cube" is a restriction of the ray; the claim is stated for the whole ray.
* "These rays miss `𝖢`": for `x ∈ 𝒮_k` the point at step `m` lies on `𝒮_{k+m}` (so a ray from `∂⁺𝖢 = 𝒮_{l+1}` stays at `ℓ¹`
  distance `> l`, outside `𝖢`). Stated for every shell `k` (the hopping lemma uses the first step from every `𝒮_k`).
* "and are disjoint": rays from distinct sites of one shell do not meet.
* (used at the proof of Lemma 19.7) "`|𝒜⁺| ≥ |𝒜| + 1`" for nonempty `𝒜 ⊆ 𝒮_k`: `𝒜⁺` = the sites `y ∈ 𝒮_{k+1}` with `|y - x|₁ = 1`
  for some `x ∈ 𝒜`.
  Included as a conclusion: it is what the user needs, and the paper proves it from the rays.

Not vacuous: no hypotheses beyond the data.

Uses: Lemma 19.7 (`|𝒜⁺| ≥ |𝒜| + 1`), Lemma 19.6 (Step 3 : disjoint rays missing `𝖢`).

Words of the paper's proof: the two first coordinates on a shell at fixed other coordinates lie on opposite sides of the centre;
the step increasing the maximal absolute second coordinate is not in the image of the injection. -/
def Stmt : Prop :=
  ∀ x₀ : Site,
    let d : Site → ℤ := fun x => if x₀ 0 ≤ x 0 then 1 else -1
    let ray : Site → ℕ → Site := fun x m => x + ((m : ℤ) * d x) • coordVec 0
    (∀ (k : ℕ), ∀ x ∈ shellSet x₀ k, ∀ m : ℕ, ray x m ∈ shellSet x₀ (k + m)) ∧
    (∀ (k : ℕ), ∀ x ∈ shellSet x₀ k, ∀ y ∈ shellSet x₀ k, x ≠ y → ∀ m m' : ℕ, ray x m ≠ ray y m') ∧
    ∀ (k : ℕ) (𝒜 : Finset Site), 𝒜 ⊆ shellSet x₀ k → 𝒜.Nonempty →
      𝒜.card + 1 ≤ ((shellSet x₀ (k + 1)).filter fun y => ∃ x ∈ 𝒜, Site.norm1 (y - x) = 1).card

end QD.OutwardRaysClaim
