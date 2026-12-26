module

public import QD.Defs.M5.Linear

/-!
# Lemma 9.11 (Deletion of orbitals): the exact statement
-/

@[expose] public section

open scoped Matrix

namespace QD.M5Deletion

/-- **Lemma 9.11**.

Setting (§9): `H'` Hermitian on a finite index set `ι` of coordinates, `Im z > 0`, `𝒴 = QD.matResolvent H' z`.

Clause map (paper clause; Lean form; difference and reason):

* "Suppose that at least `q` eigenvalues of the compression of `Im 𝒴` to a set `𝒜` of coordinates are greater than or equal to
  `λ`": `q ≤ QD.eigCountAtLeast (QD.compress (QD.matImPart 𝒴) 𝒜) λ` (the compression is Hermitian). `λ` is any real number,
  as in the paper.
* "Delete a set `𝓑` of coordinates from `H'` and denote the resolvent of the remaining matrix at `z` by `𝒴°`":
  `𝒴° = QD.deletedResolvent H' z 𝓑`, indexed by `𝓑ᶜ`.
* "Then the number of eigenvalues of the compression of `Im 𝒴°` to `𝒜 ∖ 𝓑` greater than or equal to `λ` is at least
  `q - |𝓑| - |𝒜 ∩ 𝓑|`": `𝒜 ∖ 𝓑` as a set of coordinates of `𝓑ᶜ` is `𝒜.subtype (· ∈ 𝓑ᶜ)`; the natural-number inequality
  `q ≤ count + |𝓑| + |𝒜 ∩ 𝓑|` is the paper's (no truncated subtraction).

Satisfiable and not vacuous: `H' = 0`, `z = i` (`Im 𝒴 = Id`), `λ ≤ 1`, any `𝒜, 𝓑`.

Uses: Proposition 9.2 (517: the necessary counts (9.30), (9.32)).

Words of the paper's proof: on the span of `q` eigenvectors impose `u|_𝓑 = 0` and `(𝒴u)|_𝓑 = 0` (`|𝒜 ∩ 𝓑| + |𝓑|`
conditions); `(H' - z)𝒴u = u` restricted gives `𝒴°u = 𝒴u`; the imaginary form is unchanged; min–max. -/
def Stmt : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ), H.IsHermitian → ∀ z : ℂ, 0 < z.im →
    ∀ (A B : Finset ι) (lam : ℝ) (q : ℕ), q ≤ eigCountAtLeast (compress (matImPart (matResolvent H z)) A) lam →
      q ≤ eigCountAtLeast (compress (matImPart (deletedResolvent H z B)) (A.subtype (· ∈ Bᶜ))) lam + B.card + (A ∩ B).card

end QD.M5Deletion
