module

public import QD.Defs.Setting.Inputs

/-!
# Library: (G2) is monotone in the bound

Definition 3.1 (clause (G2)). Moved unchanged from the work of
`M9InductionstepClaim` (`QD.Proofs.M9InductionstepClaim.Good`), for Lemma 14.18.
-/

@[expose] public section

namespace QD.Lib.RegularG2Mono

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- (G2) is monotone in the bound. -/
lemma regularG2_mono {S : Matrix Λ Λ ℝ} {Cemp J E a a' : ℝ} {H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : Λ → ℂ}
    (h : RegularG2 S Cemp J E a H' g) (ha : a ≤ a') : RegularG2 S Cemp J E a' H' g := fun Q hQ hb =>
  let ⟨h1, h2, h3⟩ := h Q hQ hb
  ⟨h1.trans ha, h2.trans ha, h3.trans ha⟩

end QD.Lib.RegularG2Mono
