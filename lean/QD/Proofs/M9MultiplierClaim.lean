module

public import QD.Proofs.M9MultiplierClaim.Dyadic

/-!
# Proof of the claim `M9MultiplierClaim` (§14.13)

First conjunct, constant `C = 1`: Fourier inversion makes the multiplier an integral of diagonal unitary conjugations
(`compact_bound`). Second conjunct: a dyadic partition of unity reduces a profile agreeing with `u^{-k}` (`k ≥ 1`) at infinity to the
compactly supported case at the scales `2^{j+1} a`, with weights `2^{-(j+1)k}` of finite sum (`tail_bound`). The vanishing of `ψ` near
`0` is not needed for this argument.
-/

@[expose] public section

namespace QD.M9MultiplierClaim

/-- **Claim `M9MultiplierClaim`**. -/
theorem proof : QD.M9MultiplierClaim.Stmt :=
  ⟨⟨1, fun ψ hψ hc Λ a i Y _ => compact_bound ψ hψ hc Λ a i Y⟩,
    fun k hk ψ hψ _ hψ1 => tail_bound k hk ψ hψ hψ1⟩

end QD.M9MultiplierClaim
