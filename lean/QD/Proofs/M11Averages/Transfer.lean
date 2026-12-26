module

public import QD.Proofs.M11Averages.LocalOps
public import QD.Proofs.M11Averages.LocalB
public import QD.Lib.M11CorrectorFields.Construct

/-!
# Lemma 16.10: the corrector fields along the orbit of one sample

"A stationary field evaluated at `x` is a function of the inputs translated by `x`" (§16.1). Along the orbit `x ↦ τ_x ω` of
a sample with the facts of `EllipticClaim`, the operators of the construction act as the lattice operators of `LocalOps` and
`LocalB` on the lattice fields `lat F ω = (x ↦ F(τ_x ω))`: `B_J` by its rows (`statApply_shift`), `𝒦`, `𝒫_R`, the potential,
`Φ_R(𝓛)`, `Σ_0`, `Σ_i` and the edge part of `Y_i`.
-/

@[expose] public section

open MeasureTheory

namespace QD.M11Averages

open QD.Lib.M11CorrectorFields QD.Lib.StatLattice QD.Lib.StatField QD.Lib.InputShift

variable {M : ℕ} {sol : UpperSolMap M} {E J : ℝ} {N : ℕ} {c ε : ℝ} {ω : Input M}

/-- The lattice field `x ↦ F(τ_x ω)`. -/
def lat {κ : Type*} (F : Input M → κ → ℝ) (ω : Input M) : Site → κ → ℝ :=
  fun x a => F (inputShift x ω) a

/-- **`B_J` along the orbit is applied by its rows.** -/
lemma statApply_shift (hω : SampleOK sol E J N c ε ω)
    (hcov : ∀ z x a y b, statKernel sol E J (inputShift z ω) x a y b = statKernel sol E J ω (x + z) a (y + z) b)
    (F : Input M → Option (Fin 3) → ℝ) (x : Site) (a : Option (Fin 3)) :
    statApply sol E J F (inputShift x ω) a = blat sol E J N ω (lat F ω) x a := by
  set g : Site → ℝ := fun y => ∑ b, statKernel sol E J ω x a y b * F (inputShift y ω) b with hg
  have e : (fun y => ∑ b, statKernel sol E J (inputShift x ω) 0 a y b * F (inputShift y (inputShift x ω)) b) =
      fun y => g (Equiv.addRight x y) := by
    funext y
    simp only [hg, Equiv.coe_addRight, hcov, zero_add, shift_shift, add_comm x y]
  unfold statApply
  rw [e, finsum_comp_equiv (Equiv.addRight x)]
  refine finsum_eq_sum_of_support_subset _ fun y hy => ?_
  rw [Finset.mem_coe, mem_nbhd]
  by_contra hfar
  refine hy (Finset.sum_eq_zero fun b _ => ?_)
  rw [hω.range x a y b (not_le.1 hfar), zero_mul]

lemma lat_sum_act (a : Fin 3 → Grp) (G : Fin 3 → Input M → ℝ) (ω : Input M) :
    (fun y => (∑ j, actHom inputShift_zero inputShift_inputShift (a j) (G j)) (inputShift y ω)) =
      ∑ j, actL (a j) (fun y => G j (inputShift y ω)) := by
  funext y
  simp only [Finset.sum_apply, lat_actHom]

lemma lat_kF (hω : SampleOK sol E J N c ε ω)
    (hcov : ∀ z x a y b, statKernel sol E J (inputShift z ω) x a y b = statKernel sol E J ω (x + z) a (y + z) b)
    (α : ℝ) (F : Input M → Option (Fin 3) → ℝ) : lat (kF sol E J α F) ω = kstep sol E J N ω α (lat F ω) := by
  funext x a
  simp only [lat, kF, kstep, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, statApply_shift hω hcov]

lemma lat_projR (R : ℕ) (F : Input M → Option (Fin 3) → ℝ) : lat (projR inputShift R F) ω = opProj R (lat F ω) := by
  funext x a
  rcases a with _ | j
  · rfl
  · simp only [lat, opProj, projE]
    rw [projR_some inputShift_zero inputShift_inputShift, lat_actHom, lat_sum_act]

lemma lat_iterF (hω : SampleOK sol E J N c ε ω)
    (hcov : ∀ z x a y b, statKernel sol E J (inputShift z ω) x a y b = statKernel sol E J ω (x + z) a (y + z) b)
    (α : ℝ) (R : ℕ) (e : Input M → Option (Fin 3) → ℝ) (k : ℕ) :
    lat (iterF sol E J α R e (k + 1)) ω = lat e ω + opProj R (kstep sol E J N ω α (lat (iterF sol E J α R e k) ω)) := by
  rw [← lat_kF hω hcov, ← lat_projR]
  rfl

lemma lat_potential (R : ℕ) (F : Input M → Option (Fin 3) → ℝ) :
    (fun x (_ : Unit) => potential R F (inputShift x ω)) = opPot R (lat F ω) := by
  funext x u
  simp only [potential, opPot]
  rw [upsilonROp_eq inputShift_zero inputShift_inputShift, fieldDiv_eq inputShift_zero inputShift_inputShift,
    lat_actHom, lat_sum_act]
  rfl

lemma lat_phiROp (R : ℕ) (g : Input M → ℝ) :
    (fun x (_ : Unit) => phiROp inputShift R g (inputShift x ω)) = opPhi R (fun x _ => g (inputShift x ω)) := by
  funext x u
  rw [phiROp_eq inputShift_zero inputShift_inputShift, lat_actHom]
  rfl

lemma lat_massField (R : ℕ) (g : Input M → ℝ) :
    lat (massField R g) ω = opGrad R (fun x _ => g (inputShift x ω)) := by
  funext x i
  simp only [lat, massField, opGrad]
  rw [fieldGrad_eq inputShift_zero inputShift_inputShift, upsilonROp_eq inputShift_zero inputShift_inputShift,
    ← Module.End.mul_apply, ← map_mul, lat_actHom]

lemma lat_fluxTensor (R : ℕ) (y : Input M → Fin 3 → ℝ) :
    (fun x (kl : Fin 3 × Fin 3) => fluxTensor R y (inputShift x ω) kl.1 kl.2) = opFlux R (lat y ω) := by
  funext x kl
  simp only [fluxTensor, opFlux]
  rw [upsilonROp_eq inputShift_zero inputShift_inputShift, lat_actHom]
  have e : (fun z => (fun ω' => fieldGrad inputShift (fun ω'' => y ω'' kl.2) ω' kl.1 -
      fieldGrad inputShift (fun ω'' => y ω'' kl.1) ω' kl.2) (inputShift z ω)) =
      actL (dF kl.1) (fun z => y (inputShift z ω) kl.2) - actL (dF kl.2) (fun z => y (inputShift z ω) kl.1) := by
    funext z
    simp only [Pi.sub_apply]
    rw [fieldGrad_eq inputShift_zero inputShift_inputShift, fieldGrad_eq inputShift_zero inputShift_inputShift,
      lat_actHom, lat_actHom]
  rw [e, map_sub, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]
  rfl

lemma lat_corrRes_some {R : ℕ} (h0R : (phiRPoly R).eval 0 = 1) (α : ℝ) (a : Fin 3 → ℝ) (i : Fin 3) (k : ℕ)
    (x : Site) (j : Fin 3) :
    corrRes sol E J α R a i k (inputShift x ω) (some j) = opRes R (lat (corrY' sol E J α R a i k) ω) x j := by
  rw [corrRes_some sol E J α a i k h0R, phiROp_eq inputShift_zero inputShift_inputShift, lat_actHom,
    fieldGrad_eq inputShift_zero inputShift_inputShift, upsilonROp_eq inputShift_zero inputShift_inputShift,
    fieldDiv_eq inputShift_zero inputShift_inputShift, ← Module.End.mul_apply, ← map_mul, lat_actHom, lat_sum_act]
  rfl

end QD.M11Averages
