module

public import QD.Lib.M11CorrectorFields.StatOps
public import QD.Lib.M11CorrectorFields.Kernel
public import QD.Lib.M11CorrectorFields.Radius

/-!
# Library: the corrector fields of Lemma 16.9 on every sample

The pointwise objects of the construction: the constant field `(ξ, 0)` (`constField`), the truncated iteration
`p̃_{k+1} = (e_i, 0) + 𝒫_R 𝒦 p̃_k` (`iterF`), the flux tensors `Σ = Υ_R(𝓛)(∂_{i'}y_{i''} - ∂_{i''}y_{i'})` (`fluxTensor`) and
`Σ_0 = ∂Υ_R(𝓛)g` (`massField`), with the identities (16.29) `∂*·Σ = (1 - Φ_R(𝓛))y - (𝒫_Ry)_e`
(`tensorDiv_fluxTensor`) and `∂*Σ_0 = (1 - Φ_R(𝓛))g` (`fieldDiv_massField`), on every sample.
-/

@[expose] public section

open MeasureTheory Polynomial QD.Lib.InputShift

namespace QD.Lib.M11CorrectorFields

variable {M : ℕ}

/-- The constant field `(ξ, s)`. -/
def constField (ξ : Fin 3 → ℝ) (s : ℝ) : Input M → Option (Fin 3) → ℝ := fun _ c =>
  match c with
  | some i => ξ i
  | none => s

/-- `𝒦F = F - αB_JF`. -/
noncomputable def kF (sol : UpperSolMap M) (E J α : ℝ) (F : Input M → Option (Fin 3) → ℝ) : Input M → Option (Fin 3) → ℝ :=
  F - α • statApply sol E J F

/-- The truncated iteration `p̃_0 = e`, `p̃_{k+1} = e + 𝒫_R𝒦p̃_k`. -/
noncomputable def iterF (sol : UpperSolMap M) (E J α : ℝ) (R : ℕ) (e : Input M → Option (Fin 3) → ℝ) :
    ℕ → Input M → Option (Fin 3) → ℝ
  | 0 => e
  | k + 1 => e + projR inputShift R (kF sol E J α (iterF sol E J α R e k))

/-- The edge components of a field. -/
def edgeF (F : Input M → Option (Fin 3) → ℝ) : Input M → Fin 3 → ℝ := fun ω j => F ω (some j)

/-- The potential `Υ_R(𝓛)∂*F_e`. -/
noncomputable def potential (R : ℕ) (F : Input M → Option (Fin 3) → ℝ) : Input M → ℝ :=
  upsilonROp inputShift R (fieldDiv inputShift (edgeF F))

/-- The flux tensor `Σ_{kl} = Υ_R(𝓛)(∂_k y_l - ∂_l y_k)`. -/
noncomputable def fluxTensor (R : ℕ) (y : Input M → Fin 3 → ℝ) : Input M → Fin 3 → Fin 3 → ℝ := fun ω k l =>
  upsilonROp inputShift R
    (fun ω' => fieldGrad inputShift (fun ω'' => y ω'' l) ω' k - fieldGrad inputShift (fun ω'' => y ω'' k) ω' l) ω

lemma fluxTensor_antisymm (R : ℕ) (y : Input M → Fin 3 → ℝ) (ω : Input M) (k l : Fin 3) :
    fluxTensor R y ω k l = -fluxTensor R y ω l k := by
  simp only [fluxTensor]
  rw [← Pi.neg_apply, ← map_neg]
  have e : (fun ω' => fieldGrad inputShift (fun ω'' => y ω'' l) ω' k - fieldGrad inputShift (fun ω'' => y ω'' k) ω' l) =
      -fun ω' => fieldGrad inputShift (fun ω'' => y ω'' k) ω' l - fieldGrad inputShift (fun ω'' => y ω'' l) ω' k := by
    funext ω'
    simp only [Pi.neg_apply]
    ring
  rw [e]

/-- The mass field `Σ_0 = ∂Υ_R(𝓛)g`. -/
noncomputable def massField (R : ℕ) (g : Input M → ℝ) : Input M → Fin 3 → ℝ :=
  fieldGrad inputShift (upsilonROp inputShift R g)

lemma actI_mul (a b : Grp) (f : Input M → ℝ) : actI M (a * b) f = actI M a (actI M b f) := by
  rw [map_mul, Module.End.mul_apply]

/-- `∂*Σ_0 = (1 - Φ_R(𝓛))g`. -/
lemma fieldDiv_massField {R : ℕ} (h0R : (phiRPoly R).eval 0 = 1) (g : Input M → ℝ) :
    fieldDiv inputShift (massField R g) = g - phiROp inputShift R g := by
  have e : fieldDiv inputShift (massField R g) = fieldLap inputShift (upsilonROp inputShift R g) := rfl
  rw [e, fieldLap_eq inputShift_zero inputShift_inputShift, upsilonROp_eq inputShift_zero inputShift_inputShift,
    phiROp_eq inputShift_zero inputShift_inputShift, ← actI_mul, mul_comm, kUps_mul_lap h0R, map_sub, map_one]
  rfl

/-- **(16.29)**: `∂*·Σ = (1 - Φ_R(𝓛))y - ∂Υ_R(𝓛)∂*y`, on every sample. -/
lemma tensorDiv_fluxTensor {R : ℕ} (h0R : (phiRPoly R).eval 0 = 1) (y : Input M → Fin 3 → ℝ) (ω : Input M) (l : Fin 3) :
    tensorDiv inputShift (fluxTensor R y) ω l =
      y ω l - phiROp inputShift R (fun ω' => y ω' l) ω -
        fieldGrad inputShift (upsilonROp inputShift R (fieldDiv inputShift y)) ω l := by
  set Y : Fin 3 → Input M → ℝ := fun j ω' => y ω' j with hY
  have hS : ∀ k, (fun ω' => fluxTensor R y ω' k l) =
      actI M (kUps R * dF k) (Y l) - actI M (kUps R * dF l) (Y k) := fun k => by
    have e : (fun ω' => fieldGrad inputShift (fun ω'' => y ω'' l) ω' k - fieldGrad inputShift (fun ω'' => y ω'' k) ω' l) =
        actI M (dF k) (Y l) - actI M (dF l) (Y k) := by
      funext ω''
      rw [Pi.sub_apply, fieldGrad_eq inputShift_zero inputShift_inputShift,
        fieldGrad_eq inputShift_zero inputShift_inputShift]
    funext ω'
    simp only [fluxTensor]
    rw [e, upsilonROp_eq inputShift_zero inputShift_inputShift R, map_sub, actI_mul, actI_mul]
  have hT : tensorDiv inputShift (fluxTensor R y) ω l = ∑ k, actI M (dB k) (fun ω' => fluxTensor R y ω' k l) ω := by
    simp only [tensorDiv]
    exact Finset.sum_congr rfl fun k _ => (actHom_dB inputShift_zero inputShift_inputShift k _ ω).symm
  have hD : fieldDiv inputShift y = ∑ j, actI M (dB j) (Y j) := fieldDiv_eq inputShift_zero inputShift_inputShift y
  rw [hT, hD, fieldGrad_eq inputShift_zero inputShift_inputShift, upsilonROp_eq inputShift_zero inputShift_inputShift R, phiROp_eq inputShift_zero inputShift_inputShift R]
  simp only [hS, map_sub, ← actI_mul, Pi.sub_apply, Finset.sum_sub_distrib]
  have e1 : ∑ k, actI M (dB k * (kUps R * dF k)) (Y l) ω = actI M (kUps R * lap) (Y l) ω := by
    rw [lap, Finset.mul_sum, map_sum, LinearMap.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_left_comm]
  have e2 : ∑ k, actI M (dB k * (kUps R * dF l)) (Y k) ω = actI M (dF l * kUps R) (∑ j, actI M (dB j) (Y j)) ω := by
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← actI_mul]
    ring_nf
  rw [e1, e2, kUps_mul_lap h0R, map_sub, map_one]
  rfl

/-! ### The fields of Lemma 16.9 -/

section Fields

variable (sol : UpperSolMap M) (E J α : ℝ) (R : ℕ) (a : Fin 3 → ℝ) (i : Fin 3) (k : ℕ)

/-- `(e_i, 0)`. -/
def unitField : Input M → Option (Fin 3) → ℝ := constField (Pi.single i 1) 0

/-- `𝒦p̃_{k}`, whose potential and scalar part give `p̃_{k+1}`. -/
noncomputable def corrG : Input M → Option (Fin 3) → ℝ := kF sol E J α (iterF sol E J α R (unitField i) k)

/-- The potential `v = Υ_R(𝓛)∂*(𝒦p̃_k)_e`. -/
noncomputable def corrV : Input M → ℝ := potential R (corrG sol E J α R i k)

/-- The scalar part `w = (𝒦p̃_k)_s`. -/
noncomputable def corrW : Input M → ℝ := fun ω => corrG sol E J α R i k ω none

/-- `p̃ = p̃_{k+1} = (e_i + ∂v, w)`. -/
noncomputable def corrPt : Input M → Option (Fin 3) → ℝ := iterF sol E J α R (unitField i) (k + 1)

/-- `y = (B_Jp̃)_e - a`. -/
noncomputable def corrY' : Input M → Fin 3 → ℝ := fun ω j => statApply sol E J (corrPt sol E J α R i k) ω (some j) - a j

/-- `Σ_i`. -/
noncomputable def corrSig : Input M → Fin 3 → Fin 3 → ℝ := fluxTensor R (corrY' sol E J α R a i k)

/-- The residual `Y_i = B_Jp̃ - (a + ∂*·Σ_i, 0)`. -/
noncomputable def corrRes : Input M → Option (Fin 3) → ℝ := fun ω c =>
  statApply sol E J (corrPt sol E J α R i k) ω c -
    match c with
    | some j => a j + tensorDiv inputShift (corrSig sol E J α R a i k) ω j
    | none => 0

/-- `Σ_0 = ∂Υ_R(𝓛)(ϖ_J - ρ)`. -/
noncomputable def corrSig0 (ρ : ℝ) : Input M → Fin 3 → ℝ := massField R fun ω => auxMass sol E J ω 0 - ρ

/-- `Y_0 = ϖ_J - ρ - ∂*Σ_0`. -/
noncomputable def corrRes0 (ρ : ℝ) : Input M → ℝ := fun ω =>
  auxMass sol E J ω 0 - ρ - fieldDiv inputShift (corrSig0 sol E J R ρ) ω

lemma corrPt_some (ω : Input M) (j : Fin 3) :
    corrPt sol E J α R i k ω (some j) = (Pi.single i 1 : Fin 3 → ℝ) j + fieldGrad inputShift (corrV sol E J α R i k) ω j :=
  rfl

lemma corrPt_none (ω : Input M) : corrPt sol E J α R i k ω none = corrW sol E J α R i k ω := by
  change (0 : ℝ) + corrG sol E J α R i k ω none = _
  rw [zero_add]
  rfl

/-- **The residual identity** (16.26) for `Y_i`. -/
lemma statApply_corrPt (ω : Input M) (c : Option (Fin 3)) :
    statApply sol E J (corrPt sol E J α R i k) ω c =
      (match c with
        | some j => a j + tensorDiv inputShift (corrSig sol E J α R a i k) ω j
        | none => 0) + corrRes sol E J α R a i k ω c := by
  rcases c with _ | j <;> simp only [corrRes] <;> ring

/-- **The residual identity** (16.26) for `Y_0`. -/
lemma auxMass_sub (ρ : ℝ) (ω : Input M) :
    auxMass sol E J ω 0 - ρ = fieldDiv inputShift (corrSig0 sol E J R ρ) ω + corrRes0 sol E J R ρ ω := by
  rw [corrRes0]
  ring

/-- The edge components of `Y_i`: `Φ_R(𝓛)y + (𝒫_Ry)_e`. -/
lemma corrRes_some {R : ℕ} (h0R : (phiRPoly R).eval 0 = 1) (ω : Input M) (j : Fin 3) :
    corrRes sol E J α R a i k ω (some j) =
      phiROp inputShift R (fun ω' => corrY' sol E J α R a i k ω' j) ω +
        fieldGrad inputShift (upsilonROp inputShift R (fieldDiv inputShift (corrY' sol E J α R a i k))) ω j := by
  change statApply sol E J (corrPt sol E J α R i k) ω (some j) - (a j + tensorDiv inputShift (corrSig sol E J α R a i k) ω j) = _
  rw [corrSig, tensorDiv_fluxTensor h0R]
  simp only [corrY']
  ring

/-- `Y_0 = Φ_R(𝓛)(ϖ_J - ρ)`. -/
lemma corrRes0_eq {R : ℕ} (h0R : (phiRPoly R).eval 0 = 1) (ρ : ℝ) :
    corrRes0 sol E J R ρ = phiROp inputShift R (fun ω => auxMass sol E J ω 0 - ρ) := by
  funext ω
  rw [corrRes0, corrSig0, fieldDiv_massField h0R]
  simp only [Pi.sub_apply]
  ring

end Fields

/-! ### Input radii -/

section Radii

variable {sol : UpperSolMap M} {E J : ℝ} (α : ℝ) (R : ℕ) (hJ : 18 ≤ J) (hsol : SolLocal sol)
  (hdeg : (phiRPoly R).natDegree ≤ 2 * R)

/-- The growth of the input radius in one step of the iteration. -/
noncomputable def step (J : ℝ) (R : ℕ) : ℝ := 2 * rowRange J + 4 * R + 4

lemma step_nonneg : 0 ≤ step J R := by
  have : (0 : ℝ) ≤ rowRange J := Nat.cast_nonneg _
  rw [step]
  positivity

lemma rad_constField (ξ : Fin 3 → ℝ) (s r : ℝ) : HasInputRadius r (constField (M := M) ξ s) :=
  fun _ _ _ => rfl

include hJ hsol in
lemma rad_kF {r : ℝ} (hr : 0 ≤ r) {F : Input M → Option (Fin 3) → ℝ} (hF : HasInputRadius r F) :
    HasInputRadius (r + 2 * rowRange J) (kF sol E J α F) := by
  have h0 : (0 : ℝ) ≤ rowRange J := Nat.cast_nonneg _
  exact rad_sub (rad_mono hF (by linarith)) (rad_smul α (hasInputRadius_statApply hJ hsol hr hF))

include hJ hsol hdeg in
lemma rad_iterF (e : Input M → Option (Fin 3) → ℝ) (he : ∀ r, HasInputRadius r e) (k : ℕ) :
    HasInputRadius (k * step J R) (iterF sol E J α R e k) := by
  induction k with
  | zero => exact he _
  | succ k ih =>
    have hs := step_nonneg (J := J) (R := R)
    have h1 := hasInputRadius_projR hdeg (rad_kF (E := E) α hJ hsol (by positivity) ih)
    refine rad_add (he _) (rad_mono h1 ?_)
    rw [step]
    push_cast
    nlinarith

end Radii

end QD.Lib.M11CorrectorFields
