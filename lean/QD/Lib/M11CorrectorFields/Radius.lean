module

public import QD.Lib.M11CorrectorFields.Agree
public import QD.Defs.M11.Fields

/-!
# Library: the input radius of the fields built from differences and polynomials in `𝓛` (§16.2, §16.6)

A translation by `z` increases the input radius by `|z|`, so the differences `∂`, `∂*` increase it by one, `𝓛` by two, a
polynomial of degree `d` in `𝓛` by `2d`, and `𝒫_R` (for `deg Φ_R ≤ 2R`) by `4R + 2`. Sums, multiples and functions of fields of
input radius `r` have input radius `r`.
-/

@[expose] public section

open Polynomial

namespace QD.Lib.M11CorrectorFields

variable {M : ℕ} {V W : Type*} {r s : ℝ}

lemma rad_mono {F : Input M → V} (h : HasInputRadius r F) (hr : r ≤ s) : HasInputRadius s F :=
  fun ω ω' hω => h ω ω' (InputsAgreeNear.mono hω hr)

lemma rad_comp {F : Input M → V} (h : HasInputRadius r F) (g : V → W) :
    HasInputRadius r fun ω => g (F ω) :=
  fun ω ω' hω => congrArg g (h ω ω' hω)

lemma hasInputRadius_const (v : V) : HasInputRadius r fun _ : Input M => v :=
  fun _ _ _ => rfl

lemma rad_add [Add V] {F G : Input M → V} (hF : HasInputRadius r F) (hG : HasInputRadius r G) :
    HasInputRadius r (F + G) :=
  fun ω ω' hω => by simp only [Pi.add_apply, hF ω ω' hω, hG ω ω' hω]

lemma rad_sub [Sub V] {F G : Input M → V} (hF : HasInputRadius r F) (hG : HasInputRadius r G) :
    HasInputRadius r (F - G) :=
  fun ω ω' hω => by simp only [Pi.sub_apply, hF ω ω' hω, hG ω ω' hω]

lemma rad_smul [SMul ℝ V] (t : ℝ) {F : Input M → V} (hF : HasInputRadius r F) :
    HasInputRadius r (t • F) :=
  fun ω ω' hω => by simp only [Pi.smul_apply, hF ω ω' hω]

lemma hasInputRadius_sum [AddCommMonoid V] {ι : Type*} (S : Finset ι) {F : ι → Input M → V}
    (hF : ∀ i ∈ S, HasInputRadius r (F i)) : HasInputRadius r (∑ i ∈ S, F i) := by
  intro ω ω' hω
  simp only [Finset.sum_apply]
  exact Finset.sum_congr rfl fun i hi => hF i hi ω ω' hω

lemma hasInputRadius_pi {κ : Type*} {F : Input M → κ → ℝ} : HasInputRadius r F ↔ ∀ k, HasInputRadius r fun ω => F ω k :=
  ⟨fun h k => rad_comp h fun v => v k, fun h ω ω' hω => funext fun k => h k ω ω' hω⟩

/-- A translation by `z` increases the input radius by `|z|`. -/
lemma rad_shift {F : Input M → V} (h : HasInputRadius r F) (z : Site) :
    HasInputRadius (r + Site.norm z) fun ω => F (inputShift z ω) :=
  fun _ _ hω => h _ _ (InputsAgreeNear.shift z hω)

lemma rad_coordVec {F : Input M → V} (h : HasInputRadius r F) (j : Fin 3) :
    HasInputRadius (r + 1) fun ω => F (inputShift (coordVec j) ω) := by
  have := rad_shift h (coordVec j)
  rwa [siteNorm_coordVec] at this

lemma rad_negCoordVec {F : Input M → V} (h : HasInputRadius r F) (j : Fin 3) :
    HasInputRadius (r + 1) fun ω => F (inputShift (-coordVec j) ω) := by
  have := rad_shift h (-coordVec j)
  rwa [siteNorm_neg, siteNorm_coordVec] at this

lemma hasInputRadius_fieldGrad {f : Input M → ℝ} (h : HasInputRadius r f) :
    HasInputRadius (r + 1) (fieldGrad inputShift f) := by
  refine hasInputRadius_pi.2 fun j => ?_
  change HasInputRadius (r + 1) fun ω => f (inputShift (coordVec j) ω) - f ω
  exact rad_sub (rad_coordVec h j) (rad_mono h (by linarith))

lemma hasInputRadius_fieldDiv {v : Input M → Fin 3 → ℝ} (h : HasInputRadius r v) :
    HasInputRadius (r + 1) (fieldDiv inputShift v) := by
  change HasInputRadius (r + 1) fun ω => ∑ i : Fin 3, (v (inputShift (-coordVec i) ω) i - v ω i)
  have e : (fun ω => ∑ i : Fin 3, (v (inputShift (-coordVec i) ω) i - v ω i)) =
      ∑ i : Fin 3, fun ω => v (inputShift (-coordVec i) ω) i - v ω i := by
    funext ω
    simp
  rw [e]
  exact hasInputRadius_sum _ fun i _ =>
    rad_sub (rad_comp (rad_negCoordVec h i) fun w => w i) (rad_mono (rad_comp h fun w => w i) (by linarith))

lemma hasInputRadius_fieldLap {f : Input M → ℝ} (h : HasInputRadius r f) :
    HasInputRadius (r + 2) (fieldLap inputShift f) := by
  have := hasInputRadius_fieldDiv (hasInputRadius_fieldGrad h)
  rwa [add_assoc, one_add_one_eq_two] at this

lemma hasInputRadius_fieldLap_pow (k : ℕ) {f : Input M → ℝ} (h : HasInputRadius r f) :
    HasInputRadius (r + 2 * k) ((fieldLap inputShift ^ k) f) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    refine rad_mono (hasInputRadius_fieldLap ih) (le_of_eq ?_)
    push_cast
    ring

/-- A polynomial of degree `d` in `𝓛` increases the input radius by `2d`. -/
lemma hasInputRadius_aeval (p : ℝ[X]) {f : Input M → ℝ} (h : HasInputRadius r f) :
    HasInputRadius (r + 2 * p.natDegree) (aeval (fieldLap inputShift) p f) := by
  rw [aeval_eq_sum_range, LinearMap.sum_apply]
  refine hasInputRadius_sum _ fun i hi => ?_
  rw [LinearMap.smul_apply]
  refine rad_smul _ (rad_mono (hasInputRadius_fieldLap_pow i h) ?_)
  have : (i : ℝ) ≤ p.natDegree := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  linarith

lemma natDegree_upsilonRPoly_le {R : ℕ} (hdeg : (phiRPoly R).natDegree ≤ 2 * R) : (upsilonRPoly R).natDegree ≤ 2 * R := by
  unfold upsilonRPoly
  rw [natDegree_divX_eq_natDegree_tsub_one]
  have h1 : (1 - phiRPoly R).natDegree ≤ 2 * R := (natDegree_sub_le _ _).trans (max_le (by simp) hdeg)
  omega

lemma hasInputRadius_upsilonROp {R : ℕ} (hdeg : (phiRPoly R).natDegree ≤ 2 * R) {f : Input M → ℝ}
    (h : HasInputRadius r f) : HasInputRadius (r + 4 * R) (upsilonROp inputShift R f) := by
  refine rad_mono (hasInputRadius_aeval (upsilonRPoly R) h) ?_
  have : ((upsilonRPoly R).natDegree : ℝ) ≤ 2 * R := by exact_mod_cast natDegree_upsilonRPoly_le hdeg
  linarith

/-- The edge part of a field. -/
def edgeOf (F : Input M → Option (Fin 3) → ℝ) : Input M → Fin 3 → ℝ :=
  fun ω j => F ω (some j)

lemma rad_edgeOf {F : Input M → Option (Fin 3) → ℝ} (h : HasInputRadius r F) : HasInputRadius r (edgeOf F) :=
  rad_comp h fun v j => v (some j)

/-- **`𝒫_R` increases the input radius by `4R + 2`.** -/
lemma hasInputRadius_projR {R : ℕ} (hdeg : (phiRPoly R).natDegree ≤ 2 * R) {F : Input M → Option (Fin 3) → ℝ}
    (h : HasInputRadius r F) : HasInputRadius (r + 4 * R + 2) (projR inputShift R F) := by
  have he : HasInputRadius (r + 1 + 4 * R + 1)
      (fieldGrad inputShift (upsilonROp inputShift R (fieldDiv inputShift (edgeOf F)))) :=
    hasInputRadius_fieldGrad (hasInputRadius_upsilonROp hdeg (hasInputRadius_fieldDiv (rad_edgeOf h)))
  refine hasInputRadius_pi.2 fun c => ?_
  rcases c with _ | i
  · exact rad_mono (rad_comp h fun v => v none) (by have : (0 : ℝ) ≤ R := Nat.cast_nonneg R; linarith)
  · exact rad_mono (rad_comp he fun v => v i) (by linarith)

end QD.Lib.M11CorrectorFields
