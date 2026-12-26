module

public import QD.Lib.M11FailMeasurable.Forms
public import QD.Lib.M11CorrectorFields.Construct
public import QD.Lib.HomogStat
public import QD.Lib.InputShift

/-!
# Lemma 16.10: the corrector fields are measurable on (C3) inputs (§16.3)

"Independence by Lemma 16.4" needs the fields as measurable functions of the inputs. The upper solutions chosen by `sol`
are measurable along every measurable family of (C3) inputs (`QD.Lib.M11FailMeasurable.measurable_sol`: uniqueness, as in
Proposition 5.1 ). `SMeas c_* f`: `f` is measurable along every such family. It is closed under shifts (the
family stays in (C3)), finite combinations of shifts (`actHom`, the differences, `Φ_R(𝓛)`, `Υ_R(𝓛)`, `𝒫_R`), `B_J`
(`measurable_statFormB`, `measurable_finsum`), and contains `ϖ_J` (`measurable_auxMass`); hence all fields of the construction.
-/

@[expose] public section

open MeasureTheory

namespace QD.M11Averages

open QD.Lib.M11FailMeasurable QD.Lib.M11CorrectorFields QD.Lib.InputShift QD.Lib.HomogStat

variable {M : ℕ} {cstar : ℝ}

/-- `f` is measurable along every measurable family of (C3) inputs. -/
def SMeas (cstar : ℝ) (f : Input M → ℝ) : Prop :=
  ∀ (α : Type) [MeasurableSpace α] (ω : α → Input M), Measurable ω → (∀ a, ω a ∈ C3Set cstar) →
    Measurable fun a => f (ω a)

/-- Every component is `SMeas`. -/
def FMeas {κ : Type*} (cstar : ℝ) (F : Input M → κ → ℝ) : Prop :=
  ∀ c, SMeas cstar fun ω => F ω c

lemma shift_mem_C3Set {ω : Input M} (h : ω ∈ C3Set cstar) (z : Site) : inputShift z ω ∈ C3Set cstar := by
  refine ⟨fun x i => h.1 (x + z) i, fun x => ?_⟩
  have e : (inputShift z ω).1.degree x = ω.1.degree (x + z) := by
    simp only [Cond.degree, inputShift, translate]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show x - coordVec j + z = x + z - coordVec j by abel]
  rw [e]
  exact h.2 _

lemma SMeas.shift {f : Input M → ℝ} (hf : SMeas cstar f) (z : Site) : SMeas cstar fun ω => f (inputShift z ω) :=
  fun α _ ω hω hG => hf α (fun a => inputShift z (ω a)) ((measurable_inputShift z).comp hω) fun a => shift_mem_C3Set (hG a) z

lemma SMeas.add {f g : Input M → ℝ} (hf : SMeas cstar f) (hg : SMeas cstar g) : SMeas cstar (f + g) :=
  fun α _ ω hω hG => (hf α ω hω hG).add (hg α ω hω hG)

lemma SMeas.sub {f g : Input M → ℝ} (hf : SMeas cstar f) (hg : SMeas cstar g) : SMeas cstar (f - g) :=
  fun α _ ω hω hG => (hf α ω hω hG).sub (hg α ω hω hG)

lemma SMeas.mul {f g : Input M → ℝ} (hf : SMeas cstar f) (hg : SMeas cstar g) : SMeas cstar (f * g) :=
  fun α _ ω hω hG => (hf α ω hω hG).mul (hg α ω hω hG)

lemma sMeas_const (t : ℝ) : SMeas (M := M) cstar fun _ => t :=
  fun _ _ _ _ _ => measurable_const

lemma SMeas.const_mul {f : Input M → ℝ} (hf : SMeas cstar f) (t : ℝ) : SMeas cstar fun ω => t * f ω :=
  (sMeas_const t).mul hf

lemma sMeas_sum {ι : Type*} (s : Finset ι) {f : ι → Input M → ℝ} (hf : ∀ i ∈ s, SMeas cstar (f i)) :
    SMeas cstar fun ω => ∑ i ∈ s, f i ω :=
  fun α _ ω hω hG => Finset.measurable_sum _ fun i hi => hf i hi α ω hω hG

lemma SMeas.act {f : Input M → ℝ} (hf : SMeas cstar f) (a : Grp) :
    SMeas cstar (actHom inputShift_zero inputShift_inputShift a f) := by
  have e : actHom inputShift_zero inputShift_inputShift a f = fun ω => ∑ z ∈ a.coeff.support, a.coeff z * f (inputShift z ω) :=
    funext fun ω => actHom_apply inputShift_zero inputShift_inputShift a f ω
  rw [e]
  exact sMeas_sum _ fun z _ => (hf.shift z).const_mul _

lemma SMeas.grad {f : Input M → ℝ} (hf : SMeas cstar f) (i : Fin 3) :
    SMeas cstar fun ω => fieldGrad inputShift f ω i :=
  (hf.shift (coordVec i)).sub hf

lemma sMeas_div {v : Input M → Fin 3 → ℝ} (hv : FMeas cstar v) : SMeas cstar (fieldDiv inputShift v) := by
  change SMeas cstar fun ω => ∑ i : Fin 3, (v (inputShift (-coordVec i) ω) i - v ω i)
  exact sMeas_sum _ fun i _ => ((hv i).shift (-coordVec i)).sub (hv i)

lemma SMeas.ups {f : Input M → ℝ} (hf : SMeas cstar f) (R : ℕ) : SMeas cstar (upsilonROp inputShift R f) := by
  rw [upsilonROp_eq inputShift_zero inputShift_inputShift]
  exact hf.act _

lemma FMeas.projR {F : Input M → Option (Fin 3) → ℝ} (hF : FMeas cstar F) (R : ℕ) :
    FMeas cstar (projR inputShift R F) := by
  rintro (_ | i)
  · exact hF none
  · exact ((sMeas_div fun j => hF (some j)).ups R).grad i

section Kernel

variable {sol : UpperSolMap M} {E J : ℝ} (hM : 0 < M) (hcs : 0 ≤ cstar) (hs0 : 0 ≤ timeOf J) (hs1 : timeOf J ≤ 1)
  (hz : 0 < (auxParam E J).im) (hsol : IsUpperSolutionChoice (timeOf J) (auxParam E J) sol)

include hM hcs hs0 hs1 hz hsol in
lemma solMeas_of {α : Type} [MeasurableSpace α] {ω : α → Input M} (hω : Measurable ω) (hG : ∀ a, ω a ∈ C3Set cstar) :
    SolMeas sol J ω := fun Λ =>
  measurable_sol hM hω (fun a x j => hcs.trans ((hG a).1 x j)) (fun a x => (hG a).2 x) hs0 hs1 hz hsol Λ

include hM hcs hs0 hs1 hz hsol in
lemma FMeas.stat {F : Input M → Option (Fin 3) → ℝ} (hF : FMeas cstar F) :
    FMeas cstar (statApply sol E J F) := fun c α _ ω hω hG => by
  have hsm := solMeas_of hM hcs hs0 hs1 hz hsol hω hG
  unfold QD.statApply
  refine measurable_finsum fun y => Finset.measurable_sum _ fun b _ => ?_
  refine Measurable.mul ?_ ((hF b).shift y α ω hω hG)
  unfold statKernel
  exact measurable_statFormB hω hsm _ _

include hM hcs hs0 hs1 hz hsol in
lemma sMeas_auxMass (x : Site) : SMeas cstar fun ω => auxMass sol E J ω x := fun _ _ _ hω hG =>
  measurable_auxMass (solMeas_of hM hcs hs0 hs1 hz hsol hω hG) x

include hM hcs hs0 hs1 hz hsol in
lemma FMeas.kF {F : Input M → Option (Fin 3) → ℝ} (hF : FMeas cstar F) (α : ℝ) : FMeas cstar (kF sol E J α F) :=
  fun c => (hF c).sub ((hF.stat hM hcs hs0 hs1 hz hsol c).const_mul α)

lemma fMeas_constField (ξ : Fin 3 → ℝ) (t : ℝ) : FMeas (M := M) cstar (constField ξ t) := by
  rintro (_ | i)
  · exact sMeas_const t
  · exact sMeas_const (ξ i)

include hM hcs hs0 hs1 hz hsol in
lemma fMeas_iterF (α : ℝ) (R : ℕ) {e : Input M → Option (Fin 3) → ℝ} (he : FMeas cstar e) (k : ℕ) :
    FMeas cstar (iterF sol E J α R e k) := by
  induction k with
  | zero => exact he
  | succ k ih => exact fun c => (he c).add (((ih.kF hM hcs hs0 hs1 hz hsol α).projR R) c)

include hM hcs hs0 hs1 hz hsol in
/-- **The residuals `Y_i` are measurable on (C3) inputs.** -/
lemma fMeas_corrRes (α : ℝ) (R : ℕ) (a : Fin 3 → ℝ) (i : Fin 3) (k : ℕ) :
    FMeas cstar (corrRes sol E J α R a i k) := by
  have hpt : FMeas cstar (corrPt sol E J α R i k) := fMeas_iterF hM hcs hs0 hs1 hz hsol α R (fMeas_constField _ _) _
  have hB := hpt.stat hM hcs hs0 hs1 hz hsol (E := E)
  have hy : FMeas cstar (corrY' sol E J α R a i k) := fun j => (hB (some j)).sub (sMeas_const (a j))
  have hS : ∀ k' l, SMeas cstar fun ω => corrSig sol E J α R a i k ω k' l := fun k' l =>
    (((hy l).grad k').sub ((hy k').grad l)).ups R
  rintro (_ | j)
  · exact (hB none).sub (sMeas_const 0)
  · exact (hB (some j)).sub ((sMeas_const (a j)).add (sMeas_sum _ fun i' _ => ((hS i' j).shift _).sub (hS i' j)))

include hM hcs hs0 hs1 hz hsol in
/-- **The residual `Y_0` is measurable on (C3) inputs.** -/
lemma sMeas_corrRes0 (R : ℕ) (ρ : ℝ) : SMeas cstar (corrRes0 sol E J R ρ) := by
  have hg : SMeas cstar fun ω => auxMass sol E J ω 0 - ρ := (sMeas_auxMass hM hcs hs0 hs1 hz hsol 0).sub (sMeas_const ρ)
  have hS : FMeas cstar (corrSig0 sol E J R ρ) := fun i => (hg.ups R).grad i
  exact hg.sub (sMeas_div hS)

end Kernel

end QD.M11Averages
