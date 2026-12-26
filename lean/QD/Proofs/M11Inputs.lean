module

public import QD.Statements.M11.M11Inputs
public import QD.Statements.M2.M2HermitianLawClaim
public import QD.Proofs.M11Inputs.Law
public import QD.Proofs.M11Inputs.Indep

/-!
# Lemma 16.4 (Stationarity and independence) 

`QD.M11Inputs.proof`, from `ExistHamLaw`. `M2HermitianLawClaim` is not used: it gives the law of the cube matrices, whose site
variances differ from those of the lattice matrix at the faces.

* the law at time one: `QD.Proofs.M11Inputs.Noise` (the coordinates) and `Law`;
* translation invariance: (C1) and the reindexing of the independent Gaussians;
* independence: `QD.Proofs.M11Inputs.Indep`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace QD.M11Inputs

variable {M : ℕ}

lemma shift_shift_neg (z : Site) (ι : LatticeDirection M) :
    LatticeDirection.shift (-z) (LatticeDirection.shift z ι) = ι := by
  rcases ι with ⟨x, a⟩ | ⟨⟨⟨x, a, b⟩, h⟩, r⟩ | ⟨⟨x, j⟩, a, b, r⟩ <;> simp [LatticeDirection.shift]

/-- **Translation invariance** of the law of the inputs: (C1) for the conductances, and a reindexing of the motions. -/
lemma map_inputShift {μ : Measure Cond} [IsProbabilityMeasure μ] (hμ : IsStationary μ) (z : Site) :
    (inputLaw μ : Measure (Input M)).map (inputShift z) = inputLaw μ := by
  have hT : Measurable (translate z) := Measurable.of_eval fun x => measurable_pi_apply (x + z)
  have hinj : Function.Injective (LatticeDirection.shift (M := M) z) :=
    Function.LeftInverse.injective (g := LatticeDirection.shift (-z)) (shift_shift_neg z)
  have hr : Measurable fun (w : LatticeDirection M → ℝ) ι => w (LatticeDirection.shift z ι) :=
    Measurable.of_eval fun ι => measurable_pi_apply _
  have e : (inputShift z : Input M → Input M) = Prod.map (translate z) fun w ι => w (LatticeDirection.shift z ι) := rfl
  rw [inputLaw, e, ← Measure.map_prod_map _ _ hT hr, hμ z, Measure.map_infinitePi_infinitePi_of_inj hinj]

/-- **Independence** of the restrictions of the inputs to sets at distance greater than `R_dep`. -/
lemma iIndepFun_restr {μ : Measure Cond} [IsProbabilityMeasure μ] {Rdep K : ℕ} (hR : HasFiniteRange Rdep μ)
    {A : Fin K → Set Site} (hA : ∀ k k', k ≠ k' → ∀ x ∈ A k, ∀ y ∈ A k', (Rdep : ℝ) < Site.norm (x - y)) :
    iIndepFun (fun k (ω : Input M) => (condRestr (A k) ω.1, noiseRestr (A k) ω.2)) (inputLaw μ) :=
  iIndepFun_prod_pair (fun k => measurable_condRestr (A k)) (fun k => measurable_noiseRestr (A k))
    (iIndepFun_condRestr hR hA) (iIndepFun_noiseRestr hA)

theorem proof : QD.M2HermitianLawClaim.Stmt → QD.ExistHamLaw.Stmt → QD.M11Inputs.Stmt := by
  intro _ hEx μ cstar Rdep hμ M hM
  obtain ⟨hP, -, -, -, hstat, hrange, -⟩ := hμ
  refine ⟨fun Ω mΩ P ℱ W c hW hc hlaw =>
    ⟨isConditionalHamiltonian_latticeBM hEx hM hW hc hlaw, fun s hs => map_field_noise hW hc hlaw hs⟩,
    map_inputShift hstat, fun K A hA => ?_⟩
  intro dirIn restr
  have e : (fun k => restr (A k)) = fun k (ω : Input M) => (condRestr (A k) ω.1, noiseRestr (A k) ω.2) := by
    funext k ω
    refine Prod.ext rfl (funext fun ι => ?_)
    rcases ι with ⟨x, a⟩ | ⟨p, r⟩ | ⟨⟨x, j⟩, r⟩ <;> rfl
  rw [e]
  exact iIndepFun_restr hrange hA

end QD.M11Inputs
