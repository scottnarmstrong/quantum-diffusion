module

public import QD.Defs.M11.Inputs
public import QD.Statements.M1.Stability
public import QD.Lib.UpperMeasurable
public import QD.Lib.CoordSymmetry
public import QD.Lib.CubeBox

/-!
# Library: the time-one continuation clauses are measurable in the random field and the inputs

proof of Proposition 17.1 and (Proposition 17.1, Step 4): the clauses of Proposition 11.1 at `s = 1`,
`s_a = s_J`, read from the upper solutions at `s_J` and the resolvents at time one (`contClauses`). The averaging over the
random field (Fubini) needs the set of inputs where they hold to be null measurable.

For a measurable random walk and measurable inputs, on a measurable set of samples where the conductances satisfy (C3), the
upper solutions at `s_J` exist and are unique (Proposition 5.1), hence are measurable functions of the sample
(`QD.Lib.UpperMeasurable.measurable_upper`), and the clauses read them through measurable matrix operations
(`measurableSet_inter_contClauses`). For inputs of the law `μ ⊗ γ^⊗ ⊗ γ^⊗`, (C3) holds almost surely, so the set where the
clauses hold is null measurable (`nullMeasurableSet_contClauses`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexConjugate

namespace QD.Lib.ContMeasurable

open QD.Lib.PairIncrement QD.Lib.CoordSymmetry

variable {Λ : Finset Site} {M : ℕ}

/-- The clauses of `contClauses` for a given choice `ga` of trace fields. -/
def contBody (S : Matrix Λ Λ ℝ) (sJ : ℝ) (U : List ℂ) (b : ℝ) (H₀ H₁ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (ga : ℂ → Λ → ℂ) : Prop :=
  ∀ z₁ ∈ U, ∀ z₂ ∈ U,
    let G : ℂ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun z => (H₁ - z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹
    let Ga : ℂ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun z => shiftedResolvent H₀ S sJ z (ga z)
    let Xo := twoRes (Ga z₁) (Ga z₂)ᴴ
    let Xs := twoRes (Ga z₁) (Ga z₂)
    IsUnit (1 - ((1 - sJ : ℝ) : ℂ) • (Xo * cplx S)) ∧ IsUnit (1 - ((1 - sJ : ℝ) : ℂ) • (Xs * cplx S)) ∧
    ‖specGap z₁ (conj z₂)‖ * matOpNorm (twoRes (G z₁) (G z₂)ᴴ - continuation S (1 - sJ) Xo) ≤ b ∧
    z₁.im * matOpNorm (twoRes (G z₁) (G z₂) - continuation S (1 - sJ) Xs) ≤ b

/-- **The time-one continuation clauses** of Proposition 11.1 used by Proposition 17.1 (Step 4; with `s = 1`,
`s_a = s_J`): for the upper solutions `ga` at `s_J` and all `z₁, z₂ ∈ U`, the continuation inverses exist and
`|Δ|‖X_1(z₁, z̄₂) - 𝒴‖ ≤ b`, `η‖X_1(z₁, z₂) - 𝒴‖ ≤ b`, where `X_1` is built from `(H₁ - z)⁻¹`. -/
def contClauses (S : Matrix Λ Λ ℝ) (sJ : ℝ) (U : List ℂ) (b : ℝ) (H₀ H₁ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  ∀ ga : ℂ → Λ → ℂ, (∀ z ∈ U, IsUpperSolution H₀ S sJ z (ga z)) → contBody S sJ U b H₀ H₁ ga

lemma contBody_congr {S : Matrix Λ Λ ℝ} {sJ : ℝ} {U : List ℂ} {b : ℝ} {H₀ H₁ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {ga ga' : ℂ → Λ → ℂ} (h : ∀ z ∈ U, ga z = ga' z) :
    contBody S sJ U b H₀ H₁ ga ↔ contBody S sJ U b H₀ H₁ ga' := by
  unfold contBody
  refine forall₂_congr fun z₁ h₁ => forall₂_congr fun z₂ h₂ => ?_
  simp only [h z₁ h₁, h z₂ h₂]

lemma measurableSet_forall_mem {α : Type*} [MeasurableSpace α] {P : ℂ → α → Prop} (U : List ℂ)
    (h : ∀ z ∈ U, MeasurableSet {a | P z a}) : MeasurableSet {a | ∀ z ∈ U, P z a} := by
  induction U with
  | nil => simp
  | cons z U ih =>
    simp only [List.mem_cons, forall_eq_or_imp, Set.ofPred_and]
    exact (h z List.mem_cons_self).inter (ih fun z' hz' => h z' (List.mem_cons_of_mem z hz'))

section Meas

variable {α : Type*} [MeasurableSpace α]

lemma measM_cplx {S : α → Matrix Λ Λ ℝ} (hS : ∀ x y, Measurable fun a => S a x y) : MeasM fun a => cplx (S a) :=
  fun x y => Complex.continuous_ofReal.measurable.comp (hS x y)

lemma measM_shiftedResolvent' {S : α → Matrix Λ Λ ℝ} (hS : ∀ x y, Measurable fun a => S a x y)
    {H : α → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : MeasM H) (s : ℝ) (z : ℂ) {g : α → Λ → ℂ} (hg : Measurable g) :
    MeasM fun a => shiftedResolvent (H a) (S a) s z (g a) := by
  refine MeasM.inv ?_
  exact (hH.sub (measM_const _)).sub (MeasM.smul measurable_const (measM_orbDiag (measurable_mulVec (measM_cplx hS) hg)))

lemma measM_continuation {S : α → Matrix Λ Λ ℝ} (hS : ∀ x y, Measurable fun a => S a x y) (δ : ℝ)
    {X : α → Matrix Λ Λ ℂ} (hX : MeasM X) : MeasM fun a => continuation (S a) δ (X a) :=
  ((measM_const _).sub (MeasM.smul measurable_const (hX.mul (measM_cplx hS)))).inv.mul hX

/-- The clauses for measurable trace fields form a measurable set. -/
lemma measurableSet_contBody {S : α → Matrix Λ Λ ℝ} (hS : ∀ x y, Measurable fun a => S a x y) (sJ : ℝ) (U : List ℂ)
    (b : ℝ) {H₀ H₁ : α → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH₀ : MeasM H₀) (hH₁ : MeasM H₁) {ga : ℂ → α → Λ → ℂ}
    (hga : ∀ z ∈ U, Measurable (ga z)) :
    MeasurableSet {a | contBody (S a) sJ U b (H₀ a) (H₁ a) fun z => ga z a} := by
  refine measurableSet_forall_mem U fun z₁ h₁ => measurableSet_forall_mem U fun z₂ h₂ => ?_
  have hG : ∀ z : ℂ, MeasM fun a => (H₁ a - z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹ :=
    fun z => (hH₁.sub (measM_const _)).inv
  have hGa : ∀ z ∈ U, MeasM fun a => shiftedResolvent (H₀ a) (S a) sJ z (ga z a) :=
    fun z hz => measM_shiftedResolvent' hS hH₀ sJ z (hga z hz)
  have hXo := measM_twoRes (hGa z₁ h₁) (hGa z₂ h₂).conjTranspose
  have hXs := measM_twoRes (hGa z₁ h₁) (hGa z₂ h₂)
  have hU : ∀ {X : α → Matrix Λ Λ ℂ}, MeasM X →
      MeasurableSet {a | IsUnit (1 - ((1 - sJ : ℝ) : ℂ) • (X a * cplx (S a)))} := fun hX =>
    measurableSet_isUnit ((measM_const _).sub (MeasM.smul measurable_const (hX.mul (measM_cplx hS))))
  have hB : ∀ (k : ℝ) {Y X : α → Matrix Λ Λ ℂ}, MeasM Y → MeasM X →
      MeasurableSet {a | k * matOpNorm (Y a - continuation (S a) (1 - sJ) (X a)) ≤ b} := fun k Y X hY hX =>
    measurableSet_le (measurable_const.mul (measurable_matOpNorm (hY.sub (measM_continuation hS _ hX))))
      measurable_const
  simp only [Set.ofPred_and]
  exact (hU hXo).inter ((hU hXs).inter ((hB _ (measM_twoRes (hG z₁) (hG z₂).conjTranspose) hXo).inter
    (hB _ (measM_twoRes (hG z₁) (hG z₂)) hXs)))

/-- **The continuation clauses are measurable** on a measurable set of samples where the conductances satisfy (C3): there
the upper solutions at `s_J` exist, are unique (Proposition 5.1) and measurable. -/
theorem measurableSet_inter_contClauses (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar)
    (hc1 : cstar ≤ 1 / 12) (hbox : IsBox Λ) (hM : 0 < M) {c : α → Cond} (hc : Measurable c)
    {H₀ H₁ : α → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH₀ : MeasM H₀) (hH₁ : MeasM H₁)
    (hherm : ∀ a, (H₀ a).IsHermitian) {sJ : ℝ} (h0 : 0 ≤ sJ) (h1 : sJ ≤ 1) (U : List ℂ) (hU : ∀ z ∈ U, 0 < z.im)
    (b : ℝ) {G : Set α} (hG : MeasurableSet G)
    (hGc : ∀ a ∈ G, (∀ x j, cstar ≤ c a x j) ∧ ∀ x, (c a).degree x ≤ 1 / 2) :
    MeasurableSet {a | a ∈ G ∧ contClauses (walkMatrix (c a) Λ) sJ U b (H₀ a) (H₁ a)} := by
  have hstab' : ∀ a ∈ G, ∀ z : ℂ, 0 < z.im → ∃! g : Λ → ℂ, IsUpperSolution (H₀ a) (walkMatrix (c a) Λ) sJ z g :=
    fun a ha z hz => (hstab cstar hc0 hc1 Λ hbox (c a) (hGc a ha).1 (hGc a ha).2 M hM (H₀ a) (hherm a) sJ h0 h1).1 z hz
  -- the upper solutions on the samples of `G`
  let gs : ℂ → G → Λ → ℂ := fun z a =>
    Classical.epsilon fun g => IsUpperSolution (H₀ a) (walkMatrix (c a) Λ) sJ z g
  have hgs : ∀ z : ℂ, 0 < z.im → ∀ a : G, IsUpperSolution (H₀ a) (walkMatrix (c a) Λ) sJ z (gs z a) :=
    fun z hz a => Classical.epsilon_spec (hstab' a a.2 z hz).exists
  have huniq : ∀ z : ℂ, 0 < z.im → ∀ (a : G) g, IsUpperSolution (H₀ a) (walkMatrix (c a) Λ) sJ z g → g = gs z a :=
    fun z hz a g hg => (hstab' a a.2 z hz).unique hg (hgs z hz a)
  have hcG : Measurable fun a : G => c a := hc.comp measurable_subtype_coe
  have hSG : ∀ x y, Measurable fun a : G => walkMatrix (c a) Λ x y :=
    fun x y => QD.Lib.UpperMeasurable.measurable_walkMatrix hcG x y
  have hH₀G : MeasM fun a : G => H₀ a := fun p q => (hH₀ p q).comp measurable_subtype_coe
  have hH₁G : MeasM fun a : G => H₁ a := fun p q => (hH₁ p q).comp measurable_subtype_coe
  have hgm : ∀ z ∈ U, Measurable (gs z) := fun z hz =>
    QD.Lib.UpperMeasurable.measurable_upper hSG hH₀G (hgs z (hU z hz)) (huniq z (hU z hz))
  have hmeas := measurableSet_contBody hSG sJ U b hH₀G hH₁G hgm
  have e : {a | a ∈ G ∧ contClauses (walkMatrix (c a) Λ) sJ U b (H₀ a) (H₁ a)} =
      Subtype.val '' {a : G | contBody (walkMatrix (c a) Λ) sJ U b (H₀ a) (H₁ a) fun z => gs z a} := by
    ext a
    constructor
    · rintro ⟨ha, hcl⟩
      exact ⟨⟨a, ha⟩, hcl _ fun z hz => hgs z (hU z hz) ⟨a, ha⟩, rfl⟩
    · rintro ⟨a', hbody, rfl⟩
      refine ⟨a'.2, fun ga hga => ?_⟩
      exact (contBody_congr fun z hz => huniq z (hU z hz) a' (ga z) (hga z hz)).2 hbody
  rw [e]
  exact hG.subtype_image hmeas

end Meas

/-- The fields satisfying (C3) form a measurable set. -/
lemma measurableSet_elliptic (cstar : ℝ) :
    MeasurableSet {c : Cond | (∀ x j, cstar ≤ c x j) ∧ ∀ x, c.degree x ≤ 1 / 2} := by
  have hcoord : ∀ (x : Site) (j : Fin 3), Measurable fun c : Cond => c x j :=
    fun x j => (measurable_pi_apply j).comp (measurable_pi_apply x)
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine (MeasurableSet.iInter fun x => MeasurableSet.iInter fun j =>
    measurableSet_le measurable_const (hcoord x j)).inter (MeasurableSet.iInter fun x => ?_)
  exact measurableSet_le (Finset.measurable_sum _ fun j _ => (hcoord x j).add (hcoord _ j)) measurable_const

/-- **The continuation clauses are null measurable** for the inputs `(c, w₁, w₂)` with `H₀ = cubeInputOf c w₁ Λ s_J` and
`H₁ = H₀ + cubeInputOf c w₂ Λ (1 - s_J)`, under a law `μ ⊗ ν` with `μ` satisfying (C3). -/
theorem nullMeasurableSet_contClauses (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar)
    (hc1 : cstar ≤ 1 / 12) {μ : Measure Cond} (hμ : IsElliptic cstar μ) (hM : 0 < M) {n : ℕ} (hn : 1 ≤ n)
    (hΛ : IsCubeOfSide Λ n) {ν : Measure ((LatticeDirection M → ℝ) × (LatticeDirection M → ℝ))} [SFinite ν]
    {sJ : ℝ} (h0 : 0 ≤ sJ) (h1 : sJ ≤ 1) (U : List ℂ) (hU : ∀ z ∈ U, 0 < z.im) (b : ℝ) :
    NullMeasurableSet {ω : Cond × ((LatticeDirection M → ℝ) × (LatticeDirection M → ℝ)) |
      contClauses (walkMatrix ω.1 Λ) sJ U b (cubeInputOf ω.1 ω.2.1 Λ sJ)
        (cubeInputOf ω.1 ω.2.1 Λ sJ + cubeInputOf ω.1 ω.2.2 Λ (1 - sJ))} (μ.prod ν) := by
  set G : Set (Cond × ((LatticeDirection M → ℝ) × (LatticeDirection M → ℝ))) :=
    Prod.fst ⁻¹' {c : Cond | (∀ x j, cstar ≤ c x j) ∧ ∀ x, c.degree x ≤ 1 / 2} with hGdef
  have hG : MeasurableSet G := measurable_fst (measurableSet_elliptic cstar)
  have hc : Measurable fun ω : Cond × ((LatticeDirection M → ℝ) × (LatticeDirection M → ℝ)) => ω.1 := measurable_fst
  have hw₁ : Measurable fun ω : Cond × ((LatticeDirection M → ℝ) × (LatticeDirection M → ℝ)) => ω.2.1 :=
    measurable_fst.comp measurable_snd
  have hw₂ : Measurable fun ω : Cond × ((LatticeDirection M → ℝ) × (LatticeDirection M → ℝ)) => ω.2.2 :=
    measurable_snd.comp measurable_snd
  have hmeas := measurableSet_inter_contClauses hstab hc0 hc1 (QD.Lib.CubeBox.isBox_of_isCubeOfSide hΛ hn) hM hc
    (QD.Lib.UpperMeasurable.measM_cubeInput hc hw₁ sJ)
    ((QD.Lib.UpperMeasurable.measM_cubeInput hc hw₁ sJ).add (QD.Lib.UpperMeasurable.measM_cubeInput hc hw₂ (1 - sJ)))
    (fun ω => QD.Lib.UpperMeasurable.isHermitian_cubeInput ω.1 ω.2.1 sJ) h0 h1 U hU b hG (fun ω hω => hω)
  have hae : ∀ᵐ ω ∂(μ.prod ν), ω ∈ G := by
    have h := Measure.ae_smul_measure hμ (ν Set.univ)
    rw [← Measure.map_fst_prod] at h
    exact ae_of_ae_map measurable_fst.aemeasurable h
  refine hmeas.nullMeasurableSet.congr ?_
  filter_upwards [hae] with ω hω
  simp only [eq_iff_iff]
  exact and_iff_right hω

end QD.Lib.ContMeasurable
