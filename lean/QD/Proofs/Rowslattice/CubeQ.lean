module

public import QD.Proofs.Rowslattice.GoodSet
public import QD.Proofs.Rowslattice.CubeLists
public import QD.Defs.M13.Solution

/-!
# Proposition 18.2, piece (a): the deterministic mesh `Q` of observations (Step 1)

proof of Proposition 18.2. The finite list of mesh data at which `goodSet` asks for `MeshOk`: for every mesh energy
`E ∈ Es`, every entry `e` of `meshList r J ν₁ E` with positive height, every `z₁, z₂ ∈ e.2.2`, both signs `up₁, up₂`, every test
`f ∈ Lf`, every `x, y ∈ S`, the datum `⟨z₂^±, z₁^±, E, W, f_r, x, y, κ⟩` with `κ = Ψ_{D(E)}(z₁^±, z₂^±, f, x/r)` for a prescribed
choice of matrices `Dof`. The signed parameters, the multiplier and `κ` are those of `meshOk_of_inputs`.
-/

@[expose] public section

namespace QD.Rowslattice

/-- The datum observed at a mesh energy `E`, a pair `z₁, z₂`, signs, a test `f` and sites `x, y`. -/
noncomputable def meshDatumOf (r : ℝ) (W : Finset Site) (Dof : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (E : ℝ) (z₁ z₂ : ℂ)
    (up₁ up₂ : Bool) (f : R3 → ℝ) (x y : Site) : MeshDatum :=
  ⟨M13.signedParam up₂ z₂, M13.signedParam up₁ z₁, E, W, fun w => (((sampleScaled r f w : ℝ)) : ℂ), x, y,
    rowSolutionPair (Dof E) r (M13.signedParam up₁ z₁) (M13.signedParam up₂ z₂) f (r⁻¹ • Site.toE x)⟩

/-- **The mesh `Q`**. -/
noncomputable def meshQ (r J ν₁ : ℝ) (Es : Finset ℝ) (S W : Finset Site) (Lf : List (R3 → ℝ))
    (Dof : ℝ → Matrix (Fin 3) (Fin 3) ℝ) : List MeshDatum :=
  open Classical in
  Es.toList.flatMap fun E => (meshList r J ν₁ E).flatMap fun e =>
    if 0 < e.2.1 then
      e.2.2.flatMap fun z₁ => e.2.2.flatMap fun z₂ =>
        if r ^ 2 * (|z₁.re - E| + |z₂.re - E|) ≤ 2 * J ^ ν₁ then
          [true, false].flatMap fun up₁ => [true, false].flatMap fun up₂ =>
            Lf.flatMap fun f => S.toList.flatMap fun x => S.toList.map fun y => meshDatumOf r W Dof E z₁ z₂ up₁ up₂ f x y
        else []
    else []

/-- **Every observation of the mesh** is listed. -/
lemma mem_meshQ {r J ν₁ : ℝ} {Es : Finset ℝ} {S W : Finset Site} {Lf : List (R3 → ℝ)}
    {Dof : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {E : ℝ} (hE : E ∈ Es) {e : ℝ × ℝ × List ℂ} (he : e ∈ meshList r J ν₁ E)
    (hη : 0 < e.2.1) {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ e.2.2) (hz₂ : z₂ ∈ e.2.2)
    (hre : r ^ 2 * (|z₁.re - E| + |z₂.re - E|) ≤ 2 * J ^ ν₁) (up₁ up₂ : Bool) {f : R3 → ℝ} (hf : f ∈ Lf)
    {x y : Site} (hx : x ∈ S) (hy : y ∈ S) :
    meshDatumOf r W Dof E z₁ z₂ up₁ up₂ f x y ∈ meshQ r J ν₁ Es S W Lf Dof := by
  classical
  simp only [meshQ, List.mem_flatMap, Finset.mem_toList]
  refine ⟨E, hE, e, he, ?_⟩
  rw [ite_eq_left hη]
  simp only [List.mem_flatMap]
  refine ⟨z₁, hz₁, z₂, hz₂, ?_⟩
  rw [ite_eq_left hre]
  simp only [List.mem_flatMap, List.mem_map, Finset.mem_toList]
  exact ⟨up₁, by cases up₁ <;> simp, up₂, by cases up₂ <;> simp, f, hf, x, hx, y, hy, rfl⟩

/-- **The observations of the mesh** are exactly these data. -/
lemma exists_of_mem_meshQ {r J ν₁ : ℝ} {Es : Finset ℝ} {S W : Finset Site} {Lf : List (R3 → ℝ)}
    {Dof : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {q : MeshDatum} (hq : q ∈ meshQ r J ν₁ Es S W Lf Dof) :
    ∃ E ∈ Es, ∃ e ∈ meshList r J ν₁ E, 0 < e.2.1 ∧ ∃ z₁ ∈ e.2.2, ∃ z₂ ∈ e.2.2,
      r ^ 2 * (|z₁.re - E| + |z₂.re - E|) ≤ 2 * J ^ ν₁ ∧ ∃ up₁ up₂ : Bool, ∃ f ∈ Lf,
      ∃ x ∈ S, ∃ y ∈ S, q = meshDatumOf r W Dof E z₁ z₂ up₁ up₂ f x y := by
  classical
  simp only [meshQ, List.mem_flatMap, Finset.mem_toList] at hq
  obtain ⟨E, hE, e, he, hq⟩ := hq
  by_cases hη : 0 < e.2.1
  · rw [ite_eq_left hη] at hq
    simp only [List.mem_flatMap] at hq
    obtain ⟨z₁, hz₁, z₂, hz₂, hq⟩ := hq
    by_cases hre : r ^ 2 * (|z₁.re - E| + |z₂.re - E|) ≤ 2 * J ^ ν₁
    · rw [ite_eq_left hre] at hq
      simp only [List.mem_flatMap, List.mem_map, Finset.mem_toList] at hq
      obtain ⟨up₁, -, up₂, -, f, hf, x, hx, y, hy, rfl⟩ := hq
      exact ⟨E, hE, e, he, hη, z₁, hz₁, z₂, hz₂, hre, up₁, up₂, f, hf, x, hx, y, hy, rfl⟩
    · rw [ite_eq_right hre] at hq
      simp at hq
  · rw [ite_eq_right hη] at hq
    simp at hq

end QD.Rowslattice
