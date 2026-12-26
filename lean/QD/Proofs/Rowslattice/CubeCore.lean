module

public import QD.Proofs.Rowslattice.CubeEvents
public import QD.Proofs.Rowslattice.KappaB
public import QD.Lib.CubeInterior

/-!
# Proposition 18.2, piece (a): the set `T` of `CoreAt` and membership at one sample

proof of Proposition 18.2. The set of `CoreAt` is `goodSet` on the mesh `meshQ`:
* `meshQ_im_ne`, `measurableSet_goodSet_meshQ`: the spectral parameters of the mesh are off the real axis, so the set is
  measurable;
* `mem_goodSet_of`: `Good` (Proposition 15.1, a.s.), the comparison clause of Proposition 15.2 at the sites of `S` (`BoundaryOk`)
  and the
  observations at every datum for every calculus (`meshOk_of_events`) give membership;
* `sites_in_cube`: the sites of `siteBall ρ` lie in a cube of side `n` centred near `0`, at distance `≥ n/3` from its complement,
  once `ρ + n/3 + 2 ≤ n/2` (the hypothesis `hSb` of `meshOk_of_events`).
-/

@[expose] public section

namespace QD.Rowslattice

variable {M : ℕ}

/-- **The spectral parameters of the mesh are off the real axis.** -/
lemma meshQ_im_ne {r J ν₁ : ℝ} {Es : Finset ℝ} {S W : Finset Site} {Lf : List (R3 → ℝ)}
    {Dof : ℝ → Matrix (Fin 3) (Fin 3) ℝ} (hr : 1 ≤ r) (hJ : 1 ≤ J) (hν₁ : 0 < ν₁) :
    ∀ q ∈ meshQ r J ν₁ Es S W Lf Dof, q.z₂.im ≠ 0 ∧ q.z₁.im ≠ 0 := by
  intro q hq
  obtain ⟨E, -, e, he, hη, z₁, hz₁, z₂, hz₂, -, up₁, up₂, f, -, x, -, y, -, rfl⟩ := exists_of_mem_meshQ hq
  obtain ⟨-, -, him⟩ := meshList_pos hr hJ hν₁ he hη
  have k : ∀ (up : Bool) (z : ℂ), z.im = e.2.1 → (M13.signedParam up z).im ≠ 0 := fun up z hz => by
    rw [im_signedParam, hz]
    cases up
    · simpa using hη.ne'
    · simpa using hη.ne'
  exact ⟨k up₂ z₂ (him z₂ hz₂), k up₁ z₁ (him z₁ hz₁)⟩

/-- **The set `T` is measurable.** -/
lemma measurableSet_goodSet_meshQ {r J ν₁ s η₀ ε a b δ : ℝ} {Es : Finset ℝ} {S W S' : Finset Site}
    {Lf : List (R3 → ℝ)} {Dof : ℝ → Matrix (Fin 3) (Fin 3) ℝ} (hr : 1 ≤ r) (hJ : 1 ≤ J) (hν₁ : 0 < ν₁)
    (hη₀ : 0 < η₀) : MeasurableSet (goodSet M (meshQ r J ν₁ Es S W Lf Dof) s η₀ ε a b δ S') :=
  measurableSet_goodSet hη₀ (meshQ_im_ne hr hJ hν₁)

/-- **Membership in `T` at one sample.** -/
lemma mem_goodSet_of {h : Mat M} (g : QD.Lib.ResolventLimit.Good h) {Q : List MeshDatum} {s η₀ ε a b δ : ℝ}
    {S : Finset Site} (hη₀ : 0 < η₀) (hab : a ≤ b)
    (hbd : ∀ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, UnboundedSpectral.IsBorelCalculus (hamOp h).closure Φ →
      ∀ x ∈ S, ∀ E ∈ Set.Icc a b, ∀ y : Site, ∀ η : ℝ, 0 < η → η ≤ η₀ →
        matOpNorm (latticeResolventBlock Φ ((E : ℂ) + (η : ℂ) * Complex.I) x y -
          latticeResolventBlock Φ ((E : ℂ) + (η₀ : ℂ) * Complex.I) x y) ≤ δ)
    (hobs : ∀ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, UnboundedSpectral.IsBorelCalculus (hamOp h).closure Φ →
      ∀ q ∈ Q, MeshOk s η₀ ε q h) :
    h ∈ goodSet M Q s η₀ ε a b δ S := by
  obtain ⟨Φ, hΦ⟩ := g.exists_calculus
  exact ⟨g, hobs Φ hΦ, boundaryOk_of g hη₀ hab hbd⟩

/-- **The sites of the ball lie deep in the cube** (hypothesis `hSb` of `meshOk_of_events`, `R = n/3`). -/
lemma sites_in_cube {a₀ : Site} {n : ℕ} (hc : IsCubeCenteredNear 0 n (cube a₀ n)) {ρ : ℝ}
    (hρ : ρ + (n : ℝ) / 3 + 2 ≤ (n : ℝ) / 2) :
    ∀ x ∈ siteBall ρ, x ∈ cube a₀ n ∧ ∀ w : Site, w ∉ cube a₀ n → (n : ℝ) / 3 ≤ (supDist x w : ℝ) := by
  intro x hx
  exact QD.Lib.CubeInterior.mem_cube_and_le_supDist hc (by positivity) (by rw [mem_siteBall] at hx; linarith)

end QD.Rowslattice
