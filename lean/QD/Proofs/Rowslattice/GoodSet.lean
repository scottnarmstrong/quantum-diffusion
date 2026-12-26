module

public import QD.Lib.ResolventLimit
public import QD.Lib.BranchRegularity.Branch
public import QD.Lib.MeasurableFrame

/-!
# Proposition 18.2, piece (c): the measurable set of matrices

Source: (Step 1: the events on finite meshes). The quantities of the lattice resolvent are read as
measurable functions of the matrix through `QD.Lib.ResolventLimit.res`. The set `goodSet` collects:
* `Good h` (essential self-adjointness, so a calculus exists and its resolvent entries are `res`);
* the observation at finitely many mesh data `q`: `‖r⁻² [G(z₂) g G(z₁)]_{xy} - κ_q [Im G]_{xy}(E_q + iη₀)‖ ≤ ε`, with the multiplier
  `g` supported in a finite set of sites, so the block is a finite sum of products of resolvent entries;
* the boundary comparison (15.2) at the rational points of `[a, b] × (0, η₀]`: `‖G_{xy}(E + iη) - G_{xy}(E + iη₀)‖ ≤ δ` for
  the sites of a finite set; continuity in the spectral parameter (`QD.Lib.ResolventLipschitz`) extends it to all points.
Everything is a countable intersection of measurable conditions, so `goodSet` is measurable.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix

namespace QD.Rowslattice

open QD.Lib.ResolventLimit

variable {M : ℕ}

/-- The block `G_{xy}(z)` of the lattice resolvent, as a function of the matrix. -/
noncomputable def resBlk (z : ℂ) (x y : Site) (h : Mat M) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun o o' => res z (x, o) (y, o') h

/-- The block `(G_{xy}(z) - G_{yx}(z)^*)/(2i)`, as a function of the matrix. -/
noncomputable def imBlk (z : ℂ) (x y : Site) (h : Mat M) : Matrix (Fin M) (Fin M) ℂ :=
  (2 * Complex.I)⁻¹ • (resBlk z x y h - (resBlk z y x h)ᴴ)

/-- The block `[G(z₂) g G(z₁)]_{xy}` for a multiplier `g` at the sites of the finite set `W`, as a function of the matrix. -/
noncomputable def prodBlk (z₂ z₁ : ℂ) (W : Finset Site) (g : Site → ℂ) (x y : Site) (h : Mat M) :
    Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun o o' => ∑ w ∈ W, ∑ o'' : Fin M, res z₂ (x, o) (w, o'') h * g w * res z₁ (w, o'') (y, o') h

/-- A mesh datum of the observation: the two spectral parameters, the mesh energy, the multiplier and its finite support, the two
sites and the coefficient `κ = Ψ_f(x/r)`. -/
structure MeshDatum where
  z₂ : ℂ
  z₁ : ℂ
  E : ℝ
  W : Finset Site
  g : Site → ℂ
  x : Site
  y : Site
  κ : ℂ

/-- The observation at a mesh datum: `‖s [G(z₂) g G(z₁)]_{xy} - κ [Im G]_{xy}(E + iη₀)‖ ≤ ε` (`s = r⁻²`). -/
def MeshOk (s η₀ ε : ℝ) (q : MeshDatum) (h : Mat M) : Prop :=
  matOpNorm ((s : ℂ) • prodBlk q.z₂ q.z₁ q.W q.g q.x q.y h -
    q.κ • imBlk ((q.E : ℂ) + (η₀ : ℂ) * Complex.I) q.x q.y h) ≤ ε

/-- The boundary comparison at the rational points `E = a + t(b - a)`, `η = sη₀`, `t ∈ [0, 1]`, `s ∈ (0, 1]`. -/
def BoundaryOk (a b η₀ δ : ℝ) (S : Finset Site) (h : Mat M) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ t u : ℚ, 0 ≤ t → t ≤ 1 → 0 < u → u ≤ 1 →
    matOpNorm (resBlk (((a + t * (b - a) : ℝ) : ℂ) + ((u * η₀ : ℝ) : ℂ) * Complex.I) x y h -
      resBlk (((a + t * (b - a) : ℝ) : ℂ) + (η₀ : ℂ) * Complex.I) x y h) ≤ δ

/-- **The set of matrices** of piece (c). -/
def goodSet (M : ℕ) (Q : List MeshDatum) (s η₀ ε a b δ : ℝ) (S : Finset Site) : Set (Mat M) :=
  {h | QD.Lib.ResolventLimit.Good h ∧ (∀ q ∈ Q, MeshOk s η₀ ε q h) ∧ BoundaryOk a b η₀ δ S h}

lemma measurable_matSub {F G : Mat M → Matrix (Fin M) (Fin M) ℂ} (hF : Measurable F) (hG : Measurable G) :
    Measurable fun h => F h - G h :=
  measurable_pi_iff.2 fun o => measurable_pi_iff.2 fun o' =>
    (QD.Lib.MeasurableFrame.measurable_entry hF o o').sub (QD.Lib.MeasurableFrame.measurable_entry hG o o')

lemma measurable_matSmul {F : Mat M → Matrix (Fin M) (Fin M) ℂ} (hF : Measurable F) (c : ℂ) :
    Measurable fun h => c • F h :=
  measurable_pi_iff.2 fun o => measurable_pi_iff.2 fun o' =>
    (QD.Lib.MeasurableFrame.measurable_entry hF o o').const_mul c

lemma measurable_resBlk {z : ℂ} (hz : z.im ≠ 0) (x y : Site) : Measurable (resBlk (M := M) z x y) :=
  measurable_pi_iff.2 fun _ => measurable_pi_iff.2 fun _ => measurable_res hz _ _

lemma measurable_imBlk {z : ℂ} (hz : z.im ≠ 0) (x y : Site) : Measurable (imBlk (M := M) z x y) := by
  have h2 : Measurable fun h : Mat M => (resBlk z y x h)ᴴ :=
    measurable_pi_iff.2 fun o => measurable_pi_iff.2 fun o' =>
      Complex.continuous_conj.measurable.comp (QD.Lib.MeasurableFrame.measurable_entry (measurable_resBlk hz y x) o' o)
  exact measurable_matSmul (measurable_matSub (measurable_resBlk hz x y) h2) _

lemma measurable_prodBlk {z₂ z₁ : ℂ} (hz₂ : z₂.im ≠ 0) (hz₁ : z₁.im ≠ 0) (W : Finset Site) (g : Site → ℂ)
    (x y : Site) : Measurable (prodBlk (M := M) z₂ z₁ W g x y) :=
  measurable_pi_iff.2 fun _ => measurable_pi_iff.2 fun _ =>
    Finset.measurable_sum _ fun _ _ => Finset.measurable_sum _ fun _ _ =>
      ((measurable_res hz₂ _ _).mul_const _).mul (measurable_res hz₁ _ _)

lemma measurable_matOpNorm_of {F : Mat M → Matrix (Fin M) (Fin M) ℂ} (hF : Measurable F) :
    Measurable fun h => matOpNorm (F h) :=
  QD.Lib.BranchRegularity.continuous_matOpNorm.measurable.comp hF

/-- **`goodSet` is measurable**, when the spectral parameters of the mesh are off the real axis and `η₀ > 0`. -/
lemma measurableSet_goodSet {Q : List MeshDatum} {s η₀ ε a b δ : ℝ} {S : Finset Site} (hη₀ : 0 < η₀)
    (hQ : ∀ q ∈ Q, q.z₂.im ≠ 0 ∧ q.z₁.im ≠ 0) : MeasurableSet (goodSet M Q s η₀ ε a b δ S) := by
  have hz : ∀ (E η : ℝ), 0 < η → ((E : ℂ) + (η : ℂ) * Complex.I).im ≠ 0 := fun E η hη => by
    simpa using hη.ne'
  have e : goodSet M Q s η₀ ε a b δ S = {h | QD.Lib.ResolventLimit.Good h} ∩ (⋂ q ∈ Q, {h | MeshOk s η₀ ε q h}) ∩
      ⋂ x ∈ S, ⋂ y ∈ S, ⋂ t : ℚ, ⋂ u : ℚ, ⋂ (_ : 0 ≤ t ∧ t ≤ 1 ∧ 0 < u ∧ u ≤ 1),
        {h : Mat M | matOpNorm (resBlk (((a + t * (b - a) : ℝ) : ℂ) + ((u * η₀ : ℝ) : ℂ) * Complex.I) x y h -
          resBlk (((a + t * (b - a) : ℝ) : ℂ) + (η₀ : ℂ) * Complex.I) x y h) ≤ δ} := by
    ext h
    simp only [goodSet, BoundaryOk, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, and_imp]
    exact and_assoc.symm
  rw [e]
  refine (measurableSet_good.inter (Set.Finite.measurableSet_biInter Q.finite_toSet fun q hq => ?_)).inter
    (Set.Finite.measurableSet_biInter S.finite_toSet fun x _ =>
      Set.Finite.measurableSet_biInter S.finite_toSet fun y _ =>
      MeasurableSet.iInter fun t => MeasurableSet.iInter fun u => MeasurableSet.iInter fun hu => ?_)
  · obtain ⟨h₂, h₁⟩ := hQ q hq
    exact measurableSet_le (measurable_matOpNorm_of (measurable_matSub
      (measurable_matSmul (measurable_prodBlk h₂ h₁ _ _ _ _) _)
      (measurable_matSmul (measurable_imBlk (hz _ _ hη₀) _ _) _))) measurable_const
  · have hu0 : (0 : ℝ) < (u : ℝ) * η₀ := mul_pos (by exact_mod_cast hu.2.2.1) hη₀
    exact measurableSet_le (measurable_matOpNorm_of (measurable_matSub (measurable_resBlk (hz _ _ hu0) _ _)
      (measurable_resBlk (hz _ _ hη₀) _ _))) measurable_const

end QD.Rowslattice
