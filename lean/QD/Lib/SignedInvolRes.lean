module

public import QD.Lib.SignedInvol
public import QD.Lib.ResolventLimit
public import QD.Defs.Model.Examples
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Library: a signed involution of the coordinates acting on lattice matrices

§4.1 ("Let `Q` be a signed permutation matrix of the coordinates such that `x ↦ Qx` preserves
the law of `c`. It then preserves the law of `H`"). For a signed involution `Q` (`QD.Lib.SignedInvol.Invol`), the matrix
`(Q·h)_{(x,o),(y,o')} = h_{(Qx,o),(Qy,o')}`:
* is good (`QD.Lib.ResolventLimit.Good`) exactly when `h` is;
* has the resolvent entries `res z (x,o) (y,o') (Q·h) = res z (Qx,o) (Qy,o') h` (the truncations to boxes are conjugate by a
  permutation);
* has the same conditional law as `h` for constant conductances: `hamLaw M (constCond κ)` is invariant, since the walk matrix of
  constant conductances is invariant and the independent Gaussians are only reindexed.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace QD.Lib.SignedInvol.Invol

open QD.Lib.ResolventLimit QD.Lib.LatticeSelfAdjoint

variable (g : Invol) {M : ℕ}

/-- The action on orbitals `(x, o) ↦ (Qx, o)`. -/
def idx (a : Site × Fin M) : Site × Fin M :=
  (g.site a.1, a.2)

lemma idx_idx (a : Site × Fin M) : g.idx (g.idx a) = a := by
  simp [idx, g.site_site]

/-- The action on orbitals, as a bijection. -/
def idxEquiv (M : ℕ) : Site × Fin M ≃ Site × Fin M :=
  ⟨g.idx, g.idx, g.idx_idx, g.idx_idx⟩

/-- The action on matrices: `(Q·h)_{ab} = h_{Qa,Qb}`. -/
def matAct (h : Mat M) : Mat M :=
  fun a b => h (g.idx a) (g.idx b)

lemma matAct_matAct (h : Mat M) : g.matAct (g.matAct h) = h := by
  funext a b
  simp [matAct, g.idx_idx]

lemma measurable_matAct : Measurable (g.matAct (M := M)) := by
  unfold matAct
  fun_prop

lemma good_matAct {h : Mat M} (hg : ResolventLimit.Good h) : ResolventLimit.Good (g.matAct h) := by
  obtain ⟨n, hn⟩ := hg.growth
  refine ⟨fun a b => hg.herm _ _, fun a b hab => hg.star _ _ fun k => hab ?_, n, fun a b => ?_⟩
  · exact g.site_mem_starSites_iff.1 k
  · have k := hn (g.idx a) (g.idx b)
    simp only [idx, g.supDist_site] at k
    exact k

lemma good_matAct_iff {h : Mat M} : ResolventLimit.Good (g.matAct h) ↔ ResolventLimit.Good h := by
  refine ⟨fun k => ?_, g.good_matAct⟩
  have k' := g.good_matAct k
  rwa [g.matAct_matAct] at k'

lemma idx_mem_ball {k : ℕ} {a : Site × Fin M} : g.idx a ∈ ball M k ↔ a ∈ ball M k := by
  rw [mem_ball, mem_ball]
  simp only [idx, g.supDist_site]

/-- The action on the orbitals of a box. -/
def ballEquiv (M k : ℕ) : ball M k ≃ ball M k :=
  (g.idxEquiv M).subtypeEquiv fun _ => g.idx_mem_ball.symm

lemma trunc_matAct (h : Mat M) (k : ℕ) :
    trunc (g.matAct h) k = (trunc h k).submatrix (g.ballEquiv M k) (g.ballEquiv M k) := by
  ext a b
  rfl

lemma truncRes_matAct (z : ℂ) (a b : Site × Fin M) (k : ℕ) (h : Mat M) :
    truncRes z a b k (g.matAct h) = truncRes z (g.idx a) (g.idx b) k h := by
  classical
  by_cases hk : ResolventLimit.Good h ∧ g.idx a ∈ ball M k ∧ g.idx b ∈ ball M k
  · have hk' : ResolventLimit.Good (g.matAct h) ∧ a ∈ ball M k ∧ b ∈ ball M k :=
      ⟨g.good_matAct hk.1, g.idx_mem_ball.1 hk.2.1, g.idx_mem_ball.1 hk.2.2⟩
    rw [truncRes, truncRes, dite_eq_left hk, dite_eq_left hk', trunc_matAct]
    have e : (trunc h k).submatrix (g.ballEquiv M k) (g.ballEquiv M k) -
        z • (1 : Matrix (ball M k) (ball M k) ℂ) =
        (trunc h k - z • (1 : Matrix (ball M k) (ball M k) ℂ)).submatrix (g.ballEquiv M k) (g.ballEquiv M k) := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply,
        EmbeddingLike.apply_eq_iff_eq]
    rw [e, Matrix.inv_submatrix_equiv]
    rfl
  · have hk' : ¬ (ResolventLimit.Good (g.matAct h) ∧ a ∈ ball M k ∧ b ∈ ball M k) := fun k' =>
      hk ⟨g.good_matAct_iff.1 k'.1, g.idx_mem_ball.2 k'.2.1, g.idx_mem_ball.2 k'.2.2⟩
    rw [truncRes, truncRes, dite_eq_right hk, dite_eq_right hk']

/-- **The resolvent entries of `Q·h`** are those of `h` at the images: `G(Q·h)_{ab} = G(h)_{Qa,Qb}`. -/
lemma res_matAct (z : ℂ) (a b : Site × Fin M) (h : Mat M) :
    res z a b (g.matAct h) = res z (g.idx a) (g.idx b) h := by
  unfold res
  simp only [g.truncRes_matAct]

/-- The action on the index pairs of the Gaussian noise. -/
def pairIdx (p : (Site × Fin M) × (Site × Fin M)) : (Site × Fin M) × (Site × Fin M) :=
  (g.idx p.1, g.idx p.2)

lemma pairIdx_injective : Function.Injective (g.pairIdx (M := M)) := fun p q h => by
  have k := congrArg g.pairIdx h
  simpa [pairIdx, g.idx_idx] using k

lemma matAct_hamOfNoise (κ : ℝ) (w : (Site × Fin M) × (Site × Fin M) → ℝ) :
    g.matAct (hamOfNoise M (constCond κ) w) = hamOfNoise M (constCond κ) fun p => w (g.pairIdx p) := by
  funext a b
  simp only [matAct, hamOfNoise, entrySd, pairIdx, idx, g.walk_site]

/-- **The conditional law of constant conductances is invariant** under `h ↦ Q·h`. -/
lemma map_matAct_hamLaw (κ : ℝ) : (hamLaw M (constCond κ)).map g.matAct = hamLaw M (constCond κ) := by
  have hr : Measurable fun (w : (Site × Fin M) × (Site × Fin M) → ℝ) p => w (g.pairIdx p) := by
    fun_prop
  have e : g.matAct ∘ hamOfNoise M (constCond κ) =
      hamOfNoise M (constCond κ) ∘ fun (w : (Site × Fin M) × (Site × Fin M) → ℝ) p => w (g.pairIdx p) :=
    funext fun w => g.matAct_hamOfNoise κ w
  rw [hamLaw, Measure.map_map g.measurable_matAct (ModelExamples.measurable_hamOfNoise M _), e,
    ← Measure.map_map (ModelExamples.measurable_hamOfNoise M _) hr,
    Measure.map_infinitePi_infinitePi_of_inj g.pairIdx_injective]

end QD.Lib.SignedInvol.Invol
