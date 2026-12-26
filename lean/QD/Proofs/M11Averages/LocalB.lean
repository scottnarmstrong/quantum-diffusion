module

public import QD.Proofs.M11Averages.Kernel

/-!
# Lemma 16.10: `B_J` and `𝒦` as local operators (§16.3)

At a sample with the facts of `EllipticClaim`: `B_J(ω)` has range `N` and `ℓ²` bound `4` (`‖B_J‖ ≤ 2`), and `g ↦ g - αB_J g`
has
range `N` and `ℓ²` bound `1 - 2α(1 - α)c` (`HasRange`, `HasL2Bound`).
-/

@[expose] public section

open MeasureTheory

namespace QD.M11Averages

open QD.Lib.StatLattice

variable {M : ℕ} {sol : UpperSolMap M} {E J : ℝ} {N : ℕ} {c ε : ℝ} {ω : Input M}

/-- The integrals of the squares of a finitely supported field are its finite square norm. -/
lemma sum_int_eq_ns {S : Finset Site} {p : EdgeScalarField Site} (hp : Supp S p) :
    ∑ a, ∫ x, p x a ^ 2 ∂(Measure.count : Measure Site) = ns S p := by
  rw [ns, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_of_supp (S := S) fun x hx => by rw [hp x hx a]; ring]
  exact Finset.sum_congr rfl fun x _ => sq _

lemma memLp_of_Supp {S : Finset Site} {p : EdgeScalarField Site} (hp : Supp S p) (a : Option (Fin 3)) :
    MemLp (fun x => p x a) 2 (Measure.count : Measure Site) :=
  memLp_of_supp fun x hx => hp x hx a

/-- **`B_J(ω)`: `ℓ²` bound `4`.** -/
lemma l2_blat (hω : SampleOK sol E J N c ε ω) : HasL2Bound (blat sol E J N ω) 4 := fun S g hg => by
  have hb : Supp (enl S N) (blat sol E J N ω g) := supp_blat hg
  have hgT : Supp (enl S N) g := fun x hx a => hg x (fun h => hx (self_subset_enl S N h)) a
  refine ⟨memLp_of_Supp hb, ?_⟩
  rw [sum_int_eq_ns hb, sum_int_eq_ns hgT]
  have h1 := ns_blat_le hω hg
  have h2 := hω.bdd (enl S N) g hgT
  rw [hω.expand _ g hgT] at h2
  linarith

/-- The step `g ↦ g - αB_J g`. -/
noncomputable def kstep (sol : UpperSolMap M) (E J : ℝ) (N : ℕ) (ω : Input M) (α : ℝ) (g : EdgeScalarField Site) :
    EdgeScalarField Site :=
  g - α • blat sol E J N ω g

lemma hasRange_kstep (α : ℝ) : HasRange (kstep sol E J N ω α) N := fun f g x h => by
  funext a
  simp only [kstep, Pi.sub_apply, Pi.smul_apply, congrFun (hasRange_blat f g x h) a,
    congrFun (h x (by simp [supDist])) a]

/-- **`g ↦ g - αB_J g`: `ℓ²` bound `1 - 2α(1 - α)c`.** -/
lemma l2_kstep (hω : SampleOK sol E J N c ε ω) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    HasL2Bound (kstep sol E J N ω α) (1 - 2 * α * (1 - α) * c) := fun S g hg => by
  have hgT : Supp (enl S N) g := fun x hx a => hg x (fun h => hx (self_subset_enl S N h)) a
  have hk : Supp (enl S N) (kstep sol E J N ω α g) := hgT.sub ((supp_blat hg).smul α)
  refine ⟨memLp_of_Supp hk, ?_⟩
  rw [sum_int_eq_ns hk, sum_int_eq_ns hgT]
  exact ns_kstep_le hω hα0 hα1 hg

end QD.M11Averages
