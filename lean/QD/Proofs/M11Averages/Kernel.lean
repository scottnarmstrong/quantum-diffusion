module

public import QD.Proofs.M11Averages.Range
public import QD.Lib.StatLattice
public import QD.Lib.SupDist
public import Mathlib.Algebra.QuadraticDiscriminant

/-!
# Lemma 16.10: `B_J` and `𝒦` on lattice fields at one sample (§16.3)

At a sample with the facts of `EllipticClaim` (`QD.Lib.StatLattice.SampleOK`, range `N`), `B_J(ω)` acts on lattice fields by
its
rows (`blat`); the stationary `B_J F` along the orbit of `ω` is `blat` of the lattice field of `F` (`statApply_shift`). On
finitely supported fields: `‖B_J g‖² ≤ 2⟨g, B_J g⟩` (the Cauchy–Schwarz inequality for the form) and hence
`‖g - αB_J g‖² ≤ (1 - α(1 - α)c_*)‖g‖²` for `0 ≤ α ≤ 1` ("`‖𝒦‖ ≤ q`", with a constant `< 1` in place of `q`).
-/

@[expose] public section

open MeasureTheory

namespace QD.M11Averages

open QD.Lib.StatLattice QD.Lib.StatField

variable {M : ℕ} {sol : UpperSolMap M} {E J : ℝ} {N : ℕ} {c ε : ℝ} {ω : Input M}

/-- `B_J(ω)` on lattice fields, by its rows of range `N`. -/
noncomputable def blat (sol : UpperSolMap M) (E J : ℝ) (N : ℕ) (ω : Input M) (g : EdgeScalarField Site) :
    EdgeScalarField Site :=
  fun x a => ∑ y ∈ nbhd N x, ∑ b, statKernel sol E J ω x a y b * g y b

lemma hasRange_blat : HasRange (blat sol E J N ω) N := fun f g x h => by
  funext a
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [h y (mem_nbhd.1 hy)]

lemma supp_blat {S : Finset Site} {g : EdgeScalarField Site} (hg : Supp S g) :
    Supp (enl S N) (blat sol E J N ω g) := fun x hx a => by
  refine Finset.sum_eq_zero fun y hy => Finset.sum_eq_zero fun b _ => ?_
  have hyS : y ∉ S := fun h => hx (mem_enl.2 ⟨y, h, by rw [QD.Lib.SupDist.supDist_comm]; exact mem_nbhd.1 hy⟩)
  rw [hg y hyS b, mul_zero]

/-- The row of `B_J g` over a finite set containing the support of `g`. -/
lemma blat_eq_sum (hω : SampleOK sol E J N c ε ω) {S T : Finset Site} (hST : S ⊆ T) {g : EdgeScalarField Site}
    (hg : Supp S g) (x : Site) (a : Option (Fin 3)) :
    blat sol E J N ω g x a = ∑ y ∈ T, ∑ b, statKernel sol E J ω x a y b * g y b := by
  have h1 : ∑ y ∈ nbhd N x, ∑ b, statKernel sol E J ω x a y b * g y b =
      ∑ y ∈ nbhd N x ∩ T, ∑ b, statKernel sol E J ω x a y b * g y b := by
    refine (Finset.sum_subset Finset.inter_subset_left fun y hy hyT => ?_).symm
    have hyS : y ∉ S := fun h => hyT (Finset.mem_inter.2 ⟨hy, hST h⟩)
    exact Finset.sum_eq_zero fun b _ => by rw [hg y hyS b, mul_zero]
  have h2 : ∑ y ∈ T, ∑ b, statKernel sol E J ω x a y b * g y b =
      ∑ y ∈ nbhd N x ∩ T, ∑ b, statKernel sol E J ω x a y b * g y b := by
    refine (Finset.sum_subset Finset.inter_subset_right fun y hy hyN => ?_).symm
    have hfar : N < supDist x y := by
      by_contra h
      exact hyN (Finset.mem_inter.2 ⟨mem_nbhd.2 (not_lt.1 h), hy⟩)
    exact Finset.sum_eq_zero fun b _ => by rw [hω.range x a y b hfar, zero_mul]
  rw [blat, h1, h2]

lemma kform_eq_sum (hω : SampleOK sol E J N c ε ω) {S T : Finset Site} (hST : S ⊆ T) {g : EdgeScalarField Site}
    (hg : Supp S g) (p : EdgeScalarField Site) :
    kform sol E J ω T p g = ∑ x ∈ T, ∑ a, p x a * blat sol E J N ω g x a := by
  unfold kform idx
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => ?_
  rw [blat_eq_sum hω hST hg x a, Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

/-- The Cauchy–Schwarz inequality for the kernel form. -/
lemma kform_sq_le (hω : SampleOK sol E J N c ε ω) {T : Finset Site} {u v : EdgeScalarField Site} (hu : Supp T u)
    (hv : Supp T v) :
    kform sol E J ω T u v ^ 2 ≤ kform sol E J ω T u u * kform sol E J ω T v v := by
  have hpos : ∀ s : ℝ, 0 ≤ kform sol E J ω T v v * (s * s) + 2 * kform sol E J ω T u v * s +
      kform sol E J ω T u u := fun s => by
    have h := hω.coer T (u + s • v) (hu.add (hv.smul s))
    rw [hω.expand T _ (hu.add (hv.smul s)), kform_add_left, kform_add_right, kform_add_right, kform_smul_left,
      kform_smul_right, kform_smul_left, kform_smul_right, kform_comm hω.symm v u] at h
    have := mul_nonneg hω.cnn (ns_nonneg (S := T) (u + s • v))
    nlinarith
  have h := discrim_le_zero hpos
  unfold discrim at h
  nlinarith

/-- **`‖B_J g‖² ≤ 2⟨g, B_J g⟩`** for finitely supported `g`. -/
lemma ns_blat_le (hω : SampleOK sol E J N c ε ω) {S : Finset Site} {g : EdgeScalarField Site} (hg : Supp S g) :
    ns (enl S N) (blat sol E J N ω g) ≤ 2 * kform sol E J ω (enl S N) g g := by
  set T := enl S N
  have hST : S ⊆ T := self_subset_enl S N
  have hgT : Supp T g := fun x hx a => hg x (fun h => hx (hST h)) a
  have hb : Supp T (blat sol E J N ω g) := supp_blat hg
  have e1 : ns T (blat sol E J N ω g) = kform sol E J ω T (blat sol E J N ω g) g := by
    rw [kform_eq_sum hω hST hg, ns]
  have hcs := kform_sq_le hω hgT hb
  rw [kform_comm hω.symm g (blat sol E J N ω g), ← e1] at hcs
  have hbb : kform sol E J ω T (blat sol E J N ω g) (blat sol E J N ω g) ≤ 2 * ns T (blat sol E J N ω g) := by
    rw [← hω.expand T _ hb]
    exact hω.bdd T _ hb
  have hgg : 0 ≤ kform sol E J ω T g g := by
    rw [← hω.expand T _ hgT]
    exact le_trans (mul_nonneg hω.cnn (ns_nonneg _)) (hω.coer T g hgT)
  have hn := ns_nonneg (S := T) (blat sol E J N ω g)
  rcases hn.eq_or_lt with h0 | hpos
  · rw [← h0]
    positivity
  · have h3 : ns T (blat sol E J N ω g) ^ 2 ≤ kform sol E J ω T g g * (2 * ns T (blat sol E J N ω g)) :=
      hcs.trans (mul_le_mul_of_nonneg_left hbb hgg)
    nlinarith

/-- **`‖g - αB_J g‖² ≤ (1 - 2α(1 - α)c)‖g‖²`** for finitely supported `g`, `0 ≤ α ≤ 1`, coercivity `c`. -/
lemma ns_kstep_le (hω : SampleOK sol E J N c ε ω) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {S : Finset Site}
    {g : EdgeScalarField Site} (hg : Supp S g) :
    ns (enl S N) (g - α • blat sol E J N ω g) ≤ (1 - 2 * α * (1 - α) * c) * ns (enl S N) g := by
  set T := enl S N
  have hST : S ⊆ T := self_subset_enl S N
  have hgT : Supp T g := fun x hx a => hg x (fun h => hx (hST h)) a
  have hB := ns_blat_le hω hg
  have hc := hω.coer T g hgT
  rw [hω.expand T g hgT] at hc
  have hcross : ∑ x ∈ T, ∑ a, g x a * blat sol E J N ω g x a = kform sol E J ω T g g :=
    (kform_eq_sum hω hST hg g).symm
  have e : ns T (g - α • blat sol E J N ω g) =
      ns T g - 2 * α * kform sol E J ω T g g + α ^ 2 * ns T (blat sol E J N ω g) := by
    rw [← hcross]
    simp only [ns, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => by ring
  rw [e]
  have h1 : α ^ 2 * ns T (blat sol E J N ω g) ≤ α ^ 2 * (2 * kform sol E J ω T g g) :=
    mul_le_mul_of_nonneg_left hB (sq_nonneg α)
  have h2 : 0 ≤ 2 * α * (1 - α) := by
    have : 0 ≤ 1 - α := by linarith
    positivity
  have h3 := mul_le_mul_of_nonneg_left hc h2
  nlinarith

end QD.M11Averages
