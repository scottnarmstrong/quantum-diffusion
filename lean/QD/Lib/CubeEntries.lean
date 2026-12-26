module

public import QD.Lib.LatticeSelfAdjoint
public import QD.Lib.CubeLaw
public import QD.Lib.GaussMatrix
public import QD.Lib.Walk
public import QD.Lib.WalkNonneg

/-!
# Library: the entries of a cube matrix are those of the lattice matrix

Paper §15: `H` at time one is built from independent standard Brownian motions; a cube uses the
same paths. `H` restricted to the orbitals of a finite set of sites `Λ` is the Gaussian matrix `gaussMatOfNoise` of one family `g`
of reals, obtained from the values of the paths, with the standard deviations of the walk on `ℤ³`; `H^Λ_1` is the same with the
standard deviations of the walk on `Λ`. So the entries of `H^Λ_1` are those of `H`, multiplied at the site blocks by a factor,
which is `1` away from the edge of the cube.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory QD.Lib.CubeLaw QD.Lib.BondEndpoints QD.Lib.ConjDirection QD.Lib.LatticeSelfAdjoint
open scoped Matrix NNReal ComplexConjugate

namespace QD.Lib.CubeEntries

section Entries

variable {Ω : Type*} {M : ℕ} (cf : Cond) (W : LatticeDirection M → ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω)

/-- The walk on a finite set of sites restricted from the walk on `ℤ³`. -/
noncomputable def walkOn (Λ : Finset Site) : Matrix Λ Λ ℝ :=
  fun x y => walk cf x.1 y.1

lemma walk_comm (x y : Site) : walk cf x y = walk cf y x := by
  unfold walk
  by_cases h : x = y
  · rw [h]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), QD.Lib.Walk.bond_comm]

/-- Under (C3) the entries of the walk are at most one. -/
lemma walk_le_one {cf : Cond} (hc : ∀ x j, 0 ≤ cf x j) (hdeg : ∀ x, cf.degree x ≤ 1 / 2) (x y : Site) :
    walk cf x y ≤ 1 := by
  unfold walk
  split_ifs
  · have : 0 ≤ cf.degree x := Finset.sum_nonneg fun j _ => add_nonneg (hc _ _) (hc _ _)
    linarith
  · have h := QD.Lib.Walk.sum_bond_le_degree hc {y} x
    rw [Finset.sum_singleton] at h
    linarith [hdeg x]

lemma walkOn_symm (cf : Cond) (Λ : Finset Site) (x y : Λ) : walkOn cf Λ x y = walkOn cf Λ y x :=
  walk_comm cf _ _

lemma walkOn_far (cf : Cond) (hc : ∀ x j, 0 ≤ cf x j) (hdeg : ∀ x, cf.degree x ≤ 1 / 2) {Λ : Finset Site}
    (x y : Λ) (hxy : x ≠ y) (h : ¬ (nnGraph Λ).Adj x y) : walkOn cf Λ x y = 0 := by
  have h1 := walk_far cf hc hdeg hxy h
  unfold walkMatrix at h1
  rw [ite_eq_right hxy] at h1
  unfold walkOn walk
  rw [ite_eq_right fun e => hxy (Subtype.ext e)]
  exact h1

/-- The noise whose coefficients are the values of the paths in the directions of `Λ`. -/
noncomputable def noiseOf (Λ : Finset Site) : (Λ × Fin M) × (Λ × Fin M) → ℝ :=
  fun p => ∑ κ : CubeDirection Λ M, W κ.toLattice s ω * dirRow κ p

lemma noiseCoord_noiseOf (Λ : Finset Site) (ι : CubeDirection Λ M) :
    noiseCoord (noiseOf W s ω Λ) ι = W ι.toLattice s ω := by
  classical
  rw [← sum_dirRow_mul]
  unfold noiseOf
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have h : ∀ κ : CubeDirection Λ M, ∑ p, dirRow ι p * (W κ.toLattice s ω * dirRow κ p) =
      if κ = ι then W ι.toLattice s ω else 0 := by
    intro κ
    have h1 : ∑ p, dirRow ι p * (W κ.toLattice s ω * dirRow κ p) =
        W κ.toLattice s ω * noiseCoord (dirRow κ) ι := by
      rw [← sum_dirRow_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => mul_left_comm _ _ _
    rw [h1, noiseCoord_dirRow]
    by_cases hk : κ = ι
    · rw [ite_eq_left hk, ite_eq_left hk.symm, mul_one, hk]
    · rw [ite_eq_right hk, ite_eq_right (Ne.symm hk), mul_zero]
  simp_rw [h]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]

/-- The cube matrix is the Gaussian matrix of the same noise, with the variances of the walk on `Λ`. -/
lemma hermitianBM_eq_gauss {Λ : Finset Site} (S : Matrix Λ Λ ℝ) (hsymm : ∀ x y, S x y = S y x)
    (hfar : ∀ x y, x ≠ y → ¬ (nnGraph Λ).Adj x y → S x y = 0) :
    hermitianBM S W s ω = gaussMatOfNoise (fun a b : Λ × Fin M => √(S a.1 b.1 / M)) (noiseOf W s ω Λ) := by
  have h : QD.Lib.M6Path.coords W s ω = noiseCoord (noiseOf W s ω Λ) :=
    funext fun ι => (noiseCoord_noiseOf W s ω Λ ι).symm
  rw [QD.Lib.M6Path.hermitianBM_eq_input, h, input_noiseCoord S hsymm hfar]

/-- Two directions filling the entry `(p, q)`, `p ≠ q`, give that entry of the Gaussian matrix. -/
lemma entry_pair {Λ : Finset Site} (g : (Λ × Fin M) × (Λ × Fin M) → ℝ) (sd : Λ × Fin M → Λ × Fin M → ℝ)
    {p q : Λ × Fin M} (hpq : p ≠ q) (ι κ : CubeDirection Λ M) (hι : dirPair ι = (p, q)) (hκ : dirPair κ = (p, q))
    (hιm : isImag ι = false) (hκm : isImag κ = true) (t : ℝ) (ht : √(t / (2 * M)) = sd p q / √2) :
    ((√(t / (2 * M)) : ℝ) : ℂ) * ((noiseCoord g ι : ℂ) + Complex.I * (noiseCoord g κ : ℂ)) =
      gaussMatOfNoise sd g p q := by
  have e1 : noiseCoord g ι = (g (p, q) + g (q, p)) / √2 := by
    simp [noiseCoord, hι, hpq, dirSign, hιm]
  have e2 : noiseCoord g κ = (g (p, q) - g (q, p)) / √2 := by
    simp [noiseCoord, hκ, hpq, dirSign, hκm, sub_eq_add_neg]
  rw [ht, e1, e2]
  exact gauss_entry _ _ _

/-- The lattice matrix on the orbitals of `Λ` is the Gaussian matrix of `noiseOf` with the variances `S_{xy}/M`. -/
lemma latticeBM_eq_gauss (Λ : Finset Site) (p q : Λ × Fin M) :
    latticeBM cf W s ω (p.1.1, p.2) (q.1.1, q.2) =
      gaussMatOfNoise (fun a b : Λ × Fin M => √(walk cf a.1.1 b.1.1 / M)) (noiseOf W s ω Λ) p q := by
  set sd : Λ × Fin M → Λ × Fin M → ℝ := fun a b => √(walk cf a.1.1 b.1.1 / M) with hsd
  set g := noiseOf W s ω Λ with hg
  have hsymm : ∀ a b, sd a b = sd b a := fun a b => by
    simp only [hsd]
    rw [walk_comm]
  have hv : ∀ ι : CubeDirection Λ M, W ι.toLattice s ω = noiseCoord g ι := fun ι =>
    (noiseCoord_noiseOf W s ω Λ ι).symm
  have hgh := QD.Lib.GaussMatrix.gauss_isHermitian hsymm g
  have flip : ∀ a b : Λ × Fin M, latticeBM cf W s ω (a.1.1, a.2) (b.1.1, b.2) = gaussMatOfNoise sd g a b →
      latticeBM cf W s ω (b.1.1, b.2) (a.1.1, a.2) = gaussMatOfNoise sd g b a := by
    intro a b h
    rw [latticeBM_herm, h]
    exact hgh.apply b a
  obtain ⟨x, o⟩ := p
  obtain ⟨y, o'⟩ := q
  dsimp only
  by_cases hxy : x = y
  · subst hxy
    have key : ∀ a b : Fin M, a < b →
        latticeBM cf W s ω (x.1, a) (x.1, b) = gaussMatOfNoise sd g (x, a) (x, b) := by
      intro a b hab
      have hne : ((x, a) : Λ × Fin M) ≠ (x, b) := fun h => hab.ne (congrArg Prod.snd h)
      have h1 := entry_pair g sd hne (.inr (.inl (⟨(x, a, b), hab⟩, false))) (.inr (.inl (⟨(x, a, b), hab⟩, true)))
        rfl rfl rfl rfl (walk cf x.1 x.1) (sqrt_half _)
      rw [← h1, ← hv, ← hv]
      unfold latticeBM
      dsimp only
      rw [ite_eq_left rfl, ite_eq_right hab.ne, dite_eq_left hab]
      rfl
    rcases lt_trichotomy o o' with h | h | h
    · exact key o o' h
    · subst h
      have hd : latticeBM cf W s ω (x.1, o) (x.1, o) =
          ((√(walk cf x.1 x.1 / M) * noiseCoord g (.inl (x, o)) : ℝ) : ℂ) := by
        rw [← hv]
        unfold latticeBM
        dsimp only
        rw [ite_eq_left rfl, ite_eq_left rfl]
        rfl
      have e : noiseCoord g (.inl (x, o)) = g ((x, o), (x, o)) := by
        simp [noiseCoord, dirPair]
      rw [hd, e]
      simp only [gaussMatOfNoise, hsd, sub_self, Complex.ofReal_zero, mul_zero, add_zero]
      push_cast
      ring
    · exact flip (x, o') (x, o) (key o' o h)
  · have hxy' : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
    have key : ∀ (x y : Λ) (j : Fin 3) (a b : Fin M), y.1 = x.1 + coordVec j →
        latticeBM cf W s ω (x.1, a) (y.1, b) = gaussMatOfNoise sd g (x, a) (y, b) := by
      intro x y j a b hj
      have hmem : x.1 + coordVec j ∈ Λ := hj ▸ y.2
      set β : BondIndex Λ := ⟨(x, j), hmem⟩ with hβ
      have hu : β.upper = y := Subtype.ext hj.symm
      have hxy : x.1 ≠ y.1 := fun h => (adj_upper β).ne (by rw [hu]; exact Subtype.ext h)
      have hne : ((x, a) : Λ × Fin M) ≠ (y, b) := fun h => hxy (congrArg (fun p : Λ × Fin M => p.1.1) h)
      have h1 := entry_pair g sd hne (.inr (.inr (β, a, b, false))) (.inr (.inr (β, a, b, true)))
        (congrArg (fun u : Λ => (((x, a) : Λ × Fin M), (u, b))) hu)
        (congrArg (fun u : Λ => (((x, a) : Λ × Fin M), (u, b))) hu) rfl rfl (walk cf x.1 y.1) (sqrt_half _)
      rw [← h1, ← hv, ← hv]
      unfold latticeBM
      dsimp only
      rw [ite_eq_right hxy, Finset.sum_eq_single j]
      · have h2 : ¬ x.1 = y.1 + coordVec j := by
          intro h
          rw [hj] at h
          have := congrFun h j
          simp only [Pi.add_apply, coordVec, Pi.single_eq_same] at this
          omega
        rw [ite_eq_left hj, ite_eq_right h2, add_zero]
        rfl
      · intro i _ hij
        have h2 : ¬ y.1 = x.1 + coordVec i := by
          intro h
          rw [hj] at h
          exact hij (coordVec_injective (add_left_cancel h)).symm
        have h3 : ¬ x.1 = y.1 + coordVec i := by
          intro h
          rw [hj] at h
          have := congrFun h j
          simp only [Pi.add_apply, coordVec, Pi.single_eq_same, Pi.single_apply] at this
          split_ifs at this <;> omega
        rw [ite_eq_right h2, ite_eq_right h3, add_zero]
      · exact fun h => absurd (Finset.mem_univ _) h
    by_cases h1 : ∃ j, y.1 = x.1 + coordVec j
    · obtain ⟨j, hj⟩ := h1
      exact key x y j o o' hj
    by_cases h2 : ∃ j, x.1 = y.1 + coordVec j
    · obtain ⟨j, hj⟩ := h2
      exact flip (y, o') (x, o) (key y x j o' o hj)
    have hnn : ¬ IsNNBond x.1 y.1 := by
      intro h
      have hb : (nnGraph Λ).Adj x y := by
        simp [nnGraph, hxy, h]
      have h3 : ∃ j, y.1 = x.1 + coordVec j ∨ x.1 = y.1 + coordVec j := by
        have h4 : ∀ j, (x.1 j - y.1 j).natAbs ≤ 1 := fun j =>
          h ▸ Finset.single_le_sum (f := fun i => (x.1 i - y.1 i).natAbs) (fun i _ => Nat.zero_le _)
            (Finset.mem_univ j)
        have h5 : (x.1 0 - y.1 0).natAbs + (x.1 1 - y.1 1).natAbs + (x.1 2 - y.1 2).natAbs = 1 := by
          have := h
          rwa [IsNNBond, Fin.sum_univ_three] at this
        have h6 : ∀ (j : Fin 3), (∀ i, i ≠ j → x.1 i = y.1 i) → (x.1 j - y.1 j).natAbs = 1 →
            y.1 = x.1 + coordVec j ∨ x.1 = y.1 + coordVec j := by
          intro j hi hj
          rcases Int.natAbs_eq_iff.1 hj with h | h
          · right
            funext i
            simp only [Pi.add_apply, coordVec, Pi.single_apply]
            split_ifs with e
            · subst e; omega
            · rw [hi i e, add_zero]
          · left
            funext i
            simp only [Pi.add_apply, coordVec, Pi.single_apply]
            split_ifs with e
            · subst e; omega
            · rw [hi i e, add_zero]
        by_cases k0 : x.1 0 = y.1 0
        · by_cases k1 : x.1 1 = y.1 1
          · refine ⟨2, h6 2 (fun i hi => ?_) (by omega)⟩
            fin_cases i
            exacts [k0, k1, absurd rfl hi]
          · refine ⟨1, h6 1 (fun i hi => ?_) (by omega)⟩
            fin_cases i
            exacts [k0, absurd rfl hi, show x.1 2 = y.1 2 by omega]
        · refine ⟨0, h6 0 (fun i hi => ?_) (by omega)⟩
          fin_cases i
          exacts [absurd rfl hi, show x.1 1 = y.1 1 by omega, show x.1 2 = y.1 2 by omega]
      obtain ⟨j, h3 | h3⟩ := h3
      exacts [h1 ⟨j, h3⟩, h2 ⟨j, h3⟩]
    have hw : walk cf x.1 y.1 = 0 := by
      unfold walk
      rw [ite_eq_right hxy']
      unfold Cond.bond
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [ite_eq_right fun h => h1 ⟨j, h⟩, ite_eq_right fun h => h2 ⟨j, h⟩, add_zero]
    rw [latticeBM_eq_zero cf W s ω (show ((x.1, o) : Site × Fin M).1 ≠ (y.1, o').1 from hxy') hnn]
    simp [gaussMatOfNoise, hsd, hw]

/-- The lattice matrix on the orbitals of `Λ` is the cube matrix with the walk of `ℤ³` restricted to `Λ`. -/
lemma latticeBM_eq_hermitianBM (hc : ∀ x j, 0 ≤ cf x j) (hdeg : ∀ x, cf.degree x ≤ 1 / 2) (Λ : Finset Site)
    (p q : Λ × Fin M) :
    latticeBM cf W s ω (p.1.1, p.2) (q.1.1, q.2) = hermitianBM (walkOn cf Λ) W s ω p q := by
  rw [latticeBM_eq_gauss, hermitianBM_eq_gauss W s ω (walkOn cf Λ) (walkOn_symm cf Λ) (walkOn_far cf hc hdeg)]
  rfl

end Entries

section Clause

variable {Ω : Type*} {M : ℕ} {cf : Cond} (W : LatticeDirection M → ℝ≥0 → Ω → ℝ) (ω : Ω) {Λ : Finset Site}
  (hc : ∀ x j, 0 ≤ cf x j) (hdeg : ∀ x, cf.degree x ≤ 1 / 2)

/-- The factor of the site path at `x` in the cube (and `1` off the diagonal). -/
noncomputable def factor (cf : Cond) (Λ : Finset Site) (x y : Λ) : ℝ :=
  if x = y then √(walkMatrix cf Λ x x / walk cf x.1 x.1) else 1

include hc hdeg in
/-- The entries of `H^Λ_1` are those of `H`, multiplied at the site blocks by the factor of the cube. -/
lemma cube_apply (p q : Λ × Fin M) :
    hermitianBM (walkMatrix cf Λ) W 1 ω p q =
      (factor cf Λ p.1 q.1 : ℂ) * latticeBM cf W 1 ω (p.1.1, p.2) (q.1.1, q.2) := by
  rw [hermitianBM_eq_gauss W 1 ω (walkMatrix cf Λ) QD.Lib.Walk.walkMatrix_symm
    (fun x y h h' => walk_far cf hc hdeg h h'), latticeBM_eq_gauss]
  have key : √(walkMatrix cf Λ p.1 q.1 / M) = factor cf Λ p.1 q.1 * √(walk cf p.1.1 q.1.1 / M) := by
    unfold factor
    split_ifs with h
    · rw [← h]
      have h1 : 0 < walk cf p.1.1 p.1.1 := by
        unfold walk
        rw [ite_eq_left rfl]
        linarith [hdeg p.1.1]
      have h2 := QD.Lib.Walk.half_le_walkMatrix_diag hc hdeg p.1
      rw [← Real.sqrt_mul (div_nonneg (by linarith) h1.le), div_mul_div_cancel₀ h1.ne']
    · rw [one_mul]
      unfold walkMatrix walk
      rw [ite_eq_right h, ite_eq_right fun e => h (Subtype.ext e)]
  simp only [gaussMatOfNoise, key]
  push_cast
  ring

variable (Λ) in
/-- The sites of `Λ` which have a site outside `Λ` within distance one. -/
def edge : Finset Λ :=
  Finset.univ.filter fun x => ∃ x' ∈ near x.1, x' ∉ Λ

/-- Away from the edge of the cube the site variances are those of `ℤ³`. -/
lemma walkMatrix_diag_eq (x : Λ) (hx : x ∉ edge Λ) : walkMatrix cf Λ x x = walk cf x.1 x.1 := by
  have hin : ∀ x' ∈ near x.1, x' ∈ Λ := fun x' h' => by
    by_contra h
    exact hx (Finset.mem_filter.2 ⟨Finset.mem_univ _, x', h', h⟩)
  have h1 : ∑ y ∈ Λ.erase x.1, cf.bond x.1 y = cf.degree x.1 := by
    unfold Cond.bond Cond.degree
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hne : coordVec j ≠ 0 := fun h => by
      have := congrFun h j
      simp [coordVec] at this
    have hp : x.1 + coordVec j ∈ Λ.erase x.1 := by
      refine Finset.mem_erase.2 ⟨fun h => hne (by simpa using h), hin _ (mem_near.2 fun i => ?_)⟩
      simp only [Pi.add_apply, coordVec, Pi.single_apply]
      split_ifs <;> omega
    have hm : x.1 - coordVec j ∈ Λ.erase x.1 := by
      refine Finset.mem_erase.2 ⟨fun h => hne (by simpa [sub_eq_self] using h), hin _ (mem_near.2 fun i => ?_)⟩
      simp only [Pi.sub_apply, coordVec, Pi.single_apply]
      split_ifs <;> omega
    have e : ∀ y : Site, (x.1 = y + coordVec j) ↔ (x.1 - coordVec j = y) := fun y => sub_eq_iff_eq_add.symm
    rw [Finset.sum_add_distrib]
    simp_rw [e]
    have e1 : (∑ y ∈ Λ.erase x.1, if y = x.1 + coordVec j then cf x.1 j else 0) = cf x.1 j := by
      rw [Finset.sum_ite_eq', ite_eq_left hp]
    have e2 : (∑ y ∈ Λ.erase x.1, if x.1 - coordVec j = y then cf y j else 0) = cf (x.1 - coordVec j) j := by
      rw [Finset.sum_ite_eq, ite_eq_left hm]
    rw [e1, e2]
  unfold walkMatrix walk
  rw [ite_eq_left rfl, ite_eq_left rfl, h1]

end Clause

end QD.Lib.CubeEntries
