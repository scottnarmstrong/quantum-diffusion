module

public import QD.Proofs.M9Transport.CompareBound
public import QD.Lib.M6Path
public import QD.Lib.MatrixNorms
public import QD.Lib.RangeOne
public import QD.Lib.NNBond

/-!
# Lemma 14.8, Step 2: the coupling of two cubes

"Couple the cubes by using the same standardized Gaussian coordinates, with their own diagonal
variances at cut faces." In `QD.hermitianBM` every cube uses the lattice paths of its own entries. So for `Λ_s ⊆ Λ_b` an entry of
`H^{Λ_s}` equals the same entry of `H^{Λ_b}` whenever the two walk matrices agree at its sites.
-/

@[expose] public section

open scoped Matrix NNReal

namespace QD.M9Transport

variable {M : ℕ} {Λs Λb : Finset (Fin 3 → ℤ)}

/-- The direction of the larger cube with the same matrix entry. -/
def dirEmb (h : Λs ⊆ Λb) : CubeDirection Λs M → CubeDirection Λb M
  | .inl (x, a) => .inl (subSite h x, a)
  | .inr (.inl (p, r)) => .inr (.inl (⟨(subSite h p.1.1, p.1.2.1, p.1.2.2), p.2⟩, r))
  | .inr (.inr (b, a, a', r)) => .inr (.inr (⟨(subSite h b.1.1, b.1.2), h b.2⟩, a, a', r))

lemma toLattice_dirEmb (h : Λs ⊆ Λb) (ι : CubeDirection Λs M) : (dirEmb h ι).toLattice = ι.toLattice := by
  rcases ι with ⟨x, a⟩ | ⟨p, r⟩ | ⟨b, a, a', r⟩ <;> rfl

lemma toLattice_injective : Function.Injective (CubeDirection.toLattice (Λ := Λs) (M := M)) := by
  rintro (⟨x, a⟩ | ⟨⟨⟨x, a, b⟩, hab⟩, r⟩ | ⟨⟨⟨x, i⟩, hb⟩, a, a', r⟩)
    (⟨y, c⟩ | ⟨⟨⟨y, c, d⟩, hcd⟩, t⟩ | ⟨⟨⟨y, k⟩, hb'⟩, c, c', t⟩) e <;>
    simp only [CubeDirection.toLattice, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq,
      Subtype.mk.injEq] at e
  · obtain ⟨e1, rfl⟩ := e
    rw [Subtype.ext e1]
  · obtain ⟨⟨e1, rfl, rfl⟩, rfl⟩ := e
    obtain rfl := Subtype.ext e1
    rfl
  · obtain ⟨⟨e1, rfl⟩, rfl, rfl, rfl⟩ := e
    obtain rfl := Subtype.ext e1
    rfl

lemma dirEmb_injective (h : Λs ⊆ Λb) : Function.Injective (dirEmb (M := M) h) := fun ι κ e =>
  toLattice_injective (by rw [← toLattice_dirEmb h ι, ← toLattice_dirEmb h κ, e])

lemma hermPair_emb (h : Λs ⊆ Λb) (p q r t : Λs × Fin M) (w : ℂ) :
    hermPair (emb h p) (emb h q) w (emb h r) (emb h t) = hermPair p q w r t := by
  simp only [hermPair, (emb_injective h).eq_iff]

lemma hermPair_congr {ι : Type*} [DecidableEq ι] {p q r t : ι} {w w' : ℂ}
    (hw : ((r = p ∧ t = q) ∨ (r = q ∧ t = p)) → w = w') : hermPair p q w r t = hermPair p q w' r t := by
  unfold hermPair
  by_cases h1 : r = p ∧ t = q
  · rw [hw (Or.inl h1)]
  · by_cases h2 : r = q ∧ t = p
    · rw [hw (Or.inr h2)]
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right h2]

/-- A direction and its image give the same entry, if the walk matrices agree at the sites of the entry. -/
lemma direction_dirEmb (h : Λs ⊆ Λb) (Ss : Matrix Λs Λs ℝ) (Sb : Matrix Λb Λb ℝ) (r t : Λs × Fin M)
    (hS : ∀ x y : Λs, ((x = r.1 ∧ y = t.1) ∨ (x = t.1 ∧ y = r.1)) → Ss x y = Sb (subSite h x) (subSite h y))
    (ι : CubeDirection Λs M) :
    direction Sb (dirEmb h ι) (emb h r) (emb h t) = direction Ss ι r t := by
  rcases ι with ⟨x, a⟩ | ⟨⟨⟨x, a, b⟩, hab⟩, im⟩ | ⟨β, a, a', im⟩
  · change (if emb h r = emb h (x, a) ∧ emb h t = emb h (x, a) then ((√(Sb (subSite h x) (subSite h x) / M) : ℝ) : ℂ)
      else 0) = if r = (x, a) ∧ t = (x, a) then ((√(Ss x x / M) : ℝ) : ℂ) else 0
    simp only [(emb_injective h).eq_iff]
    by_cases hc : r = (x, a) ∧ t = (x, a)
    · rw [ite_eq_left hc, ite_eq_left hc, hS x x (Or.inl ⟨by rw [hc.1], by rw [hc.2]⟩)]
    · rw [ite_eq_right hc, ite_eq_right hc]
  · change hermPair (emb h (x, a)) (emb h (x, b)) _ (emb h r) (emb h t) = hermPair (x, a) (x, b) _ r t
    rw [hermPair_emb]
    refine hermPair_congr fun hc => ?_
    have e : Ss x x = Sb (subSite h x) (subSite h x) := by
      rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hS x x (Or.inl ⟨by rw [h1], by rw [h2]⟩)
      · exact hS x x (Or.inl ⟨by rw [h1], by rw [h2]⟩)
    rw [e]
  · change hermPair (emb h (β.1.1, a)) (emb h (β.upper, a')) _ (emb h r) (emb h t) =
      hermPair (β.1.1, a) (β.upper, a') _ r t
    rw [hermPair_emb]
    refine hermPair_congr fun hc => ?_
    have e : Ss β.1.1 β.upper = Sb (subSite h β.1.1) (subSite h β.upper) := by
      rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hS _ _ (Or.inl ⟨by rw [h1], by rw [h2]⟩)
      · exact hS _ _ (Or.inr ⟨by rw [h2], by rw [h1]⟩)
    change ((√(Sb (subSite h β.1.1) (subSite h β.upper) / (2 * M)) : ℝ) : ℂ) * _ = _
    rw [← e]

/-- A direction of the larger cube outside the image vanishes at the entries of the smaller cube. -/
lemma direction_not_range (h : Λs ⊆ Λb) (Sb : Matrix Λb Λb ℝ) (r t : Λs × Fin M) (κ : CubeDirection Λb M)
    (hκ : κ ∉ Set.range (dirEmb h)) : direction Sb κ (emb h r) (emb h t) = 0 := by
  by_contra hne
  have hs := QD.Lib.MatrixNorms.direction_support Sb κ _ _ hne
  apply hκ
  rcases κ with ⟨x, a⟩ | ⟨⟨⟨x, a, b⟩, hab⟩, im⟩ | ⟨β, a, a', im⟩
  · obtain ⟨h1, -⟩ := hs
    obtain rfl : subSite h r.1 = x := h1
    exact ⟨(Sum.inl (r.1, a) : CubeDirection Λs M), rfl⟩
  · obtain ⟨h1, -⟩ := hs
    obtain rfl : subSite h r.1 = x := h1
    exact ⟨(Sum.inr (Sum.inl (⟨(r.1, a, b), hab⟩, im)) : CubeDirection Λs M), rfl⟩
  · have hmem : β.1.1.1 ∈ Λs ∧ β.upper.1 ∈ Λs := by
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1 ▸ r.1.2, h2 ▸ t.1.2⟩
      · exact ⟨h2 ▸ t.1.2, h1 ▸ r.1.2⟩
    let β' : BondIndex Λs := ⟨(⟨β.1.1.1, hmem.1⟩, β.1.2), hmem.2⟩
    exact ⟨(Sum.inr (Sum.inr (β', a, a', im)) : CubeDirection Λs M), rfl⟩

/-- The entries of the cube matrices agree where the walk matrices agree. -/
lemma hermitianBM_emb {Ω : Type*} (h : Λs ⊆ Λb) (Ss : Matrix Λs Λs ℝ) (Sb : Matrix Λb Λb ℝ)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ) (u : ℝ≥0) (ω : Ω) (r t : Λs × Fin M)
    (hS : ∀ x y : Λs, ((x = r.1 ∧ y = t.1) ∨ (x = t.1 ∧ y = r.1)) → Ss x y = Sb (subSite h x) (subSite h y)) :
    hermitianBM Sb W u ω (emb h r) (emb h t) = hermitianBM Ss W u ω r t := by
  rw [QD.Lib.M6Path.hermitianBM_eq_input, QD.Lib.M6Path.hermitianBM_eq_input, QD.Lib.M6Path.input,
    QD.Lib.M6Path.input, Matrix.sum_apply, Matrix.sum_apply]
  refine (Fintype.sum_of_injective (dirEmb h) (dirEmb_injective h) _ _ (fun κ hκ => ?_) fun ι => ?_).symm
  · rw [Matrix.smul_apply, direction_not_range h Sb r t κ hκ, smul_zero]
  · rw [Matrix.smul_apply, Matrix.smul_apply, direction_dirEmb h Ss Sb r t hS ι]
    simp only [QD.Lib.M6Path.coords, toLattice_dirEmb]

/-- The sites of `Λ_s` next to `Λ_b \ Λ_s`: there the diagonal variances of the two cubes may differ. -/
noncomputable def faceSites (Λs Λb : Finset (Fin 3 → ℤ)) : Finset (Fin 3 → ℤ) := by
  classical
  exact Λs.filter fun v => ∃ w ∈ Λb \ Λs, IsNNBond w v

lemma mem_faceSites {v : Fin 3 → ℤ} : v ∈ faceSites Λs Λb ↔ v ∈ Λs ∧ ∃ w ∈ Λb \ Λs, IsNNBond w v := by
  classical
  unfold faceSites
  rw [Finset.mem_filter]

lemma isNNBond_add_coordVec (x : Fin 3 → ℤ) (j : Fin 3) : IsNNBond x (x + coordVec j) := by
  unfold IsNNBond
  simp [coordVec, Pi.single_apply, apply_ite Int.natAbs]

lemma bond_eq_zero (c : Cond) {x y : Fin 3 → ℤ} (h : ¬ IsNNBond x y) : c.bond x y = 0 := by
  unfold Cond.bond
  refine Finset.sum_eq_zero fun j _ => ?_
  have h1 : ¬ y = x + coordVec j := fun e => h (e ▸ isNNBond_add_coordVec x j)
  have h2 : ¬ x = y + coordVec j := fun e => h (QD.Lib.NNBond.isNNBond_swap (e ▸ isNNBond_add_coordVec y j))
  rw [ite_eq_right h1, ite_eq_right h2, add_zero]

lemma walkMatrix_off (c : Cond) (h : Λs ⊆ Λb) {x y : Λs} (hxy : x ≠ y) :
    walkMatrix c Λs x y = walkMatrix c Λb (subSite h x) (subSite h y) := by
  have hxy' : subSite h x ≠ subSite h y := fun e => hxy (Subtype.ext (congrArg (fun z : Λb => z.1) e))
  unfold walkMatrix
  rw [ite_eq_right hxy, ite_eq_right hxy']
  rfl

lemma walkMatrix_diag (c : Cond) (h : Λs ⊆ Λb) {x : Λs} (hx : x.1 ∉ faceSites Λs Λb) :
    walkMatrix c Λs x x = walkMatrix c Λb (subSite h x) (subSite h x) := by
  unfold walkMatrix
  rw [ite_eq_left rfl, ite_eq_left rfl]
  congr 1
  refine Finset.sum_subset (Finset.erase_subset_erase _ h) fun y hyb hys => bond_eq_zero c fun hnn => hx ?_
  have hy : y ∉ Λs := fun hy => hys (Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hyb).1, hy⟩)
  exact mem_faceSites.2 ⟨x.2, y, Finset.mem_sdiff.2 ⟨(Finset.mem_erase.1 hyb).2, hy⟩, QD.Lib.NNBond.isNNBond_swap hnn⟩

/-- **The coupling** (proof of Lemma 14.8): the blocks of `H^{Λ_s}` and `H^{Λ_b}` agree except at the diagonal blocks
of the face
sites. -/
lemma block_hermitianBM_emb {Ω : Type*} (c : Cond) (h : Λs ⊆ Λb) (W : LatticeDirection M → ℝ≥0 → Ω → ℝ) (u : ℝ≥0)
    (ω : Ω) (x y : Λs) (hxy : x ≠ y ∨ x.1 ∉ faceSites Λs Λb) :
    block (hermitianBM (walkMatrix c Λs) W u ω) x y =
      block (hermitianBM (walkMatrix c Λb) W u ω) (subSite h x) (subSite h y) := by
  ext a b
  refine (hermitianBM_emb h _ _ W u ω (x, a) (y, b) fun x' y' hp => ?_).symm
  by_cases hne : x = y
  · subst hne
    have hx : x.1 ∉ faceSites Λs Λb := hxy.resolve_left (not_not.2 rfl)
    obtain ⟨rfl, rfl⟩ : x' = x ∧ y' = x := by rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨h1, h2⟩
    exact walkMatrix_diag c h hx
  · refine walkMatrix_off c h ?_
    rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
      exact hne
    · rw [h1, h2]
      exact Ne.symm hne

lemma faceSites_bdry (w : Λb) (v : Λs) (hw : w.1 ∉ Λs) (hnn : IsNNBond w.1 v.1) :
    v.1 ∈ faceSites Λs Λb :=
  mem_faceSites.2 ⟨v.2, w.1, Finset.mem_sdiff.2 ⟨w.2, hw⟩, hnn⟩

lemma isRangeOne_hermitianBM {Ω : Type*} {Λ : Finset (Fin 3 → ℤ)} (S : Matrix Λ Λ ℝ)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ) (u : ℝ≥0) (ω : Ω) : IsRangeOne (hermitianBM S W u ω) :=
  QD.Lib.RangeOne.isRangeOne_sum_direction S _

end QD.M9Transport
