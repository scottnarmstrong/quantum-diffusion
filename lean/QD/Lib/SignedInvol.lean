module

public import QD.Lib.LatticeSupport
public import QD.Defs.M1.Lattice
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Library: signed involutions of the coordinates of `ℤ³` and `ℝ³`

§4.1 ("Let `Q` be a signed permutation matrix of the coordinates …; reflections of one
coordinate …, exchanges of two coordinates …"). A signed involution `x ↦ (s_i x_{τ i})_i`, with `τ` an involutive permutation
of the coordinates and signs `s_i = ±1` constant on the orbits of `τ`, acts on the sites of `ℤ³` and, as a linear isometry, on
`ℝ³`, compatibly with `Site.toE`. It preserves the distance `|x|_∞`, maps the star of a site onto the star of its image, and
preserves the walk matrix of constant conductances.
-/

@[expose] public section

namespace QD.Lib.SignedInvol

/-- A signed involution `x ↦ (s_i x_{τ i})_i` of the three coordinates. -/
structure Invol where
  /-- The permutation of the coordinates. -/
  τ : Equiv.Perm (Fin 3)
  /-- The signs. -/
  s : Fin 3 → ℤ
  invol : ∀ i, τ (τ i) = i
  sign : ∀ i, s i = 1 ∨ s i = -1
  sign_invol : ∀ i, s (τ i) = s i

namespace Invol

variable (g : Invol)

lemma s_mul_self (i : Fin 3) : g.s i * g.s i = 1 := by
  rcases g.sign i with h | h <;> simp [h]

lemma natAbs_s_mul (i : Fin 3) (n : ℤ) : (g.s i * n).natAbs = n.natAbs := by
  rcases g.sign i with h | h <;> simp [h]

/-- The action on sites. -/
def site (x : Site) : Site :=
  fun i => g.s i * x (g.τ i)

lemma site_site (x : Site) : g.site (g.site x) = x := by
  funext i
  simp only [site, g.invol, g.sign_invol, ← mul_assoc, g.s_mul_self, one_mul]

/-- The action on sites, as a bijection. -/
def siteEquiv : Site ≃ Site :=
  ⟨g.site, g.site, g.site_site, g.site_site⟩

lemma site_injective : Function.Injective g.site :=
  g.siteEquiv.injective

lemma site_add (x y : Site) : g.site (x + y) = g.site x + g.site y := by
  funext i
  simp only [site, Pi.add_apply, mul_add]

lemma site_sub (x y : Site) : g.site (x - y) = g.site x - g.site y := by
  funext i
  simp only [site, Pi.sub_apply, mul_sub]

/-- The image of a coordinate vector: `Q e_j = s_j e_{τ j}`. -/
lemma site_coordVec (j : Fin 3) : g.site (coordVec j) = g.s j • coordVec (g.τ j) := by
  funext i
  simp only [site, coordVec, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  by_cases h : i = g.τ j
  · subst h
    simp [g.invol, g.sign_invol]
  · have h' : g.τ i ≠ j := fun k => h (by rw [← k, g.invol])
    simp [h, h']

lemma supDist_site (x : Site) : supDist (g.site x) 0 = supDist x 0 := by
  unfold supDist
  simp only [Pi.zero_apply, sub_zero, site, natAbs_s_mul]
  refine le_antisymm (Finset.sup_le fun i _ => ?_) (Finset.sup_le fun i _ => ?_)
  · exact Finset.le_sup (f := fun i => (x i).natAbs) (Finset.mem_univ (g.τ i))
  · have k := Finset.le_sup (f := fun i => (x (g.τ i)).natAbs) (Finset.mem_univ (g.τ i))
    simp only [g.invol] at k
    exact k

lemma site_mem_starSites {x y : Site} (h : x ∈ LatticeSupport.starSites y) :
    g.site x ∈ LatticeSupport.starSites (g.site y) := by
  simp only [LatticeSupport.starSites, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
    true_and] at h ⊢
  rcases h with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exact Or.inl rfl
  · rw [g.site_add, g.site_coordVec]
    rcases g.sign j with hs | hs
    · exact Or.inr (Or.inl ⟨g.τ j, by rw [hs, one_smul]⟩)
    · exact Or.inr (Or.inr ⟨g.τ j, by rw [hs, neg_one_smul, sub_eq_add_neg]⟩)
  · rw [g.site_sub, g.site_coordVec]
    rcases g.sign j with hs | hs
    · exact Or.inr (Or.inr ⟨g.τ j, by rw [hs, one_smul]⟩)
    · exact Or.inr (Or.inl ⟨g.τ j, by rw [hs, neg_one_smul, sub_neg_eq_add]⟩)

lemma site_mem_starSites_iff {x y : Site} :
    g.site x ∈ LatticeSupport.starSites (g.site y) ↔ x ∈ LatticeSupport.starSites y := by
  refine ⟨fun h => ?_, g.site_mem_starSites⟩
  have k := g.site_mem_starSites h
  rwa [g.site_site, g.site_site] at k

lemma site_smul (c : ℤ) (x : Site) : g.site (c • x) = c • g.site x := by
  funext i
  simp only [site, Pi.smul_apply, smul_eq_mul]
  ring

/-- `Q y = Q x + e_j` iff `y = x + s_j e_{τ j}`. -/
lemma site_eq_add_iff (x y : Site) (j : Fin 3) :
    g.site y = g.site x + coordVec j ↔ y = x + g.s j • coordVec (g.τ j) := by
  constructor
  · intro h
    have k := congrArg g.site h
    rwa [g.site_site, g.site_add, g.site_site, g.site_coordVec] at k
  · rintro rfl
    rw [g.site_add, g.site_smul, g.site_coordVec, g.invol, g.sign_invol, smul_smul, g.s_mul_self, one_smul]

/-- Constant conductances: the bond weights are invariant. -/
lemma bond_site (κ : ℝ) (x y : Site) : (constCond κ).bond (g.site x) (g.site y) = (constCond κ).bond x y := by
  unfold Cond.bond constCond
  rw [← Equiv.sum_comp g.τ (fun j => (if y = x + coordVec j then κ else 0) + (if x = y + coordVec j then κ else 0))]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [g.site_eq_add_iff]
  rcases g.sign j with hs | hs
  · simp only [hs, one_smul]
  · have e1 : (y = x + (-1 : ℤ) • coordVec (g.τ j)) ↔ x = y + coordVec (g.τ j) := by
      rw [neg_one_smul, ← sub_eq_add_neg, eq_sub_iff_add_eq, eq_comm]
    have e2 : (x = y + (-1 : ℤ) • coordVec (g.τ j)) ↔ y = x + coordVec (g.τ j) := by
      rw [neg_one_smul, ← sub_eq_add_neg, eq_sub_iff_add_eq, eq_comm]
    simp only [hs, e1, e2]
    exact add_comm _ _

lemma degree_const (κ : ℝ) (x y : Site) : (constCond κ).degree x = (constCond κ).degree y := by
  simp [Cond.degree, constCond]

/-- Constant conductances: the walk matrix is invariant. -/
lemma walk_site (κ : ℝ) (x y : Site) : walk (constCond κ) (g.site x) (g.site y) = walk (constCond κ) x y := by
  unfold walk
  simp only [g.site_injective.eq_iff, g.bond_site]
  split_ifs
  · rw [degree_const κ (g.site x) x]
  · rfl

lemma s_cast_mul_self (i : Fin 3) : (g.s i : ℝ) * (g.s i : ℝ) = 1 := by
  exact_mod_cast g.s_mul_self i

lemma norm_s_cast (i : Fin 3) : ‖(g.s i : ℝ)‖ = 1 := by
  rcases g.sign i with h | h <;> simp [h]

/-- The coordinates of the action on `ℝ³`. -/
def linFun (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i => (g.s i : ℝ) * v.ofLp (g.τ i)

lemma linFun_linFun (v : EuclideanSpace ℝ (Fin 3)) : g.linFun (g.linFun v) = v := by
  ext i
  simp only [linFun, g.invol, g.sign_invol, ← mul_assoc, g.s_cast_mul_self, one_mul]

/-- The action on `ℝ³`, a linear isometry. -/
noncomputable def lin : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun := g.linFun
  invFun := g.linFun
  map_add' v w := by
    ext i
    simp only [linFun, WithLp.ofLp_add, Pi.add_apply, mul_add]
  map_smul' c v := by
    ext i
    simp only [linFun, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
  left_inv := g.linFun_linFun
  right_inv := g.linFun_linFun
  norm_map' v := by
    change ‖g.linFun v‖ = ‖v‖
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp only [linFun, WithLp.ofLp_toLp, norm_mul, g.norm_s_cast, one_mul]
    exact Equiv.sum_comp g.τ (fun i => ‖v.ofLp i‖ ^ 2)

lemma lin_apply (v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) : (g.lin v).ofLp i = (g.s i : ℝ) * v.ofLp (g.τ i) :=
  rfl

lemma lin_lin (v : EuclideanSpace ℝ (Fin 3)) : g.lin (g.lin v) = v :=
  g.linFun_linFun v

lemma toE_site (x : Site) : Site.toE (g.site x) = g.lin (Site.toE x) := by
  ext i
  simp only [Site.toE, site, lin_apply, Int.cast_mul]

end Invol

end QD.Lib.SignedInvol
