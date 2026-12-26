module

public import QD.Statements.M11.MeansClaim
import QD.Lib.EnergyForm
public import QD.Lib.ReconBoxes

/-!
# Claim `MeansClaim`: the cell-mean decomposition of `⟨u, 𝓡 u⟩` (16.13)

§16.3. The merged boxes partition the cube, adjacent boxes have a box as their union, the potential
of a gradient on a box is the function minus its mean, so `b_{QQ'} = v_{Q'} - v_Q` by telescoping along the path; the identity
then follows from the symmetry and the zero row sums of `𝓡`.
-/

public section

open scoped Matrix

namespace QD.MeansClaim

open QD.Lib.ReconBoxes

/-! ### The potential of a gradient on a box -/

/-- The potential of a gradient on a box is the function minus a constant, and has sum zero. -/
private lemma regionPotential_grad {Q : Finset Site} (hQ : IsBox Q) (φ : Q → ℝ) :
    ∃ c : ℝ, (∀ x, regionPotential Q (regionGradFun Q φ) x = φ x - c) ∧
      ∑ x, regionPotential Q (regionGradFun Q φ) x = 0 := by
  set ψ := regionPotential Q (regionGradFun Q φ) with hψ
  set e := LinearEquiv.ofInjective (regionGradPerp Q) (regionGradPerp_injective Q) with he
  set z := (LinearMap.range (regionGradPerp Q)).orthogonalProjectionOnto (WithLp.toLp 2 (regionGradFun Q φ)) with hz
  have hψe : WithLp.toLp 2 ψ = (e.symm z : EuclideanSpace ℝ Q) := rfl
  have hperp : WithLp.toLp 2 ψ ∈ (LinearMap.ker (regionGrad Q))ᗮ := hψe ▸ (e.symm z).2
  have hmem : WithLp.toLp 2 (regionGradFun Q φ) ∈ LinearMap.range (regionGradPerp Q) := by
    obtain ⟨k, hk, k', hk', h⟩ :=
      (LinearMap.ker (regionGrad Q)).exists_add_mem_mem_orthogonal (WithLp.toLp 2 φ)
    refine ⟨⟨k', hk'⟩, ?_⟩
    change regionGrad Q k' = regionGrad Q (WithLp.toLp 2 φ)
    rw [h, map_add, LinearMap.mem_ker.1 hk, zero_add]
  have hgrad : regionGrad Q (WithLp.toLp 2 ψ) = WithLp.toLp 2 (regionGradFun Q φ) := by
    have h1 : (z : EuclideanSpace ℝ (BondIndex Q)) = WithLp.toLp 2 (regionGradFun Q φ) :=
      congrArg Subtype.val (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨_, hmem⟩)
    have h2 : regionGradPerp Q (e.symm z) = (z : EuclideanSpace ℝ (BondIndex Q)) :=
      congrArg Subtype.val (e.apply_symm_apply z)
    rw [hψe, ← h1, ← h2]
    rfl
  have hzero : regionGradFun Q (ψ - φ) = 0 := by
    have h : regionGradFun Q ψ = regionGradFun Q φ := congrArg WithLp.ofLp hgrad
    rw [map_sub, h, sub_self]
  have hsum : ∑ x, ψ x = 0 := by
    have h1 : WithLp.toLp 2 (fun _ : Q => (1 : ℝ)) ∈ LinearMap.ker (regionGrad Q) := by
      rw [LinearMap.mem_ker]
      change WithLp.toLp 2 (regionGradFun Q fun _ => 1) = 0
      have : regionGradFun Q (fun _ => 1) = 0 := funext fun _ => sub_self (1 : ℝ)
      rw [this, WithLp.toLp_zero]
    have h2 := Submodule.inner_right_of_mem_orthogonal h1 hperp
    rw [EuclideanSpace.inner_toLp_toLp] at h2
    simpa [dotProduct] using h2
  obtain ⟨lo, hi, hle, rfl⟩ := hQ
  refine ⟨φ ⟨lo, Finset.mem_Icc.2 ⟨le_rfl, hle⟩⟩ - ψ ⟨lo, Finset.mem_Icc.2 ⟨le_rfl, hle⟩⟩, fun x => ?_, hsum⟩
  have h := QD.Lib.EnergyForm.eq_lo_of_bond_eq hle (ψ - φ) (fun x y j hxy => ?_) x
  · simp only [Pi.sub_apply] at h
    linear_combination h
  · have hb : y.1 + coordVec j ∈ box lo hi := hxy ▸ x.2
    have h := congrFun hzero ⟨(y, j), hb⟩
    have hx : x = ⟨y.1 + coordVec j, hb⟩ := Subtype.ext hxy
    rw [hx]
    exact sub_eq_zero.1 h

/-! ### The reconstruction of a gradient field -/

/-- The mean of a site function over a set of sites. -/
private noncomputable def mean (V : Site → ℝ) (Q : Finset Site) : ℝ :=
  (∑ x ∈ Q, V x) / Q.card

variable {Λ Q Q' : Finset Site} {V : Site → ℝ} {p : EdgeScalarField Site}

/-- On a box inside `Λ` the edge part of `p` is the gradient of `V`. -/
private lemma edgeValues_eq
    (hp : ∀ x i, x ∈ Λ → x + coordVec i ∈ Λ → p x (some i) = V (x + coordVec i) - V x) (hQ : Q ⊆ Λ) :
    edgeValues Q p = regionGradFun Q fun x => V x.1 :=
  funext fun b => hp b.1.1.1 b.1.2 (hQ b.1.1.2) (hQ b.2)

private lemma reconU_eq (J : ℝ)
    (hp : ∀ x i, x ∈ Λ → x + coordVec i ∈ Λ → p x (some i) = V (x + coordVec i) - V x) (hQ : Q ⊆ Λ) (hbox : IsBox Q)
    {x : Site} (hx : x ∈ Q) : reconU J Q p x = V x + J * p x none - mean V Q := by
  obtain ⟨c, hc, hsum⟩ := regionPotential_grad hbox fun y => V y.1
  have hcard : (Q.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨x, hx⟩)
  have hmean : mean V Q = c := by
    simp_rw [hc] at hsum
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
      Finset.sum_coe_sort Q V, sub_eq_zero] at hsum
    rw [mean, hsum, mul_div_cancel_left₀ c hcard]
  have h : reconU J Q p x = regionPotential Q (edgeValues Q p) ⟨x, hx⟩ + J * p x none := dite_eq_left hx
  rw [h, edgeValues_eq hp hQ, hc, hmean]
  ring

/-- The mean over `Q ⊆ A` of a function on `A` which is `V` minus a constant. -/
private lemma boxMean_eq {A : Finset Site} (hQ : Q ⊆ A) (hne : Q.Nonempty) (f : A → ℝ) (c : ℝ)
    (hf : ∀ x, f x = V x.1 - c) : boxMean Q f = mean V Q - c := by
  have hcard : (Q.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 hne)
  have h : ∑ x ∈ Finset.univ.filter (fun x : A => x.1 ∈ Q), f x = ∑ x ∈ Q, (V x - c) := by
    rw [Finset.sum_filter]
    simp_rw [hf]
    rw [Finset.sum_coe_sort A (fun x => if x ∈ Q then V x - c else 0), Finset.sum_ite_mem,
      Finset.inter_eq_right.2 hQ]
  change (∑ x ∈ Finset.univ.filter (fun x : A => x.1 ∈ Q), f x) / Q.card = _
  rw [h, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mean, sub_div, mul_div_cancel_left₀ c hcard]

private lemma adjacentB_eq
    (hp : ∀ x i, x ∈ Λ → x + coordVec i ∈ Λ → p x (some i) = V (x + coordVec i) - V x) (hQ : Q ∪ Q' ⊆ Λ)
    (hbox : IsBox (Q ∪ Q')) (hne : Q.Nonempty) (hne' : Q'.Nonempty) : adjacentB Q Q' p = mean V Q' - mean V Q := by
  obtain ⟨c, hc, -⟩ := regionPotential_grad hbox fun y => V y.1
  change boxMean Q' (regionPotential (Q ∪ Q') (edgeValues (Q ∪ Q') p)) -
    boxMean Q (regionPotential (Q ∪ Q') (edgeValues (Q ∪ Q') p)) = _
  rw [edgeValues_eq hp hQ, boxMean_eq Finset.subset_union_right hne' _ c hc,
    boxMean_eq Finset.subset_union_left hne _ c hc]
  ring

/-! ### Sums along paths -/

variable (boxes : Site → Finset Site)

/-- Telescoping along a list `f 0, f 1, …, f N`. -/
private lemma pathB_range (g : Site → ℝ) (f : ℕ → Site) (N : ℕ) (rest : List Site)
    (h : ∀ s < N, adjacentB (boxes (f s)) (boxes (f (s + 1))) p = g (f (s + 1)) - g (f s)) :
    pathB boxes p (f 0 :: ((List.range N).map (fun s => f (s + 1)) ++ rest)) =
      g (f N) - g (f 0) + pathB boxes p (f N :: rest) := by
  induction N generalizing rest with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.append_assoc, List.map_singleton, List.singleton_append,
      ih _ fun s hs => h s (hs.trans N.lt_succ_self), pathB_cons, h N N.lt_succ_self]
    ring

/-! ### The merged partition of a side -/

variable (a t : ℤ) (n L : ℕ)

/-! ### The merged partition of the cube -/

variable (a t : Site) (n L : ℕ)

/-! ### `b_{QQ'}` for a gradient field -/

variable {a t n L} {V : Site → ℝ} {p : EdgeScalarField Site}

/-- Telescoping along the indices in one coordinate. -/
private lemma pathB_line (hL : 0 < L) (hn : 1 ≤ n)
    (hp : ∀ x i, x ∈ cube a n → x + coordVec i ∈ cube a n → p x (some i) = V (x + coordVec i) - V x)
    (i : Fin 3) (κ : ℤ → Site) (hκ : ∀ v, κ v i = v) (hother : ∀ v v' j, j ≠ i → κ v j = κ v' j) (b c : ℤ)
    (hb : QD.Lib.ReconBoxes.Good a t n L (κ b)) (hc : QD.Lib.ReconBoxes.Good a t n L (κ c)) (rest : List Site) :
    pathB (cubeBox a n t L) p (κ b :: ((stepValues b c).map κ ++ rest)) =
      mean V (cubeBox a n t L (κ c)) - mean V (cubeBox a n t L (κ b)) +
        pathB (cubeBox a n t L) p (κ c :: rest) := by
  have hgood : ∀ v, min b c ≤ v → v ≤ max b c → QD.Lib.ReconBoxes.Good a t n L (κ v) := by
    intro v h1 h2 j
    rcases eq_or_ne j i with rfl | hj
    · have h3 := hb j
      have h4 := hc j
      rw [hκ] at h3 h4 ⊢
      exact ⟨by omega, by omega⟩
    · rw [hother v b j hj]
      exact hb j
  have hstep : ∀ v, min b c ≤ v → v + 1 ≤ max b c →
      adjacentB (cubeBox a n t L (κ v)) (cubeBox a n t L (κ (v + 1))) p =
        mean V (cubeBox a n t L (κ (v + 1))) - mean V (cubeBox a n t L (κ v)) := by
    intro v h1 h2
    have g1 := hgood v h1 (by omega)
    have g2 := hgood (v + 1) (by omega) h2
    refine adjacentB_eq hp (Finset.union_subset (cubeBox_subset a t n L hL _) (cubeBox_subset a t n L hL _))
      (isBox_union a t n L hL hn g1 g2 (i := i) (by rw [hκ, hκ]) fun j hj => hother _ _ j hj)
      (nonempty_cubeBox a t n L hL hn g1) (nonempty_cubeBox a t n L hL hn g2)
  have hsteps : stepValues b c = if b ≤ c then (List.range (c - b).toNat).map fun s => b + s + 1
      else (List.range (b - c).toNat).map fun s => b - s - 1 :=
    rfl
  rw [hsteps]
  simp only [List.pure_def, List.bind_eq_flatMap, ← List.map_eq_flatMap]
  split_ifs with h
  · have hN : b + ((c - b).toNat : ℤ) = c := by omega
    have := pathB_range (p := p) (cubeBox a n t L) (fun m => mean V (cubeBox a n t L m))
      (fun s : ℕ => κ (b + s)) (c - b).toNat rest fun s hs => by
        rw [Nat.cast_add_one, ← add_assoc]
        exact hstep _ (by omega) (by omega)
    simpa only [Nat.cast_add_one, Nat.cast_zero, add_zero, hN, List.map_map, Function.comp_def, ← add_assoc]
      using this
  · have hN : b - ((b - c).toNat : ℤ) = c := by omega
    have hsub : ∀ s : ℕ, b - ((s + 1 : ℕ) : ℤ) = b - s - 1 := fun s => by omega
    have := pathB_range (p := p) (cubeBox a n t L) (fun m => mean V (cubeBox a n t L m))
      (fun s : ℕ => κ (b - s)) (b - c).toNat rest fun s hs => by
        have h1 := hstep (b - s - 1) (by omega) (by omega)
        rw [sub_add_cancel] at h1
        rw [hsub, adjacentB_swap, h1, neg_sub]
    simpa only [hsub, Nat.cast_zero, sub_zero, hN, List.map_map, Function.comp_def] using this

private lemma pathB_boxPath (hL : 0 < L) (hn : 1 ≤ n)
    (hp : ∀ x i, x ∈ cube a n → x + coordVec i ∈ cube a n → p x (some i) = V (x + coordVec i) - V x)
    {m m' : Site} (hm : QD.Lib.ReconBoxes.Good a t n L m) (hm' : QD.Lib.ReconBoxes.Good a t n L m') :
    pathB (cubeBox a n t L) p (boxPath m m') =
      mean V (cubeBox a n t L m') - mean V (cubeBox a n t L m) := by
  have e0 : (![m 0, m 1, m 2] : Site) = m := by
    funext j
    fin_cases j <;> rfl
  have e3 : (![m' 0, m' 1, m' 2] : Site) = m' := by
    funext j
    fin_cases j <;> rfl
  have g1 : QD.Lib.ReconBoxes.Good a t n L ![m' 0, m 1, m 2] := fun j => by
    fin_cases j
    exacts [hm' 0, hm 1, hm 2]
  have g2 : QD.Lib.ReconBoxes.Good a t n L ![m' 0, m' 1, m 2] := fun j => by
    fin_cases j
    exacts [hm' 0, hm' 1, hm 2]
  have h0 := pathB_line hL hn hp 0 (fun v => ![v, m 1, m 2]) (fun _ => rfl)
    (fun v v' j hj => by fin_cases j <;> first | exact absurd rfl hj | rfl) (m 0) (m' 0) (e0.symm ▸ hm) g1
  have h1 := pathB_line hL hn hp 1 (fun v => ![m' 0, v, m 2]) (fun _ => rfl)
    (fun v v' j hj => by fin_cases j <;> first | exact absurd rfl hj | rfl) (m 1) (m' 1) g1 g2
  have h2 := pathB_line hL hn hp 2 (fun v => ![m' 0, m' 1, v]) (fun _ => rfl)
    (fun v v' j hj => by fin_cases j <;> first | exact absurd rfl hj | rfl) (m 2) (m' 2) g2 (e3.symm ▸ hm') []
  have hpath : boxPath m m' = m :: ((stepValues (m 0) (m' 0)).map (fun v => ![v, m 1, m 2]) ++
      ((stepValues (m 1) (m' 1)).map (fun v => ![m' 0, v, m 2]) ++
        ((stepValues (m 2) (m' 2)).map (fun v => ![m' 0, m' 1, v]) ++ []))) := by
    rw [List.append_nil, ← List.append_assoc]
    rfl
  simp only [e0] at h0
  simp only [e3] at h2
  rw [hpath, h0, h1, h2, pathB_single]
  ring

private lemma reconB_eq (hL : 0 < L) (hn : 1 ≤ n)
    (hp : ∀ x i, x ∈ cube a n → x + coordVec i ∈ cube a n → p x (some i) = V (x + coordVec i) - V x)
    {m m' : Site} (hm : QD.Lib.ReconBoxes.Good a t n L m) (hm' : QD.Lib.ReconBoxes.Good a t n L m') :
    reconB (cubeBox a n t L) p m m' = mean V (cubeBox a n t L m') - mean V (cubeBox a n t L m) := by
  have h : reconB (cubeBox a n t L) p m m' = if m = m' then 0
      else if LexLT m m' then pathB (cubeBox a n t L) p (boxPath m m')
      else pathB (cubeBox a n t L) p (boxPath m' m).reverse := rfl
  rw [h]
  split_ifs with h1 h2
  · rw [h1, sub_self]
  · exact pathB_boxPath hL hn hp hm hm'
  · rw [pathB_reverse, pathB_boxPath hL hn hp hm' hm, neg_sub]

/-! ### The identity -/

/-- The decomposition into cell means of a symmetric form with zero row sums. -/
private lemma sum_form_eq {α : Type*} (s : Finset α) (R : α → α → ℝ) (u c : α → ℝ) (hsym : ∀ x y, R x y = R y x)
    (hrow : ∀ x ∈ s, ∑ y ∈ s, R x y = 0) :
    ∑ x ∈ s, ∑ y ∈ s, ((u x - c x) * R x y * (u y - c y) + 2 * (c y - c x) * ((u x - c x) * R x y)
      - 1 / 2 * (c y - c x) ^ 2 * R x y) = ∑ x ∈ s, ∑ y ∈ s, u x * R x y * u y := by
  set h : α → α → ℝ := fun x y => c y * (u x - c x) * R x y with hh
  set α' : α → ℝ := fun x => 2 * c x * (u x - c x) + c x ^ 2 / 2 with hα
  have hsplit : ∀ x y, (u x - c x) * R x y * (u y - c y) + 2 * (c y - c x) * ((u x - c x) * R x y)
      - 1 / 2 * (c y - c x) ^ 2 * R x y =
        u x * R x y * u y + (h x y - h y x) - α' x * R x y - c y ^ 2 / 2 * R y x := by
    intro x y
    simp only [hh, hα, hsym y x]
    ring
  have h1 : ∑ x ∈ s, ∑ y ∈ s, (h x y - h y x) = 0 := by
    simp_rw [Finset.sum_sub_distrib]
    rw [sub_eq_zero]
    exact Finset.sum_comm
  have h2 : ∑ x ∈ s, ∑ y ∈ s, α' x * R x y = 0 :=
    Finset.sum_eq_zero fun x hx => by rw [← Finset.mul_sum, hrow x hx, mul_zero]
  have h3 : ∑ x ∈ s, ∑ y ∈ s, c y ^ 2 / 2 * R y x = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun y hy => by rw [← Finset.mul_sum, hrow y hy, mul_zero]
  simp_rw [hsplit]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_sub_distrib] at h1
  rw [h1, h2, h3]
  ring

/-- **Claim `MeansClaim`**, §16.3. -/
theorem proof : QD.MeansClaim.Stmt := by
  intro J hJ a t n
  dsimp only
  intro R hR hR1 v w
  set p : EdgeScalarField Site := fun x c =>
    match c with
    | some i => if x ∈ cube a n ∧ x + coordVec i ∈ cube a n then
        siteValue v (x + coordVec i) - siteValue v x else 0
    | none => siteValue w x with hpdef
  set L := ⌈J⌉₊ with hLdef
  have hL : 0 < L := Nat.ceil_pos.2 (zero_lt_one.trans_le hJ)
  have hp : ∀ x i, x ∈ cube a n → x + coordVec i ∈ cube a n →
      p x (some i) = siteValue v (x + coordVec i) - siteValue v x :=
    fun x i h1 h2 => ite_eq_left ⟨h1, h2⟩
  set u := v + J • w with hu
  set Rs := matOnSites R with hRs
  have hsv : ∀ (f : cube a n → ℝ) (x : cube a n), siteValue f x.1 = f x := fun f x => dite_eq_left x.2
  have hRR : ∀ x y : cube a n, Rs x.1 y.1 = R x y := fun x y => (dite_eq_left x.2).trans (dite_eq_left y.2)
  have hsym : ∀ x y, Rs x y = Rs y x := by
    intro x y
    by_cases hx : x ∈ cube a n
    · by_cases hy : y ∈ cube a n
      · rw [hRR ⟨x, hx⟩ ⟨y, hy⟩, hRR ⟨y, hy⟩ ⟨x, hx⟩]
        exact (hR.apply _ _).symm
      · have h1 : Rs x y = 0 := (dite_eq_left hx).trans (dite_eq_right hy)
        have h2 : Rs y x = 0 := dite_eq_right hy
        rw [h1, h2]
    · have h1 : Rs x y = 0 := dite_eq_right hx
      by_cases hy : y ∈ cube a n
      · have h2 : Rs y x = 0 := (dite_eq_left hy).trans (dite_eq_right hx)
        rw [h1, h2]
      · have h2 : Rs y x = 0 := dite_eq_right hy
        rw [h1, h2]
  have hrow : ∀ x ∈ cube a n, ∑ y ∈ cube a n, Rs x y = 0 := by
    intro x hx
    have h := congrFun hR1 ⟨x, hx⟩
    simp only [Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply] at h
    rw [← Finset.sum_coe_sort (cube a n)]
    simp_rw [hRR ⟨x, hx⟩]
    exact h
  -- the left side as a sum over sites
  have hlhs : u ⬝ᵥ (R *ᵥ u) = ∑ x ∈ cube a n, ∑ y ∈ cube a n, siteValue u x * Rs x y * siteValue u y := by
    rw [← Finset.sum_coe_sort (cube a n)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_coe_sort (cube a n), Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hsv, hsv, hRR, mul_assoc]
  set ix : Site → Site := fun x i => sideIndex (a i) (t i) n L (x i) with hix
  set c : Site → ℝ := fun m => mean (siteValue v) (cubeBox a n t L m) with hc
  set F : Site → Site → ℝ := fun x y =>
    (siteValue u x - c (ix x)) * Rs x y * (siteValue u y - c (ix y)) +
      2 * (c (ix y) - c (ix x)) * ((siteValue u x - c (ix x)) * Rs x y) -
      1 / 2 * (c (ix y) - c (ix x)) ^ 2 * Rs x y with hF
  have hfib : ∀ m, cubeBox a n t L m = (cube a n).filter fun x => ix x = m := by
    intro m
    ext x
    rw [mem_cubeBox a t n L hL, Finset.mem_filter, eq_comm (a := m)]
  -- each term
  have hterm : ∀ m m', meansTerm J (cubeBox a n t L) Rs p m m' =
      ∑ x ∈ cubeBox a n t L m, ∑ y ∈ cubeBox a n t L m', F x y := by
    intro m m'
    have hdef : meansTerm J (cubeBox a n t L) Rs p m m' =
        (∑ x ∈ cubeBox a n t L m, ∑ y ∈ cubeBox a n t L m',
          reconU J (cubeBox a n t L m) p x * Rs x y * reconU J (cubeBox a n t L m') p y) +
        2 * reconB (cubeBox a n t L) p m m' * (∑ x ∈ cubeBox a n t L m, ∑ y ∈ cubeBox a n t L m',
          reconU J (cubeBox a n t L m) p x * Rs x y) -
        (1 / 2) * reconB (cubeBox a n t L) p m m' ^ 2 *
          (∑ x ∈ cubeBox a n t L m, ∑ y ∈ cubeBox a n t L m', Rs x y) := rfl
    rcases (cubeBox a n t L m).eq_empty_or_nonempty with h | ⟨x₀, hx₀⟩
    · rw [hdef]
      simp [h]
    rcases (cubeBox a n t L m').eq_empty_or_nonempty with h' | ⟨y₀, hy₀⟩
    · rw [hdef]
      simp [h']
    obtain ⟨hn, hm⟩ := good_of_mem a t n L hL hx₀
    obtain ⟨-, hm'⟩ := good_of_mem a t n L hL hy₀
    have hU : ∀ k, QD.Lib.ReconBoxes.Good a t n L k → ∀ x ∈ cubeBox a n t L k,
        reconU J (cubeBox a n t L k) p x = siteValue u x - c (ix x) := by
      intro k hk x hx
      obtain ⟨hxΛ, hxk⟩ := (mem_cubeBox a t n L hL k x).1 hx
      have h1 : siteValue u x = siteValue v x + J * siteValue w x := by
        rw [hsv u ⟨x, hxΛ⟩, hsv v ⟨x, hxΛ⟩, hsv w ⟨x, hxΛ⟩]
        rfl
      have h2 : p x none = siteValue w x := rfl
      have h3 : ix x = k := hxk.symm
      rw [reconU_eq J hp (cubeBox_subset a t n L hL k) (isBox_cubeBox a t n L hL hn hk) hx, h1, h2, h3]
    have hB : reconB (cubeBox a n t L) p m m' = c m' - c m := reconB_eq hL hn hp hm hm'
    rw [hdef]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
    have h1 : ix x = m := ((mem_cubeBox a t n L hL m x).1 hx).2.symm
    have h2 : ix y = m' := ((mem_cubeBox a t n L hL m' y).1 hy).2.symm
    rw [hU m hm x hx, hU m' hm' y hy, hB]
    simp only [hF, h1, h2]
  -- the sum over the pairs of boxes
  set I := (cube a n).image ix with hI
  have hsupp : Function.support (fun mm : Site × Site => meansTerm J (cubeBox a n t L) Rs p mm.1 mm.2) ⊆
      ↑(I ×ˢ I) := by
    intro mm hmm
    have hne : ∀ m, (cubeBox a n t L m).Nonempty → m ∈ I := by
      rintro m ⟨x, hx⟩
      obtain ⟨hxΛ, hxm⟩ := (mem_cubeBox a t n L hL m x).1 hx
      exact Finset.mem_image.2 ⟨x, hxΛ, hxm.symm⟩
    rw [Function.mem_support, hterm] at hmm
    obtain ⟨x, hx, hx'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hmm
    obtain ⟨y, hy, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx'
    exact Finset.mem_coe.2 (Finset.mem_product.2 ⟨hne _ ⟨x, hx⟩, hne _ ⟨y, hy⟩⟩)
  have hmaps : ∀ x ∈ cube a n, ix x ∈ I := fun x hx => Finset.mem_image_of_mem ix hx
  have hrhs : ∑ᶠ mm : Site × Site, meansTerm J (cubeBox a n t L) Rs p mm.1 mm.2 =
      ∑ x ∈ cube a n, ∑ y ∈ cube a n, F x y := by
    rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_product]
    simp_rw [hterm, hfib]
    rw [← Finset.sum_fiberwise_of_maps_to hmaps fun x => ∑ y ∈ cube a n, F x y]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    exact Finset.sum_fiberwise_of_maps_to hmaps fun y => F x y
  exact (hlhs.trans (sum_form_eq (cube a n) Rs (siteValue u) (fun x => c (ix x)) hsym hrow).symm).trans hrhs.symm

end QD.MeansClaim
