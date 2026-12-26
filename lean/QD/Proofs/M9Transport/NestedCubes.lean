module

public import QD.Proofs.M9Transport.Coupling
public import QD.Defs.M8.Count

/-!
# Lemma 14.8, Step 2: the nested cubes

"Take nested intervals centered at `x₀` and shifted inwards at physical faces, so the distance of `Q` to each artificial face
is at least a quarter of the corresponding side."

In each coordinate the cube `Λ = cube a n` is `{a + 1, …, a + n}` and `Q` lies in `{u, …, u + w - 1}`. The interval of `k`
sites is centered at `u + ⌊w/2⌋` and clamped into `{a + 1, …, a + n}`: its left end is
`nestLo = max (a + 1) (min (u + ⌊w/2⌋ - ⌊k/2⌋) (a + n + 1 - k))`. Both ends move outwards as `k` grows (`nestCube_mono`),
the side `n` gives `Λ` (`nestCube_self`), the intervals contain `Q` once `w ≤ k` (`mem_nestCube`), and a site next to the
new part of a larger cube is at distance at least `⌊k/2⌋ - w - 1` from `Q` (`le_supDist_of_mem_faceSites`).
-/

@[expose] public section

namespace QD.M9Transport

/-- The left end of the interval of `k` sites of the nested family in one coordinate. -/
def nestLo (a u : ℤ) (n w k : ℕ) : ℤ :=
  max (a + 1) (min (u + ((w / 2 : ℕ) : ℤ) - ((k / 2 : ℕ) : ℤ)) (a + n + 1 - k))

/-- The nested cube of side `k` (proof of Lemma 14.8), centered at the box `∏ [uᵢ, uᵢ + w)` and clamped into
`cube a n`. -/
def nestCube (a u : Fin 3 → ℤ) (n w k : ℕ) : Finset (Fin 3 → ℤ) :=
  cube (fun i => nestLo (a i) (u i) n w k - 1) k

lemma mem_cube_iff {b : Fin 3 → ℤ} {k : ℕ} {x : Fin 3 → ℤ} : x ∈ cube b k ↔ ∀ i, b i + 1 ≤ x i ∧ x i ≤ b i + k := by
  simp only [cube, box, Finset.mem_Icc, Pi.le_def, forall_and]

lemma isCubeOfSide_nestCube (a u : Fin 3 → ℤ) (n w k : ℕ) : IsCubeOfSide (nestCube a u n w k) k := ⟨_, rfl⟩

lemma nestLo_mono {a u : ℤ} {n w k k' : ℕ} (hk : k ≤ k') :
    nestLo a u n w k' ≤ nestLo a u n w k ∧ nestLo a u n w k + k ≤ nestLo a u n w k' + k' := by
  unfold nestLo
  have : k / 2 ≤ k' / 2 := Nat.div_le_div_right hk
  have : k - k / 2 ≤ k' - k' / 2 := by omega
  constructor <;> omega

/-- The cubes are nested. -/
lemma nestCube_mono (a u : Fin 3 → ℤ) {n w k k' : ℕ} (hk : k ≤ k') : nestCube a u n w k ⊆ nestCube a u n w k' := by
  intro x hx
  rw [nestCube, mem_cube_iff] at hx ⊢
  intro i
  have := nestLo_mono (a := a i) (u := u i) (n := n) (w := w) hk
  have := hx i
  constructor <;> omega

/-- The cube of side `n` is `cube a n`. -/
lemma nestCube_self (a u : Fin 3 → ℤ) (n w : ℕ) : nestCube a u n w n = cube a n := by
  rw [nestCube]
  congr 1
  funext i
  unfold nestLo
  omega

lemma nestCube_subset_cube (a u : Fin 3 → ℤ) {n w k : ℕ} (hk : k ≤ n) : nestCube a u n w k ⊆ cube a n :=
  (nestCube_mono a u hk).trans (nestCube_self a u n w).le

/-- The box `∏ [uᵢ, uᵢ + w)` lies in every nested cube of side `k ≥ w`. -/
lemma mem_nestCube {a u : Fin 3 → ℤ} {n w k : ℕ} (hw : w ≤ k) (hu : ∀ i, a i + 1 ≤ u i ∧ u i + w ≤ a i + n + 1)
    {y : Fin 3 → ℤ} (hy : ∀ i, u i ≤ y i ∧ y i < u i + w) : y ∈ nestCube a u n w k := by
  rw [nestCube, mem_cube_iff]
  intro i
  have := hu i
  have := hy i
  have : w / 2 ≤ k / 2 := Nat.div_le_div_right hw
  unfold nestLo
  constructor <;> omega

lemma natAbs_le_supDist (x y : Fin 3 → ℤ) (i : Fin 3) : (x i - y i).natAbs ≤ supDist x y :=
  Finset.le_sup (f := fun i => (x i - y i).natAbs) (Finset.mem_univ i)

/-- **The distance to the artificial faces** (proof of Lemma 14.8): a site of the cube of side `k` next to the new part
of the cube
of side `k' ≤ n` is at distance at least `⌊k/2⌋ - w - 1` from every site of the box `∏ [uᵢ, uᵢ + w)`. -/
lemma le_supDist_of_mem_faceSites {a u : Fin 3 → ℤ} {n w k k' : ℕ} (hk : k ≤ k') (hk' : k' ≤ n)
    (hu : ∀ i, a i + 1 ≤ u i ∧ u i + w ≤ a i + n + 1) {v : Fin 3 → ℤ}
    (hv : v ∈ faceSites (nestCube a u n w k) (nestCube a u n w k')) {y : Fin 3 → ℤ}
    (hy : ∀ i, u i ≤ y i ∧ y i < u i + w) : ((k / 2 : ℕ) : ℤ) - w - 1 ≤ (supDist v y : ℤ) := by
  obtain ⟨hvs, x, hx, hnn⟩ := mem_faceSites.1 hv
  obtain ⟨hxb, hxs⟩ := Finset.mem_sdiff.1 hx
  rw [nestCube, mem_cube_iff] at hvs hxb hxs
  push Not at hxs
  have hall : ∀ i, (x i - v i).natAbs ≤ 1 := fun i => by
    rw [← hnn]
    exact Finset.single_le_sum (f := fun j => (x j - v j).natAbs) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  by_contra hlt
  push Not at hlt
  obtain ⟨i, hi⟩ : ∃ i, ¬ ((nestLo (a i) (u i) n w k - 1) + 1 ≤ x i ∧ x i ≤ (nestLo (a i) (u i) n w k - 1) + k) := by
    by_contra hno
    push Not at hno
    obtain ⟨j, hj⟩ := hxs
    exact absurd (hno j).2 (not_le.2 (hj (hno j).1))
  have h1 := hall i
  have h2 := hvs i
  have h3 := hxb i
  have h4 := hy i
  have h5 := hu i
  have h6 : ((v i - y i).natAbs : ℤ) ≤ supDist v y := by exact_mod_cast natAbs_le_supDist v y i
  have h7 : k / 2 ≤ k' / 2 := Nat.div_le_div_right hk
  unfold nestLo at hi h2 h3
  omega

/-- The distance bound in real form: at least `k/2 - w - 2`. -/
lemma le_supDist_of_mem_faceSites' {a u : Fin 3 → ℤ} {n w k k' : ℕ} (hk : k ≤ k') (hk' : k' ≤ n)
    (hu : ∀ i, a i + 1 ≤ u i ∧ u i + w ≤ a i + n + 1) {v : Fin 3 → ℤ}
    (hv : v ∈ faceSites (nestCube a u n w k) (nestCube a u n w k')) {y : Fin 3 → ℤ}
    (hy : ∀ i, u i ≤ y i ∧ y i < u i + w) : (k : ℝ) / 2 - w - 2 ≤ (supDist v y : ℝ) := by
  have h := le_supDist_of_mem_faceSites hk hk' hu hv hy
  have h2 : (k : ℤ) ≤ 2 * ((k / 2 : ℕ) : ℤ) + 1 := by omega
  have h3 : (k : ℝ) ≤ 2 * ((k / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h2
  have h4 : ((k / 2 : ℕ) : ℝ) - w - 1 ≤ (supDist v y : ℝ) := by exact_mod_cast h
  linarith

/-- The inward cube `Q = orientedBox x₀ σ 0 n_obs ⊆ cube a n` lies in the box `∏ [uᵢ, uᵢ + n_obs)` with
`uᵢ = x₀ᵢ` or `x₀ᵢ - n_obs + 1`, which lies in `cube a n`. -/
lemma exists_box_of_orientedBox {a x₀ σ : Fin 3 → ℤ} {n nobs : ℕ} (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (hnobs : 1 ≤ nobs)
    (hQ : M8.orientedBox x₀ σ 0 nobs ⊆ cube a n) :
    ∃ u : Fin 3 → ℤ, (∀ i, a i + 1 ≤ u i ∧ u i + nobs ≤ a i + n + 1) ∧
      ∀ y ∈ M8.orientedBox x₀ σ 0 nobs, ∀ i, u i ≤ y i ∧ y i < u i + nobs := by
  have hcorner : ∀ t : ℕ, t < nobs → (fun i => x₀ i + σ i * ((0 + t : ℕ) : ℤ)) ∈ cube a n := fun t ht =>
    hQ (Finset.mem_image.2 ⟨fun _ => t, Fintype.mem_piFinset.2 fun _ => Finset.mem_range.2 ht, rfl⟩)
  have h0 := mem_cube_iff.1 (hcorner 0 hnobs)
  have h1 := mem_cube_iff.1 (hcorner (nobs - 1) (by omega))
  refine ⟨fun i => if σ i = 1 then x₀ i else x₀ i - nobs + 1, fun i => ?_, fun y hy i => ?_⟩
  · have := h0 i
    have := h1 i
    rcases hσ i with h | h <;> simp only [h, ite_true, ite_false, show (-1 : ℤ) ≠ 1 by norm_num] at * <;>
      push_cast at * <;> omega
  · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hy
    have := Finset.mem_range.1 (Fintype.mem_piFinset.1 ht i)
    rcases hσ i with h | h <;> simp only [h, ite_true, ite_false, Pi.zero_apply, zero_add,
      show (-1 : ℤ) ≠ 1 by norm_num] <;> omega

end QD.M9Transport
