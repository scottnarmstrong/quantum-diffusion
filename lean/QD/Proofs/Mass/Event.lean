module

public import QD.Defs.M14.Shells
public import QD.Defs.Setting.Boundary
public import QD.Proofs.Mass.Analytic
public import QD.Lib.BranchRegularity.ClosedBounds
public import QD.Proofs.Mass.Spectral

/-!
# The shell bounds at one centre are a universally measurable property of the matrix

On the good matrices, "`Y = [Im G](λ+i0)` exists and satisfies the shell bounds on the interval" is rewritten as: countably many
Borel conditions and "for all `λ` in the interval" of a Borel condition in `(H, λ)`, whose failure set is analytic. The paper
leaves this measurability implicit; Corollary 19.5 needs it to integrate over the random conductance field.
-/

@[expose] public section

open MeasureTheory Filter Topology UnboundedSpectral
open scoped InnerProductSpace ComplexConjugate ENNReal Matrix ComplexOrder

namespace QD.Mass

open QD.Lib.ResolventLimit

variable {M : ℕ} (x₀ : Site) (l : ℕ) (K a b : ℝ)

/-- The orbitals of the sites of `𝖢⁺`. -/
abbrev Plus (M : ℕ) (x₀ : Site) (l : ℕ) : Type :=
  shellBall x₀ (l + 1) × Fin M

/-- The lattice index of an orbital of `𝖢⁺`. -/
def idx {x₀ : Site} {l : ℕ} (p : Plus M x₀ l) : Site × Fin M :=
  (p.1.1, p.2)

/-- The resolvent `G(s + iη)` on `𝖢⁺`, as a function of the matrix. -/
noncomputable def green (h : Mat M) (s η : ℝ) : Matrix (Plus M x₀ l) (Plus M x₀ l) ℂ :=
  Matrix.of fun p q => res (uhp s η) (idx p) (idx q) h

/-- `(L - L^*)/(2i)`. -/
noncomputable def imPart (L : Matrix (Plus M x₀ l) (Plus M x₀ l) ℂ) : Matrix (Plus M x₀ l) (Plus M x₀ l) ℂ :=
  fun p q => (2 * Complex.I)⁻¹ * (L p q - star (L q p))

/-- The candidate for `Y(s) = [Im G](s+i0)`. -/
noncomputable def bdry (h : Mat M) (s : ℝ) : Matrix (Plus M x₀ l) (Plus M x₀ l) ℂ :=
  imPart x₀ l (Matrix.of fun p q => limUnder atTop fun n => green x₀ l h s (height n) p q)

/-- The Cauchy criterion at rational heights for the boundary values. -/
def CauchyAt (h : Mat M) (s : ℝ) : Prop :=
  ∀ p q : Plus M x₀ l, ∀ n : ℕ, ∃ m : ℕ, ∀ u v : ℚ, 0 < (u : ℝ) → (u : ℝ) < height m → 0 < (v : ℝ) → (v : ℝ) < height m →
    ‖green x₀ l h s u p q - green x₀ l h s v p q‖ ≤ height n

/-- The clauses of the shell bounds at one energy. -/
def CondAt (h : Mat M) (s : ℝ) : Prop :=
  IsUnit (ballMatrix h x₀ l (s : ℂ)) ∧ matOpNorm (ballMatrix h x₀ l (s : ℂ))⁻¹ ≤ K ∧ CauchyAt x₀ l h s ∧
    (bdry x₀ l h s).PosSemidef ∧ matOpNorm (bdry x₀ l h s) ≤ K ∧
    ((shellLoad h x₀ l)ᴴ * bdry x₀ l h s * shellLoad h x₀ l - ((K⁻¹ : ℝ) : ℂ) • 1).PosSemidef

/-- The clauses of the shell bounds which do not involve the energy. -/
def NormClauses (h : Mat M) : Prop :=
  matOpNorm (matCompress h (shellBall x₀ (l + 1)) (shellBall x₀ (l + 1))) ≤ K ∧
    ∀ k : ℕ, k < l → ∀ u : shellSet x₀ k × Fin M → ℂ,
      K⁻¹ * vecNorm2 u ≤ vecNorm2 (matCompress h (shellSet x₀ (k + 1)) (shellSet x₀ k) *ᵥ u)

/-- The coefficient vector `δ_p + κ δ_q`. -/
noncomputable def coef (p q : Plus M x₀ l) (κ : ℂ) : Plus M x₀ l → ℂ :=
  Pi.single p 1 + κ • Pi.single q 1

/-- The density of the spectral measure of `e_p + κ e_q` predicted by `Y`. -/
noncomputable def dens (p q : Plus M x₀ l) (κ : ℂ) (h : Mat M) (s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.pi⁻¹ * (star (coef x₀ l p q κ) ⬝ᵥ (bdry x₀ l h s *ᵥ coef x₀ l p q κ)).re)

/-- The spectral measure identity at `e_p + κ e_q`, on a countable family of sets. -/
def MeasureClause (p q : Plus M x₀ l) (κ : ℂ) (h : Mat M) : Prop :=
  (∀ r : ℚ, specMeas (psi (idx p) (idx q) κ) h (Set.Iic (r : ℝ) ∩ Set.Icc a b) =
      ∫⁻ s in Set.Iic (r : ℝ) ∩ Set.Icc a b, dens x₀ l p q κ h s) ∧
    specMeas (psi (idx p) (idx q) κ) h (Set.Icc a b) = ∫⁻ s in Set.Icc a b, dens x₀ l p q κ h s

/-- The four phases of the polarization identity. -/
noncomputable def phases : Finset ℂ :=
  {1, -1, Complex.I, -Complex.I}

/-- **The universally measurable form of the shell bounds** at `x₀` on `[a, b]`. -/
def shellEvent (M : ℕ) : Set (Mat M) :=
  {h | QD.Lib.ResolventLimit.Good h ∧ NormClauses x₀ l K h ∧ (∀ s ∈ Set.Icc a b, CondAt x₀ l K h s) ∧
    ∀ p q : Plus M x₀ l, ∀ κ ∈ phases, MeasureClause x₀ l a b p q κ h}

/-- Polarization over the four phases. -/
lemma sum_phases (f : ℂ → ℂ) : ∑ κ ∈ phases, conj κ * f κ =
    f 1 - f (-1) - Complex.I * f Complex.I + Complex.I * f (-Complex.I) := by
  have h1 : (1 : ℂ) ≠ -1 := by norm_num
  have h2 : (1 : ℂ) ≠ Complex.I := fun h => by simpa using congrArg Complex.im h
  have h3 : (1 : ℂ) ≠ -Complex.I := fun h => by simpa using congrArg Complex.im h
  have h4 : (-1 : ℂ) ≠ Complex.I := fun h => by simpa using congrArg Complex.im h
  have h5 : (-1 : ℂ) ≠ -Complex.I := fun h => by simpa using congrArg Complex.im h
  have h6 : Complex.I ≠ -Complex.I := fun h => by
    have := congrArg Complex.im h
    norm_num at this
  rw [phases, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · simp only [map_one, map_neg, Complex.conj_I]
    ring
  · simpa using h6
  · simp [h4, h5]
  · simp [h1, h2, h3]

lemma inner_polar (T : Hil M →L[ℂ] Hil M) (u v : Site × Fin M) :
    ⟪basisVec u.1 u.2, T (basisVec v.1 v.2)⟫_ℂ = 4⁻¹ * ∑ κ ∈ phases, conj κ * ⟪psi u v κ, T (psi u v κ)⟫_ℂ := by
  rw [sum_phases]
  simp only [psi, map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, map_neg,
    map_one, Complex.conj_I]
  linear_combination (⟪basisVec u.1 u.2, T (basisVec v.1 v.2)⟫_ℂ / 2 -
    ⟪basisVec v.1 v.2, T (basisVec u.1 u.2)⟫_ℂ / 2) * Complex.I_sq

lemma extendCubeVec_coef (p q : Plus M x₀ l) (κ : ℂ) :
    extendCubeVec (coef x₀ l p q κ) = psi (idx p) (idx q) κ := by
  have h : ∀ r : Plus M x₀ l, ∑ t : Plus M x₀ l, (Pi.single r (1 : ℂ) : Plus M x₀ l → ℂ) t • basisVec t.1.1 t.2 =
      basisVec (idx r).1 (idx r).2 := by
    intro r
    rw [Finset.sum_eq_single r (fun t _ ht => by rw [Pi.single_eq_of_ne ht, zero_smul])
      (fun hr => absurd (Finset.mem_univ _) hr), Pi.single_eq_same, one_smul]
    rfl
  simp only [extendCubeVec, coef, psi, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
    Finset.sum_add_distrib, ← Finset.smul_sum, h]

/-- Sesquilinear expansion of a matrix element between extensions by zero. -/
lemma inner_extendCubeVec (T : Hil M →L[ℂ] Hil M) (v v' : Plus M x₀ l → ℂ) :
    ⟪extendCubeVec v, T (extendCubeVec v')⟫_ℂ =
      ∑ p, ∑ q, conj (v p) * v' q * ⟪basisVec (idx p).1 (idx p).2, T (basisVec (idx q).1 (idx q).2)⟫_ℂ := by
  rw [extendCubeVec, extendCubeVec, sum_inner]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_sum, inner_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_smul, inner_smul_left, inner_smul_right, mul_assoc]
  rfl

/-- The polarization identity for the matrix elements of `Y`. -/
lemma entry_polar (Y : Matrix (Plus M x₀ l) (Plus M x₀ l) ℂ) (p q : Plus M x₀ l) :
    4⁻¹ * ∑ κ ∈ phases, conj κ * (star (coef x₀ l p q κ) ⬝ᵥ (Y *ᵥ coef x₀ l p q κ)) = Y p q := by
  have h : ∀ κ : ℂ, star (coef x₀ l p q κ) ⬝ᵥ (Y *ᵥ coef x₀ l p q κ) =
      Y p p + κ * Y p q + conj κ * Y q p + conj κ * κ * Y q q := by
    intro κ
    have e : star (coef x₀ l p q κ) = Pi.single p 1 + conj κ • Pi.single q 1 := by
      simp [coef]
    rw [e, coef]
    simp only [add_dotProduct, smul_dotProduct, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
      dotProduct_smul, single_one_dotProduct, Matrix.mulVec_single_one, smul_eq_mul, Matrix.col_apply]
    ring
  rw [sum_phases]
  simp only [h, map_one, map_neg, Complex.conj_I]
  linear_combination (-(Y p q / 2) + Y q p / 2) * Complex.I_sq

/-- The resolvent entry through the spectral measures. -/
lemma res_polar {h : Mat M} (g : QD.Lib.ResolventLimit.Good h) {z : ℂ} (hz : z.im ≠ 0) (u v : Site × Fin M) :
    res z u v h = 4⁻¹ * ∑ κ ∈ phases, conj κ * ∫ t, ((t : ℂ) - z)⁻¹ ∂(specMeas (psi u v κ) h) := by
  have hΦ := Classical.choose_spec g.exists_calculus
  rw [res_eq g hΦ hz, inner_polar]
  refine congrArg _ (Finset.sum_congr rfl fun κ _ => ?_)
  rw [integral_inv_specMeas g _ _ _ hz, quadRes_eq g hΦ hz]

lemma continuousOn_green {h : Mat M} (g : QD.Lib.ResolventLimit.Good h) (s : ℝ) (p q : Plus M x₀ l) :
    ContinuousOn (fun η => green x₀ l h s η p q) (Set.Ioi 0) := by
  have hc : ∀ κ : ℂ, ContinuousOn
      (fun η => ∫ t, ((t : ℂ) - uhp s η)⁻¹ ∂(specMeas (psi (idx p) (idx q) κ) h)) (Set.Ioi 0) := by
    intro κ η (hη : 0 < η)
    refine (continuousAt_of_dominated (bound := fun _ => (η / 2)⁻¹) ?_ ?_ (integrable_const _) ?_).continuousWithinAt
    · exact Eventually.of_forall fun x => (measurable_inv_sub _).aestronglyMeasurable
    · filter_upwards [lt_mem_nhds (half_lt_self hη)] with x hx
      refine ae_of_all _ fun t => (norm_inv_sub_uhp_le t s ((half_pos hη).trans hx)).trans ?_
      exact inv_anti₀ (half_pos hη) hx.le
    · refine ae_of_all _ fun t => ?_
      have hne : (t : ℂ) - uhp s η ≠ 0 := fun h0 => by
        have := congrArg Complex.im h0
        simp [uhp] at this
        exact hη.ne' this
      unfold uhp at hne ⊢
      exact ContinuousAt.inv₀ (by fun_prop) hne
  have e : Set.EqOn (fun η => green x₀ l h s η p q) (fun η => 4⁻¹ * ∑ κ ∈ phases,
      conj κ * ∫ t, ((t : ℂ) - uhp s η)⁻¹ ∂(specMeas (psi (idx p) (idx q) κ) h)) (Set.Ioi 0) := by
    intro η (hη : 0 < η)
    exact res_polar g (by rw [uhp_im]; exact hη.ne') _ _
  refine ContinuousOn.congr ?_ e
  exact continuousOn_const.mul (continuousOn_finsetSum _ fun κ _ => continuousOn_const.mul (hc κ))

/-- The Cauchy criterion for a function continuous on the half line, read at rational points. -/
lemma exists_tendsto_iff_rat {φ : ℝ → ℂ} (hφ : ContinuousOn φ (Set.Ioi 0)) :
    (∃ L, Tendsto φ (𝓝[>] 0) (𝓝 L)) ↔ ∀ n : ℕ, ∃ m : ℕ, ∀ u v : ℚ, 0 < (u : ℝ) → (u : ℝ) < height m →
      0 < (v : ℝ) → (v : ℝ) < height m → ‖φ u - φ v‖ ≤ height n := by
  have hsmall : ∀ m : ℕ, Set.Ioo (0 : ℝ) (height m) ∈ 𝓝[>] (0 : ℝ) := fun m => Ioo_mem_nhdsGT (height_pos m)
  constructor
  · rintro ⟨L, hL⟩ n
    have h := Metric.tendsto_nhds.1 hL (height n / 2) (half_pos (height_pos n))
    obtain ⟨d, hd, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
    obtain ⟨m, hm⟩ := (tendsto_height.eventually_lt_const hd).exists
    refine ⟨m, fun u v hu hu' hv hv' => ?_⟩
    have h1 : dist (φ u) L < height n / 2 := hsub ⟨hu, hu'.trans hm⟩
    have h2 : dist (φ v) L < height n / 2 := hsub ⟨hv, hv'.trans hm⟩
    rw [← dist_eq_norm]
    exact (dist_triangle_right _ _ L).trans (by linarith only [h1, h2])
  · intro h
    refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨map_neBot, fun ε hε => ?_⟩)
    obtain ⟨n, hn⟩ := (tendsto_height.eventually_lt_const hε).exists
    obtain ⟨m, hm⟩ := h n
    refine ⟨φ '' Set.Ioo 0 (height m), image_mem_map (hsmall m), ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    refine lt_of_le_of_lt ?_ hn
    rw [dist_eq_norm]
    set W : Set ℝ := Set.Ioo 0 (height m) with hW
    have hQ : W ⊆ closure (W ∩ Set.range ((↑) : ℚ → ℝ)) :=
      Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo
    have hcW : ContinuousOn φ W := hφ.mono fun t ht => ht.1
    have step : ∀ (c : ℂ), (∀ u : ℚ, (u : ℝ) ∈ W → ‖φ u - c‖ ≤ height n) → ∀ t ∈ W, ‖φ t - c‖ ≤ height n := by
      intro c hc t ht
      have : (𝓝[W ∩ Set.range ((↑) : ℚ → ℝ)] t).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hQ ht)
      have hlim : Tendsto (fun r => ‖φ r - c‖) (𝓝[W ∩ Set.range ((↑) : ℚ → ℝ)] t) (𝓝 ‖φ t - c‖) :=
        (((hcW t ht).mono Set.inter_subset_left).sub_const c).norm
      refine le_of_tendsto hlim (eventually_mem_nhdsWithin.mono ?_)
      rintro _ ⟨hr, u, rfl⟩
      exact hc u hr
    refine step (φ y) (fun u hu => ?_) x hx
    rw [norm_sub_rev]
    refine step (φ u) (fun v hv => ?_) y hy
    exact hm v u hv.1 hv.2 hu.1 hu.2

lemma cauchyAt_iff {h : Mat M} (g : QD.Lib.ResolventLimit.Good h) (s : ℝ) : CauchyAt x₀ l h s ↔
    ∀ p q : Plus M x₀ l, ∃ L, Tendsto (fun η => green x₀ l h s η p q) (𝓝[>] 0) (𝓝 L) :=
  forall₂_congr fun p q => (exists_tendsto_iff_rat (continuousOn_green x₀ l g s p q)).symm

/-- The boundary values are what `bdry` computes. -/
lemma bdry_eq_of_tendsto {h : Mat M} {s : ℝ} {L : Matrix (Plus M x₀ l) (Plus M x₀ l) ℂ}
    (hL : ∀ p q, Tendsto (fun η => green x₀ l h s η p q) (𝓝[>] 0) (𝓝 (L p q))) : bdry x₀ l h s = imPart x₀ l L := by
  have hh : Tendsto height atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_height, Eventually.of_forall height_pos⟩
  refine congrArg (imPart x₀ l) ?_
  ext p q
  exact ((hL p q).comp hh).limUnder_eq

/-- `IsImBoundaryMatrix` on the good matrices. -/
lemma isImBoundaryMatrix_iff {h : Mat M} (g : QD.Lib.ResolventLimit.Good h) {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M}
    (hΦ : IsBorelCalculus (hamOp h).closure Φ) (s : ℝ) (A : Matrix (Plus M x₀ l) (Plus M x₀ l) ℂ) :
    IsImBoundaryMatrix Φ s (shellBall x₀ (l + 1)) A ↔ CauchyAt x₀ l h s ∧ A = bdry x₀ l h s := by
  have hent : ∀ (x y : shellBall x₀ (l + 1)) (o o' : Fin M), (fun η : ℝ =>
      latticeResolventBlock Φ ((s : ℂ) + (η : ℂ) * Complex.I) x.1 y.1 o o') =ᶠ[𝓝[>] 0]
      fun η => green x₀ l h s η (x, o) (y, o') := by
    intro x y o o'
    refine eventually_mem_nhdsWithin.mono fun η (hη : 0 < η) => ?_
    exact (res_eq g hΦ (z := uhp s η) (by rw [uhp_im]; exact hη.ne') (x.1, o) (y.1, o')).symm
  rw [cauchyAt_iff x₀ l g]
  constructor
  · rintro ⟨B, hB, rfl⟩
    have hL : ∀ p q : Plus M x₀ l,
        Tendsto (fun η => green x₀ l h s η p q) (𝓝[>] 0) (𝓝 (B p.1 q.1 p.2 q.2)) := fun p q =>
      (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (hB p.1 q.1) p.2) q.2).congr' (hent p.1 q.1 p.2 q.2)
    refine ⟨fun p q => ⟨_, hL p q⟩, ?_⟩
    rw [bdry_eq_of_tendsto x₀ l (L := Matrix.of fun p q => B p.1 q.1 p.2 q.2) hL]
    rfl
  · rintro ⟨hex, rfl⟩
    choose L hL using hex
    refine ⟨fun x y => Matrix.of fun o o' => L (x, o) (y, o'), fun x y => ?_, ?_⟩
    · refine tendsto_pi_nhds.2 fun o => tendsto_pi_nhds.2 fun o' => ?_
      exact (hL (x, o) (y, o')).congr' (hent x y o o').symm
    · rw [bdry_eq_of_tendsto x₀ l (L := Matrix.of L) hL]
      rfl

/-! ### Measurability of the boundary values -/

lemma measurable_green {η : ℝ} (hη : η ≠ 0) (p q : Plus M x₀ l) :
    Measurable fun z : Mat M × ℝ => green x₀ l z.1 z.2 η p q :=
  measurable_res_uhp hη (idx p) (idx q)

lemma measurable_bdry (p q : Plus M x₀ l) : Measurable fun z : Mat M × ℝ => bdry x₀ l z.1 z.2 p q := by
  have h : ∀ p q : Plus M x₀ l,
      Measurable fun z : Mat M × ℝ => limUnder atTop fun n => green x₀ l z.1 z.2 (height n) p q := fun p q =>
    (StronglyMeasurable.limUnder fun n => (measurable_green x₀ l (height_pos n).ne' p q).stronglyMeasurable).measurable
  exact ((h p q).sub (continuous_star.measurable.comp (h q p))).const_mul _

lemma measurable_bdry_right (h : Mat M) (p q : Plus M x₀ l) : Measurable fun s => bdry x₀ l h s p q :=
  Measurable.of_uncurry_left (f := fun (h : Mat M) (s : ℝ) => bdry x₀ l h s p q) (measurable_bdry x₀ l p q)

/-! ### The shell bounds as the event -/

/-- The entries of a matrix of operator norm at most `K` are at most `K`. -/
lemma integrableOn_bdry_entry {h : Mat M} {p q : Plus M x₀ l} {B : Set ℝ} (hB : B ⊆ Set.Icc a b)
    (hK : ∀ s ∈ Set.Icc a b, matOpNorm (bdry x₀ l h s) ≤ K) : IntegrableOn (fun s => bdry x₀ l h s p q) B := by
  have hm := measurable_bdry_right x₀ l h p q
  have hfin : volume B < ∞ := (measure_mono hB).trans_lt measure_Icc_lt_top
  refine IntegrableOn.of_bound hfin hm.aestronglyMeasurable K ?_
  refine ae_restrict_of_ae_restrict_of_subset hB (ae_restrict_of_forall_mem measurableSet_Icc fun s hs => ?_)
  exact (QD.Lib.Walk.norm_entry_le_norm (bdry x₀ l h s) p q).trans (hK s hs)

/-- The quadratic form of `Y` at `δ_p + κ δ_q` is integrable where the norm of `Y` is bounded. -/
lemma integrableOn_quad {h : Mat M} (v : Plus M x₀ l → ℂ) {B : Set ℝ} (hB : B ⊆ Set.Icc a b)
    (hK : ∀ s ∈ Set.Icc a b, matOpNorm (bdry x₀ l h s) ≤ K) :
    IntegrableOn (fun s => star v ⬝ᵥ (bdry x₀ l h s *ᵥ v)) B := by
  refine integrable_finsetSum _ fun p _ => Integrable.const_mul (integrable_finsetSum _ fun q _ => ?_) _
  exact (integrableOn_bdry_entry x₀ l K a b hB hK).mul_const _

/-- Where `Y` is positive semidefinite, the integral of its quadratic form is the integral of the density. -/
lemma integral_quad_eq_lintegral_dens {h : Mat M} (p q : Plus M x₀ l) (κ : ℂ) {B : Set ℝ} (hBm : MeasurableSet B)
    (hB : B ⊆ Set.Icc a b) (hK : ∀ s ∈ Set.Icc a b, matOpNorm (bdry x₀ l h s) ≤ K)
    (hP : ∀ s ∈ Set.Icc a b, (bdry x₀ l h s).PosSemidef) :
    (Real.pi : ℂ)⁻¹ * ∫ s in B, star (coef x₀ l p q κ) ⬝ᵥ (bdry x₀ l h s *ᵥ coef x₀ l p q κ) =
      (((∫⁻ s in B, dens x₀ l p q κ h s).toReal : ℝ) : ℂ) := by
  set v := coef x₀ l p q κ with hv
  have hi := integrableOn_quad x₀ l K a b (h := h) v hB hK
  have hreal : ∀ s ∈ B, star v ⬝ᵥ (bdry x₀ l h s *ᵥ v) = (((star v ⬝ᵥ (bdry x₀ l h s *ᵥ v)).re : ℝ) : ℂ) ∧
      0 ≤ (star v ⬝ᵥ (bdry x₀ l h s *ᵥ v)).re := by
    intro s hs
    have h0 := Complex.nonneg_iff.1 ((hP s (hB hs)).dotProduct_mulVec_nonneg v)
    exact ⟨Complex.ext rfl (by rw [Complex.ofReal_im]; exact h0.2.symm), h0.1⟩
  have h1 : ∫ s in B, star v ⬝ᵥ (bdry x₀ l h s *ᵥ v) =
      ((∫ s in B, (star v ⬝ᵥ (bdry x₀ l h s *ᵥ v)).re : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    exact setIntegral_congr_fun hBm fun s hs => (hreal s hs).1
  have h2 : (∫⁻ s in B, dens x₀ l p q κ h s).toReal =
      ∫ s in B, Real.pi⁻¹ * (star v ⬝ᵥ (bdry x₀ l h s *ᵥ v)).re := by
    refine (integral_eq_lintegral_of_nonneg_ae ?_ (hi.re.const_mul _).aestronglyMeasurable).symm ▸ rfl
    exact ae_restrict_of_forall_mem hBm fun s hs => mul_nonneg (inv_nonneg.2 Real.pi_pos.le) (hreal s hs).2
  rw [h1, h2, integral_const_mul]
  push_cast
  rfl

/-- For a good matrix the measure identity of the shell bounds is the countable family of identities at the vectors
`e_p + κ e_q`. -/
lemma measure_identity_iff {h : Mat M} (g : QD.Lib.ResolventLimit.Good h) {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M}
    (hΦ : IsBorelCalculus (hamOp h).closure Φ) (hK : ∀ s ∈ Set.Icc a b, matOpNorm (bdry x₀ l h s) ≤ K)
    (hP : ∀ s ∈ Set.Icc a b, (bdry x₀ l h s).PosSemidef) :
    (∀ v v' : Plus M x₀ l → ℂ, ∀ B : Set ℝ, MeasurableSet B → B ⊆ Set.Icc a b →
        ⟪extendCubeVec v, Φ (B.indicator 1) (extendCubeVec v')⟫_ℂ =
          (Real.pi : ℂ)⁻¹ * ∫ s in B, star v ⬝ᵥ (bdry x₀ l h s *ᵥ v')) ↔
      ∀ p q : Plus M x₀ l, ∀ κ ∈ phases, MeasureClause x₀ l a b p q κ h := by
  have hdiag : ∀ (p q : Plus M x₀ l) (κ : ℂ) (B : Set ℝ), MeasurableSet B →
      ⟪psi (idx p) (idx q) κ, Φ (B.indicator 1) (psi (idx p) (idx q) κ)⟫_ℂ =
        (((specMeas (psi (idx p) (idx q) κ) h B).toReal : ℝ) : ℂ) := by
    intro p q κ B hB
    have hb : ∃ C : ℝ, ∀ s, ‖B.indicator (1 : ℝ → ℂ) s‖ ≤ C :=
      ⟨1, fun s => (norm_indicator_le_norm_self _ _).trans (by simp)⟩
    rw [inner_calculus_eq_integral g hΦ _ _ _ (measurable_one.indicator hB) hb]
    have e : B.indicator (1 : ℝ → ℂ) = fun s => ((B.indicator (1 : ℝ → ℝ) s : ℝ) : ℂ) := by
      funext s
      by_cases hs : s ∈ B <;> simp [hs]
    rw [e, integral_complex_ofReal, integral_indicator_one hB]
    rfl
  have hfin : ∀ (p q : Plus M x₀ l) (κ : ℂ) (B : Set ℝ), B ⊆ Set.Icc a b →
      ∫⁻ s in B, dens x₀ l p q κ h s ≠ ∞ := by
    intro p q κ B hB
    have hi := (integrableOn_quad x₀ l K a b (h := h) (coef x₀ l p q κ) hB hK).re.const_mul Real.pi⁻¹
    exact ((lintegral_ofReal_le_lintegral_enorm _).trans_lt hi.2).ne
  constructor
  · intro H p q κ _
    have key : ∀ B : Set ℝ, MeasurableSet B → B ⊆ Set.Icc a b →
        specMeas (psi (idx p) (idx q) κ) h B = ∫⁻ s in B, dens x₀ l p q κ h s := by
      intro B hBm hB
      have h1 := H (coef x₀ l p q κ) (coef x₀ l p q κ) B hBm hB
      rw [extendCubeVec_coef, hdiag p q κ B hBm, integral_quad_eq_lintegral_dens x₀ l K a b p q κ hBm hB hK hP] at h1
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (hfin p q κ B hB)).1 (Complex.ofReal_injective h1)
    exact ⟨fun r => key _ (measurableSet_Iic.inter measurableSet_Icc) Set.inter_subset_right,
      key _ measurableSet_Icc le_rfl⟩
  · intro H v v' B hBm hB
    have hmeas : ∀ (p q : Plus M x₀ l), ∀ κ ∈ phases, specMeas (psi (idx p) (idx q) κ) h B =
        ∫⁻ s in B, dens x₀ l p q κ h s := by
      intro p q κ hκ
      set σ := specMeas (psi (idx p) (idx q) κ) h with hσ
      set ν := (volume.restrict (Set.Icc a b)).withDensity (dens x₀ l p q κ h) with hν
      have hν' : ∀ A : Set ℝ, MeasurableSet A → ν A = ∫⁻ s in A ∩ Set.Icc a b, dens x₀ l p q κ h s := by
        intro A hA
        rw [hν, withDensity_apply _ hA, Measure.restrict_restrict hA]
      have : IsFiniteMeasure ν := ⟨by
        rw [hν' _ MeasurableSet.univ, Set.univ_inter]
        exact (hfin p q κ _ le_rfl).lt_top⟩
      have hext : σ.restrict (Set.Icc a b) = ν := by
        refine ext_of_generate_finite (⋃ r : ℚ, {Set.Iic (r : ℝ)})
          (BorelSpace.measurable_eq.trans Real.borel_eq_generateFrom_Iic_rat) Real.isPiSystem_Iic_rat ?_ ?_
        · intro A hA
          obtain ⟨r, rfl⟩ : ∃ r : ℚ, A = Set.Iic (r : ℝ) := by simpa [eq_comm] using hA
          rw [Measure.restrict_apply measurableSet_Iic, hν' _ measurableSet_Iic]
          exact (H p q κ hκ).1 r
        · rw [Measure.restrict_apply MeasurableSet.univ, hν' _ MeasurableSet.univ, Set.univ_inter]
          exact (H p q κ hκ).2
      have h1 : σ.restrict (Set.Icc a b) B = ν B := by rw [hext]
      rwa [Measure.restrict_apply hBm, hν' B hBm, Set.inter_eq_left.2 hB] at h1
    have hent : ∀ p q : Plus M x₀ l,
        ⟪basisVec (idx p).1 (idx p).2, Φ (B.indicator 1) (basisVec (idx q).1 (idx q).2)⟫_ℂ =
          (Real.pi : ℂ)⁻¹ * ∫ s in B, bdry x₀ l h s p q := by
      intro p q
      have h1 : ∀ κ ∈ phases, conj κ * ⟪psi (idx p) (idx q) κ, Φ (B.indicator 1) (psi (idx p) (idx q) κ)⟫_ℂ =
          (Real.pi : ℂ)⁻¹ * ∫ s in B, conj κ *
            (star (coef x₀ l p q κ) ⬝ᵥ (bdry x₀ l h s *ᵥ coef x₀ l p q κ)) := by
        intro κ hκ
        rw [hdiag p q κ B hBm, hmeas p q κ hκ, ← integral_quad_eq_lintegral_dens x₀ l K a b p q κ hBm hB hK hP,
          integral_const_mul]
        ring
      rw [inner_polar, Finset.sum_congr rfl h1, ← Finset.mul_sum, ← integral_finsetSum _ fun κ _ =>
        (integrableOn_quad x₀ l K a b (coef x₀ l p q κ) hB hK).const_mul _, mul_left_comm, ← integral_const_mul]
      simp only [entry_polar]
    have hi : ∀ p q : Plus M x₀ l, IntegrableOn (fun s => bdry x₀ l h s p q) B := fun p q =>
      integrableOn_bdry_entry x₀ l K a b hB hK
    have e : ∀ s, star v ⬝ᵥ (bdry x₀ l h s *ᵥ v') = ∑ p, ∑ q, conj (v p) * v' q * bdry x₀ l h s p q := by
      intro s
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
        rw [starRingEnd_apply]
        ring
    have hint : ∫ s in B, star v ⬝ᵥ (bdry x₀ l h s *ᵥ v') =
        ∑ p, ∑ q, conj (v p) * v' q * ∫ s in B, bdry x₀ l h s p q := by
      simp only [e]
      rw [integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => (hi p q).const_mul _]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [integral_finsetSum _ fun q _ => (hi p q).const_mul _]
      exact Finset.sum_congr rfl fun q _ => integral_const_mul _ _
    rw [inner_extendCubeVec, hint, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hent]
    ring

/-- **On the good matrices the shell bounds at `x₀`, with `Y = [Im G](λ+i0)`, are the event** `shellEvent`. -/
lemma mem_shellEvent_iff {h : Mat M} (g : QD.Lib.ResolventLimit.Good h)
    {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} (hΦ : IsBorelCalculus (hamOp h).closure Φ) :
    (∃ Y : ℝ → Matrix (Plus M x₀ l) (Plus M x₀ l) ℂ, ShellBoundsWith h Φ x₀ l K (Set.Icc a b) Y ∧
        ∀ s ∈ Set.Icc a b, IsImBoundaryMatrix Φ s (shellBall x₀ (l + 1)) (Y s)) ↔
      h ∈ shellEvent x₀ l K a b M := by
  constructor
  · rintro ⟨Y, ⟨⟨h1, h2, h3⟩, ⟨-, h4, h5⟩, h6⟩, hY⟩
    have hb : ∀ s ∈ Set.Icc a b, CauchyAt x₀ l h s ∧ Y s = bdry x₀ l h s := fun s hs =>
      (isImBoundaryMatrix_iff x₀ l g hΦ s (Y s)).1 (hY s hs)
    have hcond : ∀ s ∈ Set.Icc a b, CondAt x₀ l K h s := by
      intro s hs
      obtain ⟨hc, e⟩ := hb s hs
      exact ⟨(h3 s hs).1, (h3 s hs).2, hc, e ▸ (h4 s hs).1, e ▸ (h4 s hs).2, e ▸ h6 s hs⟩
    refine ⟨g, ⟨h1, h2⟩, hcond, ?_⟩
    refine (measure_identity_iff x₀ l K a b g hΦ (fun s hs => (hcond s hs).2.2.2.2.1)
      fun s hs => (hcond s hs).2.2.2.1).1 fun v v' B hBm hB => ?_
    rw [h5 v v' B hBm hB]
    exact congrArg _ (setIntegral_congr_fun hBm fun s hs => by simp only [(hb s (hB hs)).2])
  · rintro ⟨-, ⟨h1, h2⟩, hcond, hmeas⟩
    refine ⟨bdry x₀ l h, ⟨⟨h1, h2, fun s hs => ⟨(hcond s hs).1, (hcond s hs).2.1⟩⟩, ⟨?_, fun s hs => ?_, ?_⟩,
      fun s hs => (hcond s hs).2.2.2.2.2⟩, fun s hs => ?_⟩
    · refine QD.Lib.MeasurableFrame.measurable_matrix fun p q => ?_
      have hm := measurable_bdry_right x₀ l h p q
      have e : (fun s => (Set.Icc a b).indicator (bdry x₀ l h) s p q) =
          (Set.Icc a b).indicator fun s => bdry x₀ l h s p q := by
        funext s
        by_cases hs : s ∈ Set.Icc a b <;> simp [hs]
      rw [e]
      exact hm.indicator measurableSet_Icc
    · exact ⟨(hcond s hs).2.2.2.1, (hcond s hs).2.2.2.2.1⟩
    · exact (measure_identity_iff x₀ l K a b g hΦ (fun s hs => (hcond s hs).2.2.2.2.1)
        fun s hs => (hcond s hs).2.2.2.1).2 hmeas
    · exact (isImBoundaryMatrix_iff x₀ l g hΦ s _).2 ⟨(hcond s hs).2.2.1, rfl⟩

/-! ### Measurability -/

lemma continuous_matOpNorm {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Continuous fun A : Matrix ι ι ℂ => matOpNorm A :=
  (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional.norm

lemma continuous_entry (u v : Site × Fin M) : Continuous fun h : Mat M => h u v :=
  (continuous_apply v).comp (continuous_apply u)

lemma continuous_matCompress (S T : Finset Site) : Continuous fun h : Mat M => matCompress h S T :=
  continuous_pi fun _ => continuous_pi fun _ => continuous_entry _ _

lemma measurableSet_normClauses : MeasurableSet {h : Mat M | NormClauses x₀ l K h} := by
  refine MeasurableSet.inter ?_ (IsClosed.measurableSet ?_)
  · exact measurableSet_le (continuous_matOpNorm.comp (continuous_matCompress _ _)).measurable measurable_const
  · change IsClosed {h : Mat M | ∀ k : ℕ, k < l → ∀ u : shellSet x₀ k × Fin M → ℂ,
      K⁻¹ * vecNorm2 u ≤ vecNorm2 (matCompress h (shellSet x₀ (k + 1)) (shellSet x₀ k) *ᵥ u)}
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun k => isClosed_iInter fun _ => isClosed_iInter fun u => isClosed_le continuous_const ?_
    refine Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ => (Continuous.norm ?_).pow 2)
    exact (continuous_apply i).comp (Continuous.matrix_mulVec (continuous_matCompress _ _) continuous_const)

lemma measurableSet_cauchyAt : MeasurableSet {z : Mat M × ℝ | CauchyAt x₀ l z.1 z.2} := by
  simp only [CauchyAt, Set.ofPred_forall, Set.ofPred_exists]
  refine MeasurableSet.iInter fun p => MeasurableSet.iInter fun q => MeasurableSet.iInter fun n =>
    MeasurableSet.iUnion fun m => MeasurableSet.iInter fun u => MeasurableSet.iInter fun v =>
    MeasurableSet.iInter fun hu => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun hv =>
    MeasurableSet.iInter fun _ => ?_
  exact measurableSet_le ((measurable_green x₀ l hu.ne' p q).sub (measurable_green x₀ l hv.ne' p q)).norm
    measurable_const

lemma measurable_shellLoad : Measurable fun z : Mat M × ℝ => shellLoad z.1 x₀ l := by
  refine QD.Lib.MeasurableFrame.measurable_matrix fun i j => ?_
  unfold shellLoad
  split_ifs
  · exact measurable_const
  · exact (continuous_entry _ _).measurable.comp measurable_fst
  · exact measurable_const

lemma measurableSet_condAt : MeasurableSet {z : Mat M × ℝ | CondAt x₀ l K z.1 z.2} := by
  have hA : Measurable fun z : Mat M × ℝ => ballMatrix z.1 x₀ l (z.2 : ℂ) := by
    refine QD.Lib.MeasurableFrame.measurable_matrix fun i j => ?_
    have h1 : Measurable fun z : Mat M × ℝ => z.1 (i.1.1, i.2) (j.1.1, j.2) :=
      (continuous_entry _ _).measurable.comp measurable_fst
    have h2 : Measurable fun z : Mat M × ℝ => (z.2 : ℂ) := Complex.measurable_ofReal.comp measurable_snd
    exact (h1.sub (h2.mul_const _)).sub measurable_const
  have hY : Measurable fun z : Mat M × ℝ => bdry x₀ l z.1 z.2 :=
    QD.Lib.MeasurableFrame.measurable_matrix fun p q => measurable_bdry x₀ l p q
  have hR := measurable_shellLoad (M := M) x₀ l
  have hmul : Measurable fun z : Mat M × ℝ => (shellLoad z.1 x₀ l)ᴴ * bdry x₀ l z.1 z.2 * shellLoad z.1 x₀ l -
      ((K⁻¹ : ℝ) : ℂ) • 1 := by
    refine QD.Lib.MeasurableFrame.measurable_matrix fun i j => ?_
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine Measurable.sub (Finset.measurable_sum _ fun x _ => ?_) measurable_const
    refine Measurable.mul (Finset.measurable_sum _ fun y _ => ?_) (QD.Lib.MeasurableFrame.measurable_entry hR x j)
    exact (continuous_star.measurable.comp (QD.Lib.MeasurableFrame.measurable_entry hR y i)).mul
      (QD.Lib.MeasurableFrame.measurable_entry hY y x)
  have hdet : Measurable fun z : Mat M × ℝ => (ballMatrix z.1 x₀ l (z.2 : ℂ)).det :=
    (Continuous.matrix_det continuous_id).measurable.comp hA
  have h1 : MeasurableSet {z : Mat M × ℝ | IsUnit (ballMatrix z.1 x₀ l (z.2 : ℂ))} := by
    simp only [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    exact (hdet (measurableSet_singleton 0)).compl
  exact h1.inter ((measurableSet_le (continuous_matOpNorm.measurable.comp (QD.Lib.MeasurableFrame.measurable_inv hA))
    measurable_const).inter ((measurableSet_cauchyAt x₀ l).inter ((hY QD.Lib.BranchRegularity.isClosed_posSemidef.measurableSet).inter
    ((measurableSet_le (continuous_matOpNorm.measurable.comp hY) measurable_const).inter
    (hmul QD.Lib.BranchRegularity.isClosed_posSemidef.measurableSet)))))

lemma measurable_dens (p q : Plus M x₀ l) (κ : ℂ) :
    Measurable (Function.uncurry fun (h : Mat M) (s : ℝ) => dens x₀ l p q κ h s) := by
  refine ((Complex.measurable_re.comp ?_).const_mul _).ennreal_ofReal
  refine Finset.measurable_sum _ fun i _ => measurable_const.mul (Finset.measurable_sum _ fun j _ => ?_)
  exact (measurable_bdry x₀ l i j).mul_const _

lemma measurableSet_measureClause (p q : Plus M x₀ l) (κ : ℂ) :
    MeasurableSet {h : Mat M | MeasureClause x₀ l a b p q κ h} := by
  have h : ∀ B : Set ℝ, MeasurableSet B → MeasurableSet
      {h : Mat M | specMeas (psi (idx p) (idx q) κ) h B = ∫⁻ s in B, dens x₀ l p q κ h s} := fun B hB =>
    measurableSet_eq_fun ((Measure.measurable_coe hB).comp (measurable_specMeas _ _ _))
      (measurable_dens x₀ l p q κ).lintegral_prod_right
  refine MeasurableSet.inter ?_ (h _ measurableSet_Icc)
  change MeasurableSet {h : Mat M | ∀ r : ℚ,
    specMeas (psi (idx p) (idx q) κ) h (Set.Iic (r : ℝ) ∩ Set.Icc a b) =
      ∫⁻ s in Set.Iic (r : ℝ) ∩ Set.Icc a b, dens x₀ l p q κ h s}
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun r => h _ (measurableSet_Iic.inter measurableSet_Icc)

/-- **The shell event is null measurable** for every finite measure on the matrices. -/
lemma nullMeasurableSet_shellEvent (μ : Measure (Mat M)) [IsFiniteMeasure μ] :
    NullMeasurableSet (shellEvent x₀ l K a b M) μ := by
  set bad : Set (Mat M × ℝ) := {z | z.2 ∈ Set.Icc a b ∧ ¬ CondAt x₀ l K z.1 z.2} with hbad
  have hm : MeasurableSet bad := (measurable_snd measurableSet_Icc).inter (measurableSet_condAt x₀ l K).compl
  have hpolish : PolishSpace (Mat M × ℝ) := { }
  have han : AnalyticSet (Prod.fst '' bad) := hm.analyticSet.image_of_continuous continuous_fst
  have e : shellEvent x₀ l K a b M = {h : Mat M | QD.Lib.ResolventLimit.Good h} ∩ {h | NormClauses x₀ l K h} ∩ (Prod.fst '' bad)ᶜ ∩
      ⋂ p : Plus M x₀ l, ⋂ q : Plus M x₀ l, ⋂ κ ∈ phases, {h | MeasureClause x₀ l a b p q κ h} := by
    have hU : ∀ h : Mat M, (∀ s ∈ Set.Icc a b, CondAt x₀ l K h s) ↔ h ∉ Prod.fst '' bad := by
      intro h
      constructor
      · rintro H ⟨⟨h', s⟩, ⟨hs, hn⟩, rfl⟩
        exact hn (H s hs)
      · intro H s hs
        by_contra hn
        exact H ⟨(h, s), ⟨hs, hn⟩, rfl⟩
    ext h
    simp only [shellEvent, hU, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff, and_assoc]
  rw [e]
  refine (((measurableSet_good.inter (measurableSet_normClauses x₀ l K)).nullMeasurableSet.inter
    (nullMeasurableSet_of_analyticSet μ han).compl)).inter ?_
  refine MeasurableSet.nullMeasurableSet (MeasurableSet.iInter fun p => MeasurableSet.iInter fun q => ?_)
  exact Finset.measurableSet_biInter _ fun κ _ => measurableSet_measureClause x₀ l a b p q κ

end QD.Mass
