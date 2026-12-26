module

public import QD.Defs.M10.Strip
public import QD.Proofs.M10Strip.Tools

/-!
# Lemma 15.5: the estimates on one path

  and : from the finite resolvents of one cube at the mesh points, the resolvent identity
and the closeness of the finite and infinite blocks, the bounds (15.6)–(15.8) and (15.9).
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

namespace QD.M10Strip

variable {M : ℕ} {Λ : Finset Site}

/-- The finite resolvent `(H - z)⁻¹` of the cube matrix at `z = E + iη`. -/
@[expose] noncomputable def finRes (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (E η : ℝ) :
    Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  (H - ((E : ℂ) + (η : ℂ) * Complex.I) • 1)⁻¹

/-- The blocks of the infinite resolvent in the column and the row of `x'` are within `δ` of those of the finite one, extended by
zero. -/
@[expose] def CutNear (Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (E η δ : ℝ) (x' : Λ) : Prop :=
  ∀ y : Site,
    (∀ hy : y ∈ Λ,
      ‖latticeResolventBlock Φ ((E : ℂ) + (η : ℂ) * Complex.I) y x'.1 - block (finRes H E η) ⟨y, hy⟩ x'‖ ≤ δ ∧
      ‖latticeResolventBlock Φ ((E : ℂ) + (η : ℂ) * Complex.I) x'.1 y - block (finRes H E η) x' ⟨y, hy⟩‖ ≤ δ) ∧
    (y ∉ Λ → ‖latticeResolventBlock Φ ((E : ℂ) + (η : ℂ) * Complex.I) y x'.1‖ ≤ δ ∧
      ‖latticeResolventBlock Φ ((E : ℂ) + (η : ℂ) * Complex.I) x'.1 y‖ ≤ δ)

/-- The data at one mesh energy `E`: a matrix `G₀` (the resolvent at `s_J` on the positive branch) with block bound `U` and
imaginary parts at least `ρ`, within `ε` of the finite resolvents at all the mesh heights. -/
@[expose] def MeshData (H G₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (E ηl ηu : ℝ) (N : ℕ) (U ρ ε : ℝ) : Prop :=
  (∀ x y, ‖block G₀ x y‖ ≤ U) ∧
    (∀ x, (matImPart (block G₀ x x) - ((ρ : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosSemidef) ∧
    ∀ k ≤ N, ∀ x y, ‖block (finRes H E (meshPt ηl ηu N k) - G₀) x y‖ ≤ ε

/-- The resolvent identity on the rectangle: moving the energy and the height by at most `h` changes every block of the finite
resolvent by at most `2 h η_l⁻²`. -/
lemma block_finRes_sub_le {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) {E E' η η' ηl h : ℝ} (hl : 0 < ηl)
    (hη : ηl ≤ η) (hη' : ηl ≤ η') (hE : |E - E'| ≤ h) (hh : |η - η'| ≤ h) (x y : Λ) :
    ‖block (finRes H E η) x y - block (finRes H E' η') x y‖ ≤ 2 * h * ηl⁻¹ * ηl⁻¹ := by
  have e : block (finRes H E η) x y - block (finRes H E' η') x y = block (finRes H E η - finRes H E' η') x y := rfl
  rw [e]
  refine (QD.Lib.norm_block_le _ x y).trans ?_
  have him : ∀ a t : ℝ, ((a : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
  have h1 := resolvent_lipschitz hH (z := (E : ℂ) + (η : ℂ) * Complex.I) (w := (E' : ℂ) + (η' : ℂ) * Complex.I)
    (by rw [him]; exact hl.trans_le hη) (by rw [him]; exact hl.trans_le hη')
  rw [him, him] at h1
  refine h1.trans ?_
  have hz : ‖((E : ℂ) + (η : ℂ) * Complex.I) - ((E' : ℂ) + (η' : ℂ) * Complex.I)‖ ≤ 2 * h := by
    have e1 : ((E : ℂ) + (η : ℂ) * Complex.I) - ((E' : ℂ) + (η' : ℂ) * Complex.I) =
        ((E - E' : ℝ) : ℂ) + ((η - η' : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [e1, two_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rwa [Complex.norm_real, Real.norm_eq_abs]
    · rwa [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have h0 : 0 ≤ h := (abs_nonneg _).trans hE
  have hi : η⁻¹ ≤ ηl⁻¹ := inv_anti₀ hl hη
  have hi' : η'⁻¹ ≤ ηl⁻¹ := inv_anti₀ hl hη'
  have hn : 0 ≤ η'⁻¹ := inv_nonneg.2 (hl.le.trans hη')
  exact mul_le_mul (mul_le_mul hz hi (inv_nonneg.2 (hl.le.trans hη)) (mul_nonneg zero_le_two h0)) hi' hn
    (mul_nonneg (mul_nonneg zero_le_two h0) (inv_nonneg.2 hl.le))

/-- **The rectangle from the mesh** (proof of Lemma 15.5): every point `(E, η)` of the rectangle and the point `(E, η_u)` are
compared
with the same matrix `G₀` of the nearest mesh energy. -/
lemma near_mesh {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) {a b ηl ηu h U ρ ε : ℝ} {N : ℕ} (hN : 0 < N)
    (hl : 0 < ηl) (hlu : ηl ≤ ηu) (hE : (b - a) / N ≤ h) (hη : (ηu - ηl) / N ≤ h)
    {P : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Prop}
    (hmesh : ∀ i ≤ N, ∃ G₀, MeshData H G₀ (meshPt a b N i) ηl ηu N U ρ ε ∧ P i G₀)
    {E η : ℝ} (hEm : E ∈ Set.Icc a b) (hηm : η ∈ Set.Icc ηl ηu) :
    ∃ i ≤ N, ∃ G₀, MeshData H G₀ (meshPt a b N i) ηl ηu N U ρ ε ∧ P i G₀ ∧ |E - meshPt a b N i| ≤ h ∧
      (∀ x y, ‖block (finRes H E η) x y - block G₀ x y‖ ≤ ε + 2 * h * ηl⁻¹ * ηl⁻¹) ∧
      (∀ x y, ‖block (finRes H E ηu) x y - block G₀ x y‖ ≤ ε + 2 * h * ηl⁻¹ * ηl⁻¹) := by
  obtain ⟨i, hi, hEi⟩ := exists_meshPt_near hEm hN
  obtain ⟨G₀, hG, hP⟩ := hmesh i hi
  have hEh : |E - meshPt a b N i| ≤ h := hEi.trans hE
  have key : ∀ η : ℝ, η ∈ Set.Icc ηl ηu → ∀ x y, ‖block (finRes H E η) x y - block G₀ x y‖ ≤
      ε + 2 * h * ηl⁻¹ * ηl⁻¹ := by
    intro η hηm x y
    obtain ⟨k, hk, hηk⟩ := exists_meshPt_near hηm hN
    have hmem := meshPt_mem hlu hN hk
    have h1 := block_finRes_sub_le hH hl hηm.1 hmem.1 hEh (hηk.trans hη) x y
    have h2 : ‖block (finRes H (meshPt a b N i) (meshPt ηl ηu N k)) x y - block G₀ x y‖ ≤ ε := hG.2.2 k hk x y
    refine (norm_sub_le_norm_sub_add_norm_sub _
      (block (finRes H (meshPt a b N i) (meshPt ηl ηu N k)) x y) _).trans ?_
    rw [add_comm ε]
    exact add_le_add h1 h2
  exact ⟨i, hi, G₀, hG, hP, hEh, key η hηm, key ηu ⟨hlu, le_rfl⟩⟩

/-- **The general bounds** (Lemma 15.5), from the mesh, the cut bound and the far blocks at the lowest height. -/
lemma strip_of {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M}
    {a b B ν₀ C J h U ρ ε δ : ℝ} {N : ℕ} {x : Site} (hN : 0 < N) (hl : 0 < etaOf (J ^ B))
    (hlu : etaOf (J ^ B) ≤ etaOf J) (hE : (b - a) / N ≤ h) (hη : (etaOf J - etaOf (J ^ B)) / N ≤ h)
    (hmesh : ∀ i ≤ N, ∃ G₀, MeshData H G₀ (meshPt a b N i) (etaOf (J ^ B)) (etaOf J) N U ρ ε)
    (hfar : ∀ i ≤ N, ∀ u v : Λ, J ^ (100 : ℝ) ≤ supDist u.1 v.1 →
      ‖block (finRes H (meshPt a b N i) (etaOf (J ^ B))) u v‖ ≤ J ^ (-25 : ℝ))
    (hbox : ∀ x' ∈ boxAround x (J ^ (120 : ℝ)), x' ∈ Λ)
    (hcut : ∀ E ∈ Set.Icc a b, ∀ η ∈ Set.Icc (etaOf (J ^ B)) (etaOf J), ∀ x' : Λ, x'.1 ∈ boxAround x (J ^ (120 : ℝ)) →
      CutNear Φ H E η δ x')
    (h1 : 2 * (δ + (ε + 2 * h * (etaOf (J ^ B))⁻¹ * (etaOf (J ^ B))⁻¹)) ≤ C * J ^ (-(1 / 4 : ℝ)))
    (h2 : U + (δ + (ε + 2 * h * (etaOf (J ^ B))⁻¹ * (etaOf (J ^ B))⁻¹)) ≤ 2 * J ^ ν₀)
    (h3 : (1 / 2 : ℝ) * J ^ (-ν₀) ≤ ρ - (δ + (ε + 2 * h * (etaOf (J ^ B))⁻¹ * (etaOf (J ^ B))⁻¹)))
    (h4 : δ + 2 * h * (etaOf (J ^ B))⁻¹ * (etaOf (J ^ B))⁻¹ ≤ J ^ (-25 : ℝ))
    (hδ : 0 < δ) (hε : 0 ≤ ε) :
    StripBounds Φ (Set.Icc a b) B ν₀ C J x := by
  intro E hEm η hη1 hη2 x' hx' y
  have hx'Λ := hbox x' hx'
  have hmesh' : ∀ i ≤ N, ∃ G₀, MeshData H G₀ (meshPt a b N i) (etaOf (J ^ B)) (etaOf J) N U ρ ε ∧ True :=
    fun i hi => (hmesh i hi).imp fun _ h => ⟨h, trivial⟩
  obtain ⟨i, hi, G₀, hG, -, hEh, hnear, htop⟩ :=
    near_mesh hH hN hl hlu hE hη (P := fun _ _ => True) hmesh' hEm ⟨hη1, hη2⟩
  set κ : ℝ := 2 * h * (etaOf (J ^ B))⁻¹ * (etaOf (J ^ B))⁻¹ with hκ
  have hc := hcut E hEm η ⟨hη1, hη2⟩ ⟨x', hx'Λ⟩ hx' y
  have hcu := hcut E hEm (etaOf J) ⟨hlu, le_rfl⟩ ⟨x', hx'Λ⟩ hx' y
  have hcl := hcut E hEm (etaOf (J ^ B)) ⟨le_rfl, hlu⟩ ⟨x', hx'Λ⟩ hx' y
  have h0h : 0 ≤ h := (abs_nonneg _).trans hEh
  have hκ0 : 0 ≤ κ := mul_nonneg (mul_nonneg (mul_nonneg zero_le_two h0h) (inv_nonneg.2 hl.le)) (inv_nonneg.2 hl.le)
  have hU : 0 ≤ U := (norm_nonneg _).trans (hG.1 ⟨x', hx'Λ⟩ ⟨x', hx'Λ⟩)
  have htri : ∀ (A F K : Matrix (Fin M) (Fin M) ℂ) (s t : ℝ), ‖A - F‖ ≤ s → ‖F - K‖ ≤ t → ‖A - K‖ ≤ s + t :=
    fun A F K s t hs ht => (norm_sub_le_norm_sub_add_norm_sub A F K).trans (add_le_add hs ht)
  have hbig : ∀ (A F K : Matrix (Fin M) (Fin M) ℂ), ‖A - F‖ ≤ δ → ‖F - K‖ ≤ ε + κ → ‖K‖ ≤ U → ‖A‖ ≤ 2 * J ^ ν₀ := by
    intro A F K hA hF hK
    have e := htri A F K _ _ hA hF
    have := norm_le_norm_add_norm_sub' A K
    linarith only [e, this, hK, h2]
  have hsame : ∀ (A A' F F' K : Matrix (Fin M) (Fin M) ℂ), ‖A - F‖ ≤ δ → ‖A' - F'‖ ≤ δ → ‖F - K‖ ≤ ε + κ →
      ‖F' - K‖ ≤ ε + κ → ‖A - A'‖ ≤ C * J ^ (-(1 / 4 : ℝ)) := by
    intro A A' F F' K hA hA' hF hF'
    have e := htri A F K _ _ hA hF
    have e' := htri A' F' K _ _ hA' hF'
    rw [norm_sub_rev] at e'
    refine (htri A K A' _ _ e e').trans (le_trans (le_of_eq ?_) h1)
    ring
  have hzero : ∀ (A A' : Matrix (Fin M) (Fin M) ℂ), ‖A‖ ≤ δ → ‖A'‖ ≤ δ →
      ‖A - A'‖ ≤ C * J ^ (-(1 / 4 : ℝ)) ∧ ‖A‖ ≤ 2 * J ^ ν₀ := by
    intro A A' hA hA'
    refine ⟨(norm_sub_le _ _).trans ?_, ?_⟩
    · linarith only [hA, hA', h1, hε, hκ0]
    · linarith only [hA, h2, hU, hε, hκ0]
  simp only [boxAround] at hx'
  simp only [matOpNorm, ← Matrix.cstar_norm_def]
  have hdiag : ‖latticeResolventBlock Φ ((E : ℂ) + (η : ℂ) * Complex.I) x' x' - block G₀ ⟨x', hx'Λ⟩ ⟨x', hx'Λ⟩‖ ≤
      δ + (ε + κ) := by
    have hd := hcut E hEm η ⟨hη1, hη2⟩ ⟨x', hx'Λ⟩ hx' x'
    exact htri _ _ _ _ _ (hd.1 hx'Λ).1 (hnear _ _)
  have him := posSemidef_imPart_perturb (c' := (1 / 2 : ℝ) * J ^ (-ν₀))
    (add_pos_of_pos_of_nonneg hδ (add_nonneg hε hκ0)) (hG.2.1 ⟨x', hx'Λ⟩) hdiag h3
  have hsep : J ^ (100 : ℝ) ≤ (supDist y x' : ℝ) → ∀ hy : y ∈ Λ,
      ‖latticeResolventBlock Φ ((E : ℂ) + (etaOf (J ^ B) : ℂ) * Complex.I) y x'‖ ≤ 2 * J ^ (-25 : ℝ) ∧
      ‖latticeResolventBlock Φ ((E : ℂ) + (etaOf (J ^ B) : ℂ) * Complex.I) x' y‖ ≤ 2 * J ^ (-25 : ℝ) := by
    intro hfarxy hy
    have hsym : supDist x' y = supDist y x' := by
      unfold supDist
      refine Finset.sup_congr rfl fun j _ => ?_
      rw [← Int.natAbs_neg, neg_sub]
    have hlip : ∀ u v : Λ, ‖block (finRes H E (etaOf (J ^ B))) u v -
        block (finRes H (meshPt a b N i) (etaOf (J ^ B))) u v‖ ≤ κ := fun u v =>
      block_finRes_sub_le hH hl le_rfl le_rfl hEh (by rw [sub_self, abs_zero]; exact h0h) u v
    have hone : ∀ (A : Matrix (Fin M) (Fin M) ℂ) (u v : Λ), J ^ (100 : ℝ) ≤ supDist u.1 v.1 →
        ‖A - block (finRes H E (etaOf (J ^ B))) u v‖ ≤ δ → ‖A‖ ≤ 2 * J ^ (-25 : ℝ) := by
      intro A u v huv hA
      have e := htri _ _ _ _ _ hA (hlip u v)
      have := norm_le_norm_add_norm_sub' A (block (finRes H (meshPt a b N i) (etaOf (J ^ B))) u v)
      linarith only [e, this, hfar i hi u v huv, h4]
    exact ⟨hone _ ⟨y, hy⟩ ⟨x', hx'Λ⟩ hfarxy (hcl.1 hy).1,
      hone _ ⟨x', hx'Λ⟩ ⟨y, hy⟩ (by rwa [hsym]) (hcl.1 hy).2⟩
  have hδ25 : δ ≤ 2 * J ^ (-25 : ℝ) := by linarith only [h4, hκ0, hδ]
  by_cases hy : y ∈ Λ
  · have s1 := hsame _ _ _ _ _ (hc.1 hy).1 (hcu.1 hy).1 (hnear ⟨y, hy⟩ ⟨x', hx'Λ⟩) (htop ⟨y, hy⟩ ⟨x', hx'Λ⟩)
    have s2 := hsame _ _ _ _ _ (hc.1 hy).2 (hcu.1 hy).2 (hnear ⟨x', hx'Λ⟩ ⟨y, hy⟩) (htop ⟨x', hx'Λ⟩ ⟨y, hy⟩)
    have s3 := hbig _ _ _ (hc.1 hy).1 (hnear ⟨y, hy⟩ ⟨x', hx'Λ⟩) (hG.1 _ _)
    have s4 := hbig _ _ _ (hc.1 hy).2 (hnear ⟨x', hx'Λ⟩ ⟨y, hy⟩) (hG.1 _ _)
    exact ⟨s1, s2, s3, s4, him, fun hf => hsep hf hy⟩
  · have s1 := hzero _ _ (hc.2 hy).1 (hcu.2 hy).1
    have s2 := hzero _ _ (hc.2 hy).2 (hcu.2 hy).2
    exact ⟨s1.1, s2.1, s1.2, s2.2, him, fun _ => ⟨(hcl.2 hy).1.trans hδ25, (hcl.2 hy).2.trans hδ25⟩⟩

/-- **The bounds at `J = J₀`** (Lemma 15.5), from the mesh with fixed bounds and the traces of the `G₀`. -/
lemma base_of {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M}
    {a b B C₀ c₀ C' J h U ρ ε δ e L : ℝ} {N : ℕ} {x : Site} (hN : 0 < N) (hl : 0 < etaOf (J ^ B))
    (hlu : etaOf (J ^ B) ≤ etaOf J) (hE : (b - a) / N ≤ h) (hη : (etaOf J - etaOf (J ^ B)) / N ≤ h)
    (hmesh : ∀ i ≤ N, ∃ G₀, MeshData H G₀ (meshPt a b N i) (etaOf (J ^ B)) (etaOf J) N U ρ ε ∧
      ∀ u, ‖(M : ℂ)⁻¹ * (block G₀ u u).trace - mscBoundary (meshPt a b N i)‖ ≤ e)
    (hbox : ∀ x' ∈ boxAround x (J ^ (120 : ℝ)), x' ∈ Λ)
    (hcut : ∀ E ∈ Set.Icc a b, ∀ η ∈ Set.Icc (etaOf (J ^ B)) (etaOf J), ∀ x' : Λ, x'.1 ∈ boxAround x (J ^ (120 : ℝ)) →
      CutNear Φ H E η δ x')
    (hmsc : ∀ E ∈ Set.Icc a b, ∀ E' ∈ Set.Icc a b, |E - E'| ≤ h → ‖mscBoundary E' - mscBoundary E‖ ≤ L * h)
    (h1 : U + (δ + (ε + 2 * h * (etaOf (J ^ B))⁻¹ * (etaOf (J ^ B))⁻¹)) ≤ C₀)
    (h2 : c₀ ≤ ρ - (δ + (ε + 2 * h * (etaOf (J ^ B))⁻¹ * (etaOf (J ^ B))⁻¹)))
    (h3 : (δ + (ε + 2 * h * (etaOf (J ^ B))⁻¹ * (etaOf (J ^ B))⁻¹)) + e + L * h ≤ C' * (M : ℝ) ^ (-(0.46 : ℝ)))
    (hδ : 0 < δ) (hε : 0 ≤ ε) :
    StripBoundsBase Φ (Set.Icc a b) B C₀ c₀ C' J x := by
  intro E hEm η hη1 hη2 x' hx' y
  have hx'Λ := hbox x' hx'
  obtain ⟨i, hi, G₀, hG, htr, hEh, hnear, -⟩ := near_mesh hH hN hl hlu hE hη
    (P := fun i G₀ => ∀ u, ‖(M : ℂ)⁻¹ * (block G₀ u u).trace - mscBoundary (meshPt a b N i)‖ ≤ e) hmesh hEm
    ⟨hη1, hη2⟩
  set κ : ℝ := 2 * h * (etaOf (J ^ B))⁻¹ * (etaOf (J ^ B))⁻¹ with hκ
  have h0h : 0 ≤ h := (abs_nonneg _).trans hEh
  have hκ0 : 0 ≤ κ := mul_nonneg (mul_nonneg (mul_nonneg zero_le_two h0h) (inv_nonneg.2 hl.le)) (inv_nonneg.2 hl.le)
  have hU : 0 ≤ U := (norm_nonneg _).trans (hG.1 ⟨x', hx'Λ⟩ ⟨x', hx'Λ⟩)
  have htri : ∀ (A F K : Matrix (Fin M) (Fin M) ℂ) (s t : ℝ), ‖A - F‖ ≤ s → ‖F - K‖ ≤ t → ‖A - K‖ ≤ s + t :=
    fun A F K s t hs ht => (norm_sub_le_norm_sub_add_norm_sub A F K).trans (add_le_add hs ht)
  have hbig : ∀ (A F K : Matrix (Fin M) (Fin M) ℂ), ‖A - F‖ ≤ δ → ‖F - K‖ ≤ ε + κ → ‖K‖ ≤ U → ‖A‖ ≤ C₀ := by
    intro A F K hA hF hK
    have e := htri A F K _ _ hA hF
    have := norm_le_norm_add_norm_sub' A K
    linarith only [e, this, hK, h1]
  simp only [boxAround] at hx'
  simp only [matOpNorm, ← Matrix.cstar_norm_def]
  have hc := hcut E hEm η ⟨hη1, hη2⟩ ⟨x', hx'Λ⟩ hx' y
  have hdiag : ‖latticeResolventBlock Φ ((E : ℂ) + (η : ℂ) * Complex.I) x' x' - block G₀ ⟨x', hx'Λ⟩ ⟨x', hx'Λ⟩‖ ≤
      δ + (ε + κ) := by
    have hd := hcut E hEm η ⟨hη1, hη2⟩ ⟨x', hx'Λ⟩ hx' x'
    exact htri _ _ _ _ _ (hd.1 hx'Λ).1 (hnear _ _)
  have him := posSemidef_imPart_perturb (c' := c₀)
    (add_pos_of_pos_of_nonneg hδ (add_nonneg hε hκ0)) (hG.2.1 ⟨x', hx'Λ⟩) hdiag h2
  have htrace : ‖(M : ℂ)⁻¹ * (latticeResolventBlock Φ ((E : ℂ) + (η : ℂ) * Complex.I) x' x').trace - mscBoundary E‖ ≤
      C' * (M : ℝ) ^ (-(0.46 : ℝ)) := by
    have hEi : meshPt a b N i ∈ Set.Icc a b := meshPt_mem (hEm.1.trans hEm.2) hN hi
    have t1 := (norm_normTrace_le _).trans hdiag
    rw [Matrix.trace_sub, mul_sub] at t1
    have t2 := htr ⟨x', hx'Λ⟩
    have t3 := hmsc E hEm _ hEi hEh
    have t4 := (norm_sub_le_norm_sub_add_norm_sub
      ((M : ℂ)⁻¹ * (latticeResolventBlock Φ ((E : ℂ) + (η : ℂ) * Complex.I) x' x').trace)
      ((M : ℂ)⁻¹ * (block G₀ ⟨x', hx'Λ⟩ ⟨x', hx'Λ⟩).trace) (mscBoundary E)).trans (add_le_add t1
      ((norm_sub_le_norm_sub_add_norm_sub _ (mscBoundary (meshPt a b N i)) _).trans (add_le_add t2 t3)))
    linarith only [t4, h3]
  have hδC : δ ≤ C₀ := by linarith only [h1, hU, hε, hκ0]
  by_cases hy : y ∈ Λ
  · exact ⟨hbig _ _ _ (hc.1 hy).1 (hnear ⟨y, hy⟩ ⟨x', hx'Λ⟩) (hG.1 _ _),
      hbig _ _ _ (hc.1 hy).2 (hnear ⟨x', hx'Λ⟩ ⟨y, hy⟩) (hG.1 _ _), him, htrace⟩
  · exact ⟨(hc.2 hy).1.trans hδC, (hc.2 hy).2.trans hδC, him, htrace⟩

end QD.M10Strip
