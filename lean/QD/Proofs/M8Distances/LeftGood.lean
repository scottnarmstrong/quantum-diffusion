module

public import QD.Proofs.M8Distances.Start
public import QD.Proofs.M8Distances.Damping
public import QD.Proofs.M8Distances.DistClosed
public import QD.Proofs.M8Distances.LeftLimit
public import QD.Lib.BranchRegularity.RightClosed
public import QD.Lib.BranchRegularity.ClosedBounds
public import QD.Lib.BranchRegularity.Thresholds
public import QD.Lib.VStarConj
public import QD.Lib.M8DistShared

/-!
# Lemma 13.8, the left-limit step: the bounds of the lemma pass to the left limit (§13.2, proof of Lemma 13.8)

The four bounds of `Good` are closed conditions in `(t, g, G)` at an upper parameter `z_j` and a time `t < 1`:
* the blocks, by continuity of `G ↦ ‖(G - G₀)_{xy}‖` (`block_le_of_tendsto`);
* `distSame`, by continuity of the walk kernel `K_s(m, m)` (`continuousAt_kernels`, `distSame_le_of_tendsto`);
* `distFromWalk`, by `distOpp_le_of_tendsto` with `Δ = Im z > 0`, `v_* = Im m > 0` (`distFromWalk_le_of_tendsto'`);
* the displacement errors, by continuity of `h = (1 - t + η)^{-1/2}` (`displacementError_le_of_tendsto`). Their premise
  `h̃ ≤ 2h` holds at every earlier time once it holds at `t` (`ratio_of_le`), so it holds along a left approach.

`good_of_tendsto` combines them along any filter of times `≤ t`; `good_left` applies it at `t⁻` with the convergence of the upper
solutions from `tendsto_upper_left`.
-/

@[expose] public section

open Filter Topology
open scoped Matrix ComplexConjugate ENNReal Matrix.Norms.L2Operator

namespace QD.M8Distances

open QD.Lib.BranchRegularity

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {α : Type*} {l : Filter α}

/-- `Im m_sc(z) > 0` above the axis, for `|Re z| < 2`. -/
lemma im_scStieltjes_pos_of_re {z : ℂ} (hz : 0 < z.im) (hre : |z.re| < 2) : 0 < (scStieltjes z).im := by
  obtain ⟨-, -, -, h⟩ := QD.Lib.Semicircle.param_root hre hz.le true z (scStieltjes z) (by simp) (by simp [hz])
  simpa using h

/-- `Δ(z, z̄) = Im z`. -/
lemma specGap_conj_eq (z : ℂ) : specGap z (conj z) = ((z.im : ℝ) : ℂ) :=
  QD.Lib.VStarConj.vStarPair_conj z

/-- `v_*(m(z), m(z̄)) = Im m(z)`. -/
lemma vStar_conj_eq (z : ℂ) :
    vStarPair (scStieltjes z) (scStieltjes (conj z)) = (((scStieltjes z).im : ℝ) : ℂ) := by
  rw [QD.Lib.Semicircle.scStieltjes_conj]
  exact QD.Lib.VStarConj.vStarPair_conj _

/-- The two walk kernels read by `Good`, `K_s(z, z)` and `K_s(z, z̄)`, are continuous in the time. -/
lemma continuousAt_kernels {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {z : ℂ} (hz : 0 < z.im)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ContinuousAt (fun u => walkKernel (walkMatrix c Λ) u (scStieltjes z) (scStieltjes z)) t ∧
      ContinuousAt (fun u => walkKernel (walkMatrix c Λ) u (scStieltjes z) (scStieltjes (conj z))) t := by
  obtain ⟨hm0, hm1⟩ := scStieltjes_mem hz
  have hn := norm_nonneg (scStieltjes z)
  rw [QD.Lib.Semicircle.scStieltjes_conj]
  refine ⟨QD.Lib.M8DistShared.continuousAt_walkKernel_walk hc hdeg (mul_ne_zero hm0 hm0) ?_ ht0 ht1,
    QD.Lib.M8DistShared.continuousAt_walkKernel_walk hc hdeg (mul_ne_zero hm0 ((map_ne_zero _).2 hm0)) ?_ ht0 ht1⟩
  · rw [norm_mul]; nlinarith
  · rw [norm_mul, Complex.norm_conj]; nlinarith

/-- The block bound passes to limits. -/
lemma block_le_of_tendsto [l.NeBot] {Gf : α → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {G G₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hG : Tendsto Gf l (𝓝 G)) {B : ℝ} (h : ∀ᶠ x in l, ∀ a b : Λ, matOpNorm (block (Gf x - G₀) a b) ≤ B) (a b : Λ) :
    matOpNorm (block (G - G₀) a b) ≤ B :=
  le_of_tendsto ((continuous_matOpNorm.tendsto _).comp (((continuous_block a b).tendsto _).comp (hG.sub_const G₀)))
    (h.mono fun _ hx => hx a b)

/-- The same-sign distance bound passes to limits. -/
lemma distSame_le_of_tendsto [l.NeBot] {tf : α → ℝ} {Xf Kf : α → Matrix Λ Λ ℂ} {t η B : ℝ} {X K : Matrix Λ Λ ℂ}
    (ht : Tendsto tf l (𝓝 t)) (hX : Tendsto Xf l (𝓝 X)) (hK : Tendsto Kf l (𝓝 K))
    (h : ∀ᶠ x in l, distSame (1 - tf x) η (Xf x) (Kf x) ≤ B) : distSame (1 - t) η X K ≤ B := by
  unfold distSame at h ⊢
  exact le_of_tendsto (((tendsto_const_nhds.sub ht).add tendsto_const_nhds).mul
    ((continuous_matOpNorm.tendsto _).comp (hX.sub hK))) h

/-- The displacement error bound passes to limits at times with `1 - t + η > 0`. -/
lemma displacementError_le_of_tendsto [l.NeBot] {η t : ℝ} (hpos : 0 < 1 - t + η) {tf : α → ℝ}
    {Xf Kf : α → Matrix Λ Λ ℂ} {X K : Matrix Λ Λ ℂ} (ht : Tendsto tf l (𝓝 t)) (hX : Tendsto Xf l (𝓝 X))
    (hK : Tendsto Kf l (𝓝 K)) (i : Fin 3) {B : ℝ} (h : ∀ᶠ x in l, displacementError (1 - tf x) η i (Xf x) (Kf x) ≤ B) :
    displacementError (1 - t) η i X K ≤ B := by
  have hh : Tendsto (fun x => heightLength (1 - tf x) η) l (𝓝 (heightLength (1 - t) η)) :=
    (continuousAt_heightLength hpos).tendsto.comp ht
  have hh0 : heightLength (1 - t) η ≠ 0 := (heightLength_pos hpos).ne'
  have hhc : Tendsto (fun x => (heightLength (1 - tf x) η : ℂ)) l (𝓝 (heightLength (1 - t) η : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp hh
  have hD := hX.sub hK
  have hmat : Tendsto (fun x => Matrix.of fun a b : Λ =>
      ((((a.1 i - b.1 i : ℤ) : ℂ) / (heightLength (1 - tf x) η : ℂ)) ^ Numbers.displacementPower * (Xf x - Kf x) a b)) l
      (𝓝 (Matrix.of fun a b : Λ =>
        ((((a.1 i - b.1 i : ℤ) : ℂ) / (heightLength (1 - t) η : ℂ)) ^ Numbers.displacementPower * (X - K) a b))) := by
    refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_
    exact ((tendsto_const_nhds.div hhc (Complex.ofReal_ne_zero.2 hh0)).pow _).mul
      (((continuous_id.matrix_elem a b).tendsto _).comp hD)
  unfold displacementError at h ⊢
  exact le_of_tendsto ((hh.rpow_const (Or.inl hh0)).mul ((continuous_matOpNorm.tendsto _).comp hmat)) h

/-- The distance from the walk at `(z, z̄)` passes to limits at times `t ≤ 1`, for `Im z > 0` and `|Re z| < 2`. -/
lemma distFromWalk_le_of_tendsto' [l.NeBot] {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    (𝒬 : Matrix Λ Λ ℂ) {z : ℂ} (hz : 0 < z.im) (hre : |z.re| < 2) {tf : α → ℝ} {gf : α → Λ → ℂ}
    {Gf : α → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {t K : ℝ} {g : Λ → ℂ} {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (ht : Tendsto tf l (𝓝 t)) (hg : Tendsto gf l (𝓝 g)) (hG : Tendsto Gf l (𝓝 G)) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h : ∀ᶠ x in l, tf x ≤ 1 ∧ distFromWalk (walkMatrix c Λ) 𝒬 (tf x) z (conj z) (scStieltjes z) (scStieltjes (conj z))
      (gf x) (fun y => conj (gf x y)) (twoRes (Gf x) (Gf x)ᴴ) ≤ ENNReal.ofReal K) :
    distFromWalk (walkMatrix c Λ) 𝒬 t z (conj z) (scStieltjes z) (scStieltjes (conj z)) g (fun y => conj (g y))
      (twoRes G Gᴴ) ≤ ENNReal.ofReal K := by
  have hτ : Tendsto (fun x => 1 - tf x) l (𝓝 (1 - t)) := tendsto_const_nhds.sub ht
  have hm := im_scStieltjes_pos_of_re hz hre
  have hΔ : ‖specGap z (conj z)‖ = z.im := by
    rw [specGap_conj_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz]
  obtain ⟨B, hSB, hB, -, -⟩ := walk_facts (Λ := Λ) hc hdeg
  have hne : specGap z (conj z) + ((1 - t : ℝ) : ℂ) * vStarPair (scStieltjes z) (scStieltjes (conj z)) ≠ 0 := by
    rw [specGap_conj_eq, vStar_conj_eq, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_ne_zero]
    have : 0 ≤ (1 - t) * (scStieltjes z).im := mul_nonneg (by linarith) hm.le
    linarith
  have hgap : Continuous fun g : Λ → ℂ => traceGap g fun y => conj (g y) :=
    continuous_pi fun y => ((continuous_apply y).sub (Complex.continuous_conj.comp (continuous_apply y))).div_const _
  have hX := (continuous_twoRes_adj.tendsto G).comp hG
  have hker := (continuousAt_kernels (Λ := Λ) hc hdeg hz ht0 ht1).2.tendsto.comp ht
  unfold distFromWalk at h ⊢
  exact distOpp_le_of_tendsto hSB hB 𝒬 _ _ hτ ((hgap.tendsto g).comp hg) tendsto_const_nhds hX hker
    (by rw [hΔ]; linarith) hne (h.mono fun x hx => hx.2)

/-- **The bounds are closed.** Along times `t_x ≤ t` converging to `t < 1`, with trace fields and resolvents converging to those
of `(H, t, g)`, the bounds of `Good` at the approaching data give them at the limit. -/
theorem good_of_tendsto [l.NeBot] {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    {𝒬 : Matrix Λ Λ ℂ} {E ℓ ℓin K : ℝ} {G₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {j : ℕ}
    (hz : 0 < (M8.param E ℓ j).im) (hre : |(M8.param E ℓ j).re| < 2) {tf : α → ℝ}
    {Hf : α → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {gf : α → Λ → ℂ} {t : ℝ} {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {g : Λ → ℂ} (ht : Tendsto tf l (𝓝 t)) (hg : Tendsto gf l (𝓝 g))
    (hG : Tendsto (fun x => shiftedResolvent (Hf x) (walkMatrix c Λ) (tf x) (M8.param E ℓ j) (gf x)) l
      (𝓝 (shiftedResolvent H (walkMatrix c Λ) t (M8.param E ℓ j) g)))
    (ht0 : 0 ≤ t) (ht1 : t < 1) (hle : ∀ᶠ x in l, tf x ≤ t)
    (h : ∀ᶠ x in l, Good (walkMatrix c Λ) 𝒬 E ℓ ℓin K G₀ (Hf x) (tf x) j (gf x)) :
    Good (walkMatrix c Λ) 𝒬 E ℓ ℓin K G₀ H t j g := by
  obtain ⟨hk1, hk2⟩ := continuousAt_kernels (Λ := Λ) hc hdeg hz ht0 ht1.le
  refine ⟨block_le_of_tendsto hG (h.mono fun x hx => hx.1), ?_, ?_, fun hprem i => ?_⟩
  · exact distFromWalk_le_of_tendsto' hc hdeg 𝒬 hz hre ht hg hG ht0 ht1.le
      ((h.and hle).mono fun x hx => ⟨hx.2.trans ht1.le, hx.1.2.1⟩)
  · exact distSame_le_of_tendsto ht ((continuous_twoRes.tendsto _).comp hG) (hk1.tendsto.comp ht)
      (h.mono fun x hx => hx.2.2.1)
  · have hpos : 0 < 1 - t + (M8.param E ℓ j).im := by linarith
    exact displacementError_le_of_tendsto hpos ht ((continuous_twoRes_adj.tendsto _).comp hG) (hk2.tendsto.comp ht) i
      ((h.and hle).mono fun x hx => hx.1.2.2.2 (ratio_of_le (by linarith) hz.le hx.2 hprem) i)

/-- **Left limits.** If the bounds hold at the upper solutions of Hermitian inputs `H_u → H` for `u ↑ t`, they hold at
the upper solution of `H` at `t`, for `0 ≤ t < 1`, `Im z_j > 0` and `|Re z_j| < 2`. -/
theorem good_left (hM : 0 < M) {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    {𝒬 : Matrix Λ Λ ℂ} {E ℓ ℓin K : ℝ} {G₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {j : ℕ}
    (hz : 0 < (M8.param E ℓ j).im) (hre : |(M8.param E ℓ j).re| < 2)
    {Hf : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {gf : ℝ → Λ → ℂ} {t : ℝ} {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {g : Λ → ℂ} (hH : Tendsto Hf (𝓝[<] t) (𝓝 H))
    (hev : ∀ᶠ u in 𝓝[<] t, (Hf u).IsHermitian ∧ IsUpperSolution (Hf u) (walkMatrix c Λ) u (M8.param E ℓ j) (gf u) ∧
      Good (walkMatrix c Λ) 𝒬 E ℓ ℓin K G₀ (Hf u) u j (gf u))
    (hHh : H.IsHermitian) (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hg : IsUpperSolution H (walkMatrix c Λ) t (M8.param E ℓ j) g) :
    Good (walkMatrix c Λ) 𝒬 E ℓ ℓin K G₀ H t j g := by
  obtain ⟨h1, h2⟩ := tendsto_upper_left hM hc hdeg hH hz (hev.mono fun u hu => ⟨hu.1, hu.2.1⟩) hHh ht0 ht1.le hg
  have hle : ∀ᶠ u in 𝓝[<] t, u ≤ t := eventually_nhdsWithin_of_forall fun u hu => le_of_lt hu
  exact good_of_tendsto (tf := fun u => u) hc hdeg hz hre (tendsto_id.mono_left nhdsWithin_le_nhds) h1 h2 ht0 ht1
    hle (hev.mono fun u hu => hu.2.2)

/-- **Left limits on the comparison path.** At `0 ≤ t < 1`, if just before `t` every left value `u⁻` has an upper solution at
which the bounds hold, then the bounds hold at `t⁻` for every upper solution there. The inputs: `Ĥ` continuous and Hermitian,
the corrections Hermitian (`QD.Lib.M8Path.tendsto_comparisonPathLeft`, `isHermitian_comparisonPathLeft`). -/
theorem good_leftSide (hM : 0 < M) {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    {𝒬 : Matrix Λ Λ ℂ} {E ℓ ℓin K : ℝ} {G₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {j : ℕ}
    (hz : 0 < (M8.param E ℓ j).im) (hre : |(M8.param E ℓ j).re| < 2) (hL : 1 ≤ ℓin)
    {Hhat Ytilde : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hHc : Continuous Hhat) (hHh : ∀ u, (Hhat u).IsHermitian)
    (hY : ∀ s, M8.IsCorrectionTime ℓ ℓin s → (Ytilde s).IsHermitian) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hev : ∀ᶠ u in 𝓝[<] t, ∃ g : Λ → ℂ,
      IsUpperSolution (M8.comparisonPathLeft ℓ ℓin Hhat Ytilde u) (walkMatrix c Λ) u (M8.param E ℓ j) g ∧
      Good (walkMatrix c Λ) 𝒬 E ℓ ℓin K G₀ (M8.comparisonPathLeft ℓ ℓin Hhat Ytilde u) u j g)
    {g : Λ → ℂ} (hg : IsUpperSolution (M8.comparisonPathLeft ℓ ℓin Hhat Ytilde t) (walkMatrix c Λ) t (M8.param E ℓ j) g) :
    Good (walkMatrix c Λ) 𝒬 E ℓ ℓin K G₀ (M8.comparisonPathLeft ℓ ℓin Hhat Ytilde t) t j g := by
  classical
  set P : ℝ → (Λ → ℂ) → Prop := fun u g' =>
    IsUpperSolution (M8.comparisonPathLeft ℓ ℓin Hhat Ytilde u) (walkMatrix c Λ) u (M8.param E ℓ j) g' ∧
      Good (walkMatrix c Λ) 𝒬 E ℓ ℓin K G₀ (M8.comparisonPathLeft ℓ ℓin Hhat Ytilde u) u j g' with hP
  let gf : ℝ → Λ → ℂ := fun u => if h : ∃ g', P u g' then Classical.choose h else 0
  have hgf : ∀ u, (∃ g', P u g') → P u (gf u) := fun u h => by
    simp only [gf, h, ↓reduceDIte]
    exact Classical.choose_spec h
  have hherm := QD.Lib.M8Path.isHermitian_comparisonPathLeft hL hHh hY
  refine good_left (gf := gf) hM hc hdeg hz hre (QD.Lib.M8Path.tendsto_comparisonPathLeft hL hHc t)
    (hev.mono fun u hu => ?_) (hherm t) ht0 ht1 hg
  exact ⟨hherm u, (hgf u hu).1, (hgf u hu).2⟩

end QD.M8Distances
