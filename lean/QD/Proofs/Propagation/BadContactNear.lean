module

public import QD.Proofs.Propagation.BadFinNear
public import QD.Proofs.Propagation.BadFinLeft
public import QD.Proofs.Propagation.BadContactStrict

/-!
# Proposition 11.1: continuity just after a contact time (item C2)

Source: ("by continuity"). Along a continuous Hermitian path, at a time `t` of the common stop with
`s_J ≤ t < s_fin`, the canonical branch and its resolvent converge as `u → t⁺` and the branch stays the stability branch
(`contact_tendsto`, from `continuousAt_branchOf_path`, `continuousAt_res_path`, `eventually_isBranch_branchOf`). Then each
condition of the stop that is strict at `t` holds just after `t`, along any filter on which the data converge:
the bounds of Definition 8.9 (`ev_evolutionCore`), Definition 8.6 (`ev_basic`), the path norms (`ev_pathNorm`), the block
change
(`ev_blockChange`), the displacement errors (`ev_disp`, through `continuousAt_displacementError`), the equal-sign distance
(`ev_distSame`) and the cell root mean squares (`ev_cells`).
-/

@[expose] public section

open Filter Topology
open scoped Matrix ComplexConjugate NNReal Matrix.Norms.L2Operator

namespace QD.Propagation

open QD.Lib.BranchRegularity

variable {M : ℕ} {Λ : Finset (Fin 3 → ℤ)}

lemma tendsto_coe_nhdsGE (t : ℝ≥0) : Tendsto (fun u : ℝ≥0 => (u : ℝ)) (𝓝[≥] t) (𝓝 (t : ℝ)) :=
  (NNReal.continuous_coe.tendsto t).mono_left nhdsWithin_le_nhds

lemma tendsto_heightLength {α : Type*} {l : Filter α} {tk : α → ℝ} {t η : ℝ} (ht : Tendsto tk l (𝓝 t))
    (hpos : 0 < 1 - t + η) : Tendsto (fun k => heightLength (1 - tk k) η) l (𝓝 (heightLength (1 - t) η)) := by
  unfold heightLength
  exact ((tendsto_const_nhds.sub ht).add_const η).rpow_const (Or.inl hpos.ne')

/-- `s_J > 0`. -/
lemma sJ_pos {B : Base} {c : Cond} {n : ℕ} {J ν₀ η : ℝ} {U : List ℂ} {𝒢 : Finpartition Λ} {sJ sF : ℝ≥0}
    (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) : 0 < (sJ : ℝ) := by
  have hJ1 : (1 : ℝ) ≤ J := by linarith only [hst.two_le]
  have h1 : J ^ (-2 : ℝ) ≤ J ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
  rw [Real.rpow_neg_one] at h1
  have h2 : J⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) hst.two_le
  have h3 := hst.one_sub_le (le_refl (sJ : ℝ))
  linarith only [h1, h2, h3]

/-- **The branch and its resolvent converge just after a time of the stop**, and the branch stays the stability branch. -/
theorem contact_tendsto [Nonempty Λ] (hy : Hyps) {B : Base} {c : Cond} {n : ℕ} {J ν₀ η R' ε₂ εd : ℝ} {U : List ℂ}
    {𝒢 : Finpartition Λ} {sJ sF : ℝ≥0} (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) (hM : 0 < M) (hε : 0 ≤ ε₂)
    (hsmall : J ^ (-2 : ℝ) * (bulkC B)⁻¹ + ε₂ ≤ 1 / 2) {H : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hH : Continuous H) (hHerm : ∀ u, (H u).IsHermitian) {t : ℝ≥0} (hJt : sJ ≤ t) (htF : t < sF)
    (hx : pathState sJ t H ∈ stopSet (M := M) c U η n J (J ^ ν₀) R' ε₂ εd sJ sF 𝒢) {z : ℂ} (hz : z ∈ U) :
    Tendsto (fun u : ℝ≥0 => branchOf (walkMatrix c Λ) (H u) u z) (𝓝[≥] t)
        (𝓝 (branchOf (walkMatrix c Λ) (H t) t z)) ∧
      Tendsto (fun u : ℝ≥0 => resOf (walkMatrix c Λ) (H u) u z) (𝓝[≥] t) (𝓝 (resOf (walkMatrix c Λ) (H t) t z)) ∧
      ∀ᶠ u in 𝓝[≥] t, M4.IsStabilityBranch (H u) (walkMatrix c Λ) u z (branchOf (walkMatrix c Λ) (H u) u z) := by
  obtain ⟨hb, him, hjac⟩ := stop_branch_hyps hy hst hM hε hsmall hJt htF.le hx hz
  have hc : ContinuousAt (fun r : ℝ => H r.toNNReal) (t : ℝ) := (hH.comp continuous_real_toNNReal).continuousAt
  have hHe : ∀ᶠ r in 𝓝 (t : ℝ), (H r.toNNReal).IsHermitian := Eventually.of_forall fun r => hHerm _
  have ht0 : 0 < (t : ℝ) := (sJ_pos hst).trans_le hJt
  have ht1 : (t : ℝ) < 1 := (NNReal.coe_lt_coe.2 htF).trans_le hst.sF_le_one
  have hb' : M4.IsStabilityBranch (H (t : ℝ).toNNReal) (walkMatrix c Λ) t z
      (branchOf (walkMatrix c Λ) (H (t : ℝ).toNNReal) t z) := by
    rw [Real.toNNReal_coe]; exact hb
  have him' : 0 < z.im → ∀ x, 0 < (branchOf (walkMatrix c Λ) (H (t : ℝ).toNNReal) t z x).im := by
    rw [Real.toNNReal_coe]; exact fun _ => him
  have hjac' : IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes (resOf (walkMatrix c Λ) (H (t : ℝ).toNNReal) t z)
      (resOf (walkMatrix c Λ) (H (t : ℝ).toNNReal) t z) * cplx (walkMatrix c Λ))) := by
    rw [Real.toNNReal_coe]; exact hjac
  have hcoe := tendsto_coe_nhdsGE t
  refine ⟨?_, ?_, ?_⟩
  · have h := (continuousAt_branchOf_path hy.stability B.hc0 B.hc1 hst.isBox hst.hc hst.hdeg hM hc hHe ht0 ht1 hb' him'
      hjac').tendsto.comp hcoe
    simpa only [Function.comp_def, Real.toNNReal_coe] using h
  · have h := (continuousAt_res_path hy.stability B.hc0 B.hc1 hst.isBox hst.hc hst.hdeg hM hc hHe ht0 ht1 hb' him'
      hjac').tendsto.comp hcoe
    simp only [Function.comp_def, Real.toNNReal_coe] at h
    exact h
  · have h := hcoe.eventually (eventually_isBranch_branchOf hy.stability B.hc0 B.hc1 hst.isBox hst.hc hst.hdeg hM hc hHe
      ht0 ht1 hb' him' hjac')
    simpa only [Real.toNNReal_coe] using h

variable {α : Type*} {l : Filter α}

/-- **The bounds of Definition 8.9 hold eventually** where they are strict at the limit. -/
lemma ev_evolutionCore {S : Matrix Λ Λ ℝ} {η : ℝ} {m : ℂ} {n : ℕ} {R ε₂ t : ℝ} {tk : α → ℝ}
    {Gk : α → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {gk : α → Λ → ℂ} {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : Λ → ℂ}
    (ht : Tendsto tk l (𝓝 t)) (hpos : 0 < 1 - t + η) (hG : Tendsto Gk l (𝓝 G)) (hg : Tendsto gk l (𝓝 g))
    (hK₁ : ContinuousAt (fun u => walkKernel S u m m) t) (hK₂ : ContinuousAt (fun u => walkKernel S u m (conj m)) t)
    (hn : ∀ᶠ k in l, heightLength (1 - tk k) η ≤ n)
    (h1 : ∀ x y, matOpNorm (block G x y) < R ^ 2) (h2 : ∀ x, (R ^ 2)⁻¹ < (g x).im ∧ (g x).im < R ^ 2)
    (h3 : matOpNorm (twoRes G Gᴴ) < 4 * heightLength (1 - t) η ^ 2)
    (h4 : matOpNorm (twoRes G G - walkKernel S t m m) < ε₂ * heightLength (1 - t) η ^ 2)
    (h5 : matOpNorm (twoRes G Gᴴ - walkKernel S t m (conj m)) < ε₂ * heightLength (1 - t) η ^ 2) :
    ∀ᶠ k in l, M4.EvolutionCore S (tk k) η m n R ε₂ (Gk k) (gk k) := by
  have hh := (tendsto_heightLength ht hpos).pow 2
  have hX := ((continuous_twoRes_adj (Λ := Λ) (M := M)).tendsto _).comp hG
  have hXX := ((continuous_twoRes₂ (Λ := Λ) (M := M)).tendsto _).comp (hG.prodMk_nhds hG)
  have e1 : ∀ᶠ k in l, ∀ x y, matOpNorm (block (Gk k) x y) ≤ R ^ 2 :=
    eventually_all.2 fun x => eventually_all.2 fun y =>
      (((continuous_matOpNorm.comp (continuous_block x y)).tendsto _).comp hG).eventually_le_const (h1 x y)
  have e2 : ∀ᶠ k in l, ∀ x, (R ^ 2)⁻¹ ≤ (gk k x).im ∧ (gk k x).im ≤ R ^ 2 :=
    eventually_all.2 fun x => by
      have hx := ((Complex.continuous_im.comp (continuous_apply x)).tendsto _).comp hg
      exact (hx.eventually_const_le (h2 x).1).and (hx.eventually_le_const (h2 x).2)
  have e3 := (((continuous_matOpNorm.tendsto _).comp hX).eventually_lt (hh.const_mul 4) h3).mono fun _ h => h.le
  have e4 := (((continuous_matOpNorm.tendsto _).comp (hXX.sub (hK₁.tendsto.comp ht))).eventually_lt
    (hh.const_mul ε₂) h4).mono fun _ h => h.le
  have e5 := (((continuous_matOpNorm.tendsto _).comp (hX.sub (hK₂.tendsto.comp ht))).eventually_lt
    (hh.const_mul ε₂) h5).mono fun _ h => h.le
  filter_upwards [e1, e2, e3, e4, hn, e5] with k a b c d e f
  exact ⟨a, b, c, d, e, f⟩

/-- **The basic bounds Definition 8.6 hold eventually** where the diagonal change is strict at the
limit. -/
lemma ev_basic {n : ℕ} {L R h : ℝ} {hk : α → ℝ} {G₀ G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {Gk : α → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hG : Tendsto Gk l (𝓝 G)) (hb : M4.BasicBounds n L R h G₀ G)
    (hL : ∀ᶠ k in l, L / 2 ≤ hk k) (hd : ∀ x, matOpNorm (block G x x - block G₀ x x) < (R ^ 2)⁻¹ / 10) :
    ∀ᶠ k in l, M4.BasicBounds n L R (hk k) G₀ (Gk k) := by
  have e : ∀ᶠ k in l, ∀ x, matOpNorm (block (Gk k) x x - block G₀ x x) ≤ (R ^ 2)⁻¹ / 10 :=
    eventually_all.2 fun x =>
      (((continuous_matOpNorm.comp ((continuous_block x x).sub continuous_const)).tendsto _).comp hG).eventually_le_const
        (hd x)
  filter_upwards [hL, e] with k a b
  exact ⟨hb.1, a, fun x => ⟨(hb.2.2 x).1, (hb.2.2 x).2.1, b x⟩⟩

/-- **The path norm bounds hold eventually** where they are strict at the limit. -/
lemma ev_pathNorm {R : ℝ} {Hk : α → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hH : Tendsto Hk l (𝓝 H)) (h1 : matOpNorm H < R ^ 2)
    (h2 : matOpNorm (H - ∑ x, siteProj M x * H * siteProj M x) < R ^ 2) :
    ∀ᶠ k in l, M7.PathNormBound R (Hk k) := by
  have hc : Continuous fun A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ => A - ∑ x, siteProj M x * A * siteProj M x :=
    continuous_id.sub (continuous_finsetSum _ fun x _ => (continuous_const.mul continuous_id).mul continuous_const)
  exact (((continuous_matOpNorm.tendsto _).comp hH).eventually_le_const h1).and
    ((((continuous_matOpNorm.comp hc).tendsto _).comp hH).eventually_le_const h2)

/-- **The block change bound holds eventually** where it is strict at the limit. -/
lemma ev_blockChange {ε : ℝ} {G₀ G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {Gk : α → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hG : Tendsto Gk l (𝓝 G)) (h : ∀ x y, matOpNorm (block (G - G₀) x y) < ε) :
    ∀ᶠ k in l, M7.BlockChangeBound ε G₀ (Gk k) :=
  eventually_all.2 fun x => eventually_all.2 fun y =>
    (((continuous_matOpNorm.comp ((continuous_block x y).comp (continuous_id.sub continuous_const))).tendsto _).comp
      hG).eventually_le_const (h x y)

/-- The displacement error is continuous in `(τ, X, K)` where `τ + η > 0`. -/
lemma continuousAt_displacementError {τ η : ℝ} (hpos : 0 < τ + η) (i : Fin 3) (X K : Matrix Λ Λ ℂ) :
    ContinuousAt (fun p : ℝ × Matrix Λ Λ ℂ × Matrix Λ Λ ℂ => displacementError p.1 η i p.2.1 p.2.2) (τ, X, K) := by
  have : FirstCountableTopology (Matrix Λ Λ ℂ) := inferInstanceAs (FirstCountableTopology (Λ → Λ → ℂ))
  refine tendsto_nhds_iff_seq_tendsto.2 fun u hu => ?_
  exact tendsto_displacementError ((continuous_fst.tendsto _).comp hu) hpos i
    (((continuous_fst.comp continuous_snd).tendsto _).comp hu) (((continuous_snd.comp continuous_snd).tendsto _).comp hu)

/-- **The displacement errors stay at most one** where they are below one at the limit. -/
lemma ev_disp {S : Matrix Λ Λ ℝ} {η t : ℝ} {m : ℂ} {tk : α → ℝ} {Gk : α → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (ht : Tendsto tk l (𝓝 t)) (hpos : 0 < 1 - t + η) (hG : Tendsto Gk l (𝓝 G))
    (hK : ContinuousAt (fun u => walkKernel S u m (conj m)) t)
    (hd : ∀ i, displacementError (1 - t) η i (twoRes G Gᴴ) (walkKernel S t m (conj m)) < 1) :
    ∀ᶠ k in l, ∀ i, displacementError (1 - tk k) η i (twoRes (Gk k) (Gk k)ᴴ) (walkKernel S (tk k) m (conj m)) ≤ 1 := by
  have hX := ((continuous_twoRes_adj (Λ := Λ) (M := M)).tendsto _).comp hG
  have hp := ((tendsto_const_nhds (x := (1 : ℝ))).sub ht).prodMk_nhds (hX.prodMk_nhds (hK.tendsto.comp ht))
  exact eventually_all.2 fun i =>
    ((continuousAt_displacementError hpos i _ _).tendsto.comp hp).eventually_le_const (hd i)

/-- **The equal-sign distance stays at most `ε`** where it is below `ε` at the limit. -/
lemma ev_distSame {η t ε : ℝ} {tk : α → ℝ} {Xk : α → Matrix Λ Λ ℂ} {X : Matrix Λ Λ ℂ} {K : ℝ → Matrix Λ Λ ℂ}
    (ht : Tendsto tk l (𝓝 t)) (hX : Tendsto Xk l (𝓝 X)) (hK : ContinuousAt K t) (h : distSame (1 - t) η X (K t) < ε) :
    ∀ᶠ k in l, distSame (1 - tk k) η (Xk k) (K (tk k)) ≤ ε := by
  have hd : Tendsto (fun k => distSame (1 - tk k) η (Xk k) (K (tk k))) l (𝓝 (distSame (1 - t) η X (K t))) := by
    unfold distSame
    exact ((tendsto_const_nhds.sub ht).add_const η).mul ((continuous_matOpNorm.tendsto _).comp
      (hX.sub (hK.tendsto.comp ht)))
  exact hd.eventually_le_const h

/-- **The cell root mean squares stay at most `ε`** where they are below `ε` at the limit. -/
lemma ev_cells {ε : ℝ} {gk : α → Λ → ℂ} {g : Λ → ℂ} (hg : Tendsto gk l (𝓝 g)) (Q : Finset (Fin 3 → ℤ)) (m : ℂ)
    (h1 : √(boxMean Q (fun x => ‖(g x).im - m.im‖ ^ 2)) < ε) (h2 : rmsDeviation Q g m < ε) :
    ∀ᶠ k in l, √(boxMean Q (fun x => ‖(gk k x).im - m.im‖ ^ 2)) ≤ ε ∧ rmsDeviation Q (gk k) m ≤ ε :=
  ((((continuous_cellRmsIm Q m).tendsto _).comp hg).eventually_le_const h1).and
    ((((continuous_rmsDeviation Q m).tendsto _).comp hg).eventually_le_const h2)

end QD.Propagation
