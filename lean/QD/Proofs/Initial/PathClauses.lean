module

public import QD.Proofs.Initial.PathDefs
public import QD.Proofs.Initial.PoleLimit
public import QD.Lib.BranchRegularity.Limit
public import QD.Lib.BranchRegularity.ClosedBounds
public import QD.Lib.BranchRegularity.Closed

/-!
# Proposition 10.3: the pointwise clauses of the stopping bounds along converging data (§10.2, proof of Proposition 10.3)

The clauses `‖H‖ ≤ C_H`, `|g - m| ≤ M^{-0.49}`, `|(X⁺⁺ - K⁺⁺)_{xy}| ≤ M^{-0.49}f`, `(X⁺)_{xy} ≤ C_pos f`, `Y_{xy} ≤ C_mom f`
and `λ_{xy} ≤ C_op` are inequalities between functions of `(s, H, g)` continuous where the shifted matrix is invertible
(`λ_{xy}` through the smooth level function of `M6PoleLevelClaim`). So they pass to limits (closed step), and their strict
forms persist near the limit (open step).
-/

@[expose] public section

open Filter Topology
open scoped Matrix ComplexConjugate NNReal ENNReal Matrix.Norms.L2Operator

namespace QD.Initial

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The pointwise clauses of `QD.M6.StoppingBounds` (all but the distance and the relative error). -/
def EasyBounds (S : Matrix Λ Λ ℝ) (Cpr q CH Cpos Cmom Cop : ℝ) (s η : ℝ) (z m : ℂ)
    (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : Λ → ℂ) : Prop :=
  matOpNorm H' ≤ CH ∧
  (∀ x, ‖g x - m‖ ≤ (M : ℝ) ^ (-0.49 : ℝ)) ∧
  (∀ x y, ‖(twoRes (shiftedResolvent H' S s z g) (shiftedResolvent H' S s z g) - walkKernel S s m m) x y‖ ≤
    (M : ℝ) ^ (-0.49 : ℝ) * M6.sqProfile Cpr q (heightLength (1 - s) η) x.1 y.1) ∧
  (∀ x y, (twoRes (shiftedResolvent H' S s z g) (shiftedResolvent H' S s z g)ᴴ x y).re ≤
    Cpos * M6.sqProfile Cpr q (heightLength (1 - s) η) x.1 y.1) ∧
  (∀ x y, M6.blockMoment (shiftedResolvent H' S s z g) x y ≤ Cmom * M6.sqProfile Cpr q (heightLength (1 - s) η) x.1 y.1) ∧
  ∀ x y, ∀ lam : ℝ,
    M6.IsPoleLevel Cop (M6.scaledDilation Cpr q (heightLength (1 - s) η) (shiftedResolvent H' S s z g) x y) lam → lam ≤ Cop

/-- The strict pointwise clauses. -/
def EasyStrict (S : Matrix Λ Λ ℝ) (Cpr q CH Cpos Cmom Cop : ℝ) (s η : ℝ) (z m : ℂ)
    (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : Λ → ℂ) : Prop :=
  matOpNorm H' < CH ∧
  (∀ x, ‖g x - m‖ < (M : ℝ) ^ (-0.49 : ℝ)) ∧
  (∀ x y, ‖(twoRes (shiftedResolvent H' S s z g) (shiftedResolvent H' S s z g) - walkKernel S s m m) x y‖ <
    (M : ℝ) ^ (-0.49 : ℝ) * M6.sqProfile Cpr q (heightLength (1 - s) η) x.1 y.1) ∧
  (∀ x y, (twoRes (shiftedResolvent H' S s z g) (shiftedResolvent H' S s z g)ᴴ x y).re <
    Cpos * M6.sqProfile Cpr q (heightLength (1 - s) η) x.1 y.1) ∧
  (∀ x y, M6.blockMoment (shiftedResolvent H' S s z g) x y < Cmom * M6.sqProfile Cpr q (heightLength (1 - s) η) x.1 y.1) ∧
  ∀ x y, ∀ lam : ℝ,
    M6.IsPoleLevel Cop (M6.scaledDilation Cpr q (heightLength (1 - s) η) (shiftedResolvent H' S s z g) x y) lam → lam < Cop

lemma easyStrict_of_strict {S : Matrix Λ Λ ℝ} {Cpr q CH Cpos Cmom Cop s η : ℝ} {z m : ℂ}
    {H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : Λ → ℂ} (h : StrictBounds S Cpr q CH Cpos Cmom Cop s η z m H' g) :
    EasyStrict S Cpr q CH Cpos Cmom Cop s η z m H' g :=
  ⟨h.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

lemma easy_of_stoppingBounds {S : Matrix Λ Λ ℝ} {Cpr q CH Cpos Cmom Cop s η : ℝ} {z m : ℂ}
    {H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : Λ → ℂ} (h : M6.StoppingBounds S Cpr q CH Cpos Cmom Cop s η z m H' g) :
    EasyBounds S Cpr q CH Cpos Cmom Cop s η z m H' g :=
  ⟨h.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

/-- The squared profile is continuous in the length. -/
lemma continuousAt_sqProfile {Cpr q h : ℝ} (hC : 0 < Cpr) (hq : 0 < q) (hh : 0 < h) (x y : Fin 3 → ℤ) :
    ContinuousAt (fun J => M6.sqProfile Cpr q J x y) h := by
  unfold M6.sqProfile
  have h2 : (0 : ℝ) < 1 + (supDist x y : ℝ) / (Cpr * q * h) := by positivity
  refine continuousAt_const.mul ?_
  refine ContinuousAt.rpow_const ?_ (Or.inl h2.ne')
  exact continuousAt_const.add (continuousAt_const.div (continuousAt_const.mul continuousAt_id) (by positivity))

lemma sqProfile_pos {Cpr q h : ℝ} (hC : 0 < Cpr) (hq : 0 < q) (hh : 0 < h) (x y : Fin 3 → ℤ) :
    0 < M6.sqProfile Cpr q h x y := by
  unfold M6.sqProfile
  have h2 : (0 : ℝ) < 1 + (supDist x y : ℝ) / (Cpr * q * h) := by positivity
  positivity

lemma continuous_blockMoment (x y : Λ) :
    Continuous fun G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ => M6.blockMoment G x y := by
  unfold M6.blockMoment
  exact continuous_const.mul
    (((QD.Lib.BranchRegularity.continuous_schattenNorm (by norm_num)).comp
      (QD.Lib.BranchRegularity.continuous_block x y)).pow 2)

/-- The level of the scaled dilation, as a function of the scaled block. -/
lemma poleLevel_eq (hPL : QD.M6PoleLevelClaim.Stmt) (hM : 1 ≤ M) {Cop Cpr q h : ℝ} (hCop : 16 < Cop) (hC : 0 < Cpr)
    (hq : 0 < q) (hh : 0 < h) {F : Matrix (Fin M) (Fin M) ℂ → ℝ}
    (hF : ∀ B : Matrix (Fin M) (Fin M) ℂ, M6.IsPoleLevel Cop (dilation B) (F B))
    (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) (lam : ℝ)
    (hlam : M6.IsPoleLevel Cop (M6.scaledDilation Cpr q h G x y) lam) :
    lam = F ((((profile Cpr q h x.1 y.1)⁻¹ : ℝ) : ℂ) • block G x y) := by
  obtain ⟨huniq, -, -⟩ := hPL M hM Cop hCop
  have hr : 0 < (profile Cpr q h x.1 y.1)⁻¹ := inv_pos.2 (profile_pos' hC hq hh x.1 y.1)
  obtain ⟨lam₀, -, hu⟩ := (huniq _ (block G x y) hr).1
  have hF₀ : M6.IsPoleLevel Cop (M6.scaledDilation Cpr q h G x y)
      (F ((((profile Cpr q h x.1 y.1)⁻¹ : ℝ) : ℂ) • block G x y)) := by
    unfold M6.scaledDilation
    rw [smul_dilation]
    exact hF _
  exact (hu lam hlam).trans (hu _ hF₀).symm

section Data

variable {S : Matrix Λ Λ ℝ} {Cpr q CH Cpos Cmom Cop η : ℝ} {z m : ℂ} {α : Type*} {l : Filter α} {sk : α → ℝ} {s : ℝ}
  {Hk : α → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {gk : α → Λ → ℂ} {g : Λ → ℂ}

/-- The quantities of the pointwise clauses converge along converging data. -/
lemma tendsto_quantities (hs : Tendsto sk l (𝓝 s)) (hH : Tendsto Hk l (𝓝 H)) (hg : Tendsto gk l (𝓝 g))
    (hu : IsUnit (shiftedArg H S s z g))
    (hK : Tendsto (fun k => walkKernel S (sk k) m m) l (𝓝 (walkKernel S s m m)))
    (hh : Tendsto (fun k => heightLength (1 - sk k) η) l (𝓝 (heightLength (1 - s) η)))
    (hhpos : 0 < heightLength (1 - s) η) (hC : 0 < Cpr) (hq : 0 < q) :
    Tendsto (fun k => shiftedResolvent (Hk k) S (sk k) z (gk k)) l (𝓝 (shiftedResolvent H S s z g)) ∧
    Tendsto (fun k => matOpNorm (Hk k)) l (𝓝 (matOpNorm H)) ∧
    (∀ x, Tendsto (fun k => ‖gk k x - m‖) l (𝓝 ‖g x - m‖)) ∧
    (∀ x y, Tendsto (fun k => ‖(twoRes (shiftedResolvent (Hk k) S (sk k) z (gk k)) (shiftedResolvent (Hk k) S (sk k) z (gk k)) - walkKernel S (sk k) m m) x y‖) l
      (𝓝 ‖(twoRes (shiftedResolvent H S s z g) (shiftedResolvent H S s z g) - walkKernel S s m m) x y‖)) ∧
    (∀ x y, Tendsto (fun k => (twoRes (shiftedResolvent (Hk k) S (sk k) z (gk k)) (shiftedResolvent (Hk k) S (sk k) z (gk k))ᴴ x y).re) l (𝓝 (twoRes (shiftedResolvent H S s z g) (shiftedResolvent H S s z g)ᴴ x y).re)) ∧
    (∀ x y, Tendsto (fun k => M6.blockMoment (shiftedResolvent (Hk k) S (sk k) z (gk k)) x y) l (𝓝 (M6.blockMoment (shiftedResolvent H S s z g) x y))) ∧
    ∀ x y : Λ, ∀ c : ℝ, Tendsto (fun k => c * M6.sqProfile Cpr q (heightLength (1 - sk k) η) x.1 y.1) l
      (𝓝 (c * M6.sqProfile Cpr q (heightLength (1 - s) η) x.1 y.1)) := by
  have hG : Tendsto (fun k => shiftedResolvent (Hk k) S (sk k) z (gk k)) l (𝓝 (shiftedResolvent H S s z g)) := by
    have h3 := ((QD.Lib.BranchRegularity.continuousAt_shiftedResolvent (S := S) (z := z) (q := (H, s, g))
      hu).tendsto).comp (hH.prodMk_nhds (hs.prodMk_nhds hg))
    rw [Function.comp_def] at h3
    exact h3
  set G := shiftedResolvent H S s z g with hGdef
  set Gk := fun k => shiftedResolvent (Hk k) S (sk k) z (gk k) with hGk
  have hX : Tendsto (fun k => twoRes (Gk k) (Gk k)) l (𝓝 (twoRes G G)) := by
    have h3 := (QD.Lib.BranchRegularity.continuous_twoRes.tendsto G).comp hG
    rw [Function.comp_def] at h3
    exact h3
  have hXp : Tendsto (fun k => twoRes (Gk k) (Gk k)ᴴ) l (𝓝 (twoRes G Gᴴ)) := by
    have h3 := (QD.Lib.BranchRegularity.continuous_twoRes_adj.tendsto G).comp hG
    rw [Function.comp_def] at h3
    exact h3
  have hent : ∀ (A : α → Matrix Λ Λ ℂ) (A₀ : Matrix Λ Λ ℂ), Tendsto A l (𝓝 A₀) → ∀ x y,
      Tendsto (fun k => A k x y) l (𝓝 (A₀ x y)) := fun A A₀ hA x y => by
    have h3 := ((continuous_apply y).comp (continuous_apply x) |>.tendsto A₀).comp hA
    rw [Function.comp_def] at h3
    exact h3
  refine ⟨hG, ?_, fun x => ?_, fun x y => ?_, fun x y => ?_, fun x y => ?_, fun x y c => ?_⟩
  · have h3 := (QD.Lib.BranchRegularity.continuous_matOpNorm.tendsto H).comp hH
    rw [Function.comp_def] at h3
    exact h3
  · have h3 := ((continuous_apply x).tendsto g).comp hg
    rw [Function.comp_def] at h3
    exact (h3.sub tendsto_const_nhds).norm
  · exact (hent _ _ (hX.sub hK) x y).norm
  · have h3 := (Complex.continuous_re.tendsto _).comp (hent _ _ hXp x y)
    rw [Function.comp_def] at h3
    exact h3
  · have h3 := ((continuous_blockMoment x y).tendsto G).comp hG
    rw [Function.comp_def] at h3
    exact h3
  · have h3 := (continuousAt_sqProfile hC hq hhpos x.1 y.1).tendsto.comp hh
    rw [Function.comp_def] at h3
    exact tendsto_const_nhds.mul h3

variable (hs : Tendsto sk l (𝓝 s)) (hH : Tendsto Hk l (𝓝 H)) (hg : Tendsto gk l (𝓝 g))
  (hu : IsUnit (shiftedArg H S s z g))
  (hK : Tendsto (fun k => walkKernel S (sk k) m m) l (𝓝 (walkKernel S s m m)))
  (hh : Tendsto (fun k => heightLength (1 - sk k) η) l (𝓝 (heightLength (1 - s) η)))
  (hhpos : 0 < heightLength (1 - s) η)

include hs hH hg hu hK hh hhpos in
/-- **Closed step, pointwise clauses**: they pass to the limit. -/
lemma easyBounds_of_tendsto (hPL : QD.M6PoleLevelClaim.Stmt) (hM : 1 ≤ M) (hC : 0 < Cpr) (hq : 0 < q)
    (hCop : 16 < Cop) [l.NeBot] (hev : ∀ᶠ k in l, EasyBounds S Cpr q CH Cpos Cmom Cop (sk k) η z m (Hk k) (gk k)) :
    EasyBounds S Cpr q CH Cpos Cmom Cop s η z m H g := by
  obtain ⟨hG, h1, h2, h3, h4, h5, h6⟩ := tendsto_quantities (Cpr := Cpr) (q := q) hs hH hg hu hK hh hhpos hC hq
  refine ⟨le_of_tendsto h1 (hev.mono fun k hk => hk.1), fun x => ?_, fun x y => ?_, fun x y => ?_, fun x y => ?_,
    fun x y => ?_⟩
  · exact le_of_tendsto_of_tendsto (h2 x) tendsto_const_nhds (hev.mono fun k hk => hk.2.1 x)
  · exact le_of_tendsto_of_tendsto (h3 x y) (h6 x y _) (hev.mono fun k hk => hk.2.2.1 x y)
  · exact le_of_tendsto_of_tendsto (h4 x y) (h6 x y _) (hev.mono fun k hk => hk.2.2.2.1 x y)
  · exact le_of_tendsto_of_tendsto (h5 x y) (h6 x y _) (hev.mono fun k hk => hk.2.2.2.2.1 x y)
  · exact poleLevel_le_of_tendsto hPL hM hCop hC hq hG hh hhpos x y (hev.mono fun k hk => hk.2.2.2.2.2 x y)

include hs hH hg hu hK hh hhpos in
/-- **Open step, pointwise clauses**: strict at the limit, they hold nearby. -/
lemma eventually_easyBounds (hPL : QD.M6PoleLevelClaim.Stmt) (hM : 1 ≤ M) (hC : 0 < Cpr) (hq : 0 < q)
    (hCop : 16 < Cop) (hstr : EasyStrict S Cpr q CH Cpos Cmom Cop s η z m H g) :
    ∀ᶠ k in l, EasyBounds S Cpr q CH Cpos Cmom Cop (sk k) η z m (Hk k) (gk k) := by
  obtain ⟨hG, h1, h2, h3, h4, h5, h6⟩ := tendsto_quantities (Cpr := Cpr) (q := q) hs hH hg hu hK hh hhpos hC hq
  obtain ⟨-, ⟨F, hF, hFc⟩, -⟩ := hPL M hM Cop hCop
  have hpole : ∀ x y : Λ, ∀ᶠ k in l, ∀ lam : ℝ, M6.IsPoleLevel Cop (M6.scaledDilation Cpr q
      (heightLength (1 - sk k) η) (shiftedResolvent (Hk k) S (sk k) z (gk k)) x y) lam → lam ≤ Cop := by
    intro x y
    set B : α → Matrix (Fin M) (Fin M) ℂ := fun k => (((profile Cpr q (heightLength (1 - sk k) η) x.1 y.1)⁻¹ : ℝ) : ℂ) •
      block (shiftedResolvent (Hk k) S (sk k) z (gk k)) x y with hB
    set B₀ : Matrix (Fin M) (Fin M) ℂ := (((profile Cpr q (heightLength (1 - s) η) x.1 y.1)⁻¹ : ℝ) : ℂ) •
      block (shiftedResolvent H S s z g) x y with hB₀
    have hp : Tendsto (fun k => profile Cpr q (heightLength (1 - sk k) η) x.1 y.1) l
        (𝓝 (profile Cpr q (heightLength (1 - s) η) x.1 y.1)) :=
      (continuousAt_profile hC hq hhpos x.1 y.1).tendsto.comp hh
    have hBt : Tendsto B l (𝓝 B₀) :=
      ((Complex.continuous_ofReal.tendsto _).comp (hp.inv₀ (profile_pos' hC hq hhpos x.1 y.1).ne')).smul
        (((QD.Lib.BranchRegularity.continuous_block x y).tendsto _).comp hG)
    have hlev : F B₀ < Cop := by
      refine hstr.2.2.2.2.2 x y _ ?_
      unfold M6.scaledDilation
      rw [smul_dilation]
      exact hF _
    have hFk : ∀ᶠ k in l, F (B k) < Cop := ((hFc.continuous.tendsto B₀).comp hBt).eventually (gt_mem_nhds hlev)
    have hpos : ∀ᶠ k in l, 0 < heightLength (1 - sk k) η := hh.eventually (lt_mem_nhds hhpos)
    filter_upwards [hFk, hpos] with k hk hk' lam hlam
    rw [poleLevel_eq hPL hM hCop hC hq hk' hF _ x y lam hlam]
    exact hk.le
  have hall : ∀ {P : Λ → Λ → α → Prop}, (∀ x y, ∀ᶠ k in l, P x y k) → ∀ᶠ k in l, ∀ x y, P x y k := fun h =>
    eventually_all.2 fun x => eventually_all.2 fun y => h x y
  filter_upwards [h1.eventually (gt_mem_nhds hstr.1), eventually_all.2 fun x =>
      (h2 x).eventually (gt_mem_nhds (hstr.2.1 x)),
    hall fun x y => (h3 x y).eventually_lt (h6 x y _) (hstr.2.2.1 x y),
    hall fun x y => (h4 x y).eventually_lt (h6 x y _) (hstr.2.2.2.1 x y),
    hall fun x y => (h5 x y).eventually_lt (h6 x y _) (hstr.2.2.2.2.1 x y), hall hpole] with k k1 k2 k3 k4 k5 k6
  exact ⟨k1.le, fun x => (k2 x).le, fun x y => (k3 x y).le, fun x y => (k4 x y).le, fun x y => (k5 x y).le, k6⟩

end Data

end QD.Initial
