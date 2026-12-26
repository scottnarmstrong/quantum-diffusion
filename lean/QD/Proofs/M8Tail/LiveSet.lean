module

public import QD.Lib.BranchRegularity.ClosedBounds
public import QD.Defs.M3.Data

/-!
# The closed set of live inputs for the exit time on a stretch (proof of Lemma 13.9)

"Use the event at `s₁` that the data have reached that time and satisfy the bounds there, and integrate with the predictable
stopped integrands." The stop on a continuous stretch is the exit of `(t, H_t, H_r)` from a closed set of inputs (`H_r` a fixed
reference input at the time `t_r`, whose trace field gives the weights). The conditions are written with the trace field `g`, the
resolvent `G`, the inverse Jacobian `J`, the walk kernel `K` and the reference `g_r`, `G_r` as unknowns (`LiveAt`), so that they
are closed; the unknowns are bounded, so the set of inputs with a solution is closed (`isClosed_liveSet`). The conditions are the
non-strict forms of the consequences of the stop clauses used by Lemma 7.7 and Lemma 7.8 (`live_noise`, `live_data`):
blocks, `Im g`, `‖X⁺‖ ≤ 4h²`, `‖X⁺⁺ - K⁺⁺‖ ≤ ε₂h²`, (7.1), `‖𝓘‖ ≤ 2`, and `|g - g_r| ≤ b` for the weights. The length
`h` is an argument of `LiveAt`; in `liveSet` it is the length frozen after `t₁`, which is the length on `[t₀, t₁]`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M8Tail

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The closed conditions at a live time `t` with length `h`, input `H`, reference input `Hr` at `tr`, on the unknowns `g`, `G`,
`J`, `K`, `gr`, `Gr`. -/
structure LiveAt (S : Matrix Λ Λ ℝ) (z m : ℂ) (tr R ε₂ υ b B t h : ℝ) (H Hr : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (g : Λ → ℂ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (J K : Matrix Λ Λ ℂ) (gr : Λ → ℂ)
    (Gr : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop where
  inv : shiftedArg H S t z g * G = 1
  solves : ∀ x, g x = siteTrace G x
  upper : ∀ x, 0 ≤ (g x).im
  invJ : (1 - ((1 - t : ℝ) : ℂ) • (twoRes G G * cplx S)) * J = 1
  normJ : ‖J‖ ≤ 2
  invK : (walkLambda m m • (1 : Matrix Λ Λ ℂ) - (t : ℂ) • cplx S) * K = 1
  block : ∀ x y, ‖block G x y‖ ≤ R ^ 2
  imLow : ∀ x, (R ^ 2)⁻¹ ≤ (g x).im
  imUp : ∀ x, (g x).im ≤ R ^ 2
  ward : ‖twoRes G Gᴴ‖ ≤ 4 * h ^ 2
  same : ‖twoRes G G - K‖ ≤ ε₂ * h ^ 2
  fourth : ∀ x₀ ψ, M3.IsUnitVec ψ → √(∑ x, M3.columnWeight G x₀ ψ x ^ 2) ≤ υ * h
  fourthH : ∀ x₀ ψ, M3.IsUnitVec ψ → √(∑ x, M3.columnWeight Gᴴ x₀ ψ x ^ 2) ≤ υ * h
  refInv : shiftedArg Hr S tr z gr * Gr = 1
  refSolves : ∀ x, gr x = siteTrace Gr x
  refUpper : ∀ x, 0 ≤ (gr x).im
  close : ∀ x, ‖g x - gr x‖ ≤ b
  normg : ‖g‖ ≤ B
  normG : ‖G‖ ≤ B
  normK : ‖K‖ ≤ B
  normgr : ‖gr‖ ≤ B
  normGr : ‖Gr‖ ≤ B

/-- The unknowns `(g, G, J, K, gr, Gr)`. -/
abbrev LiveUnknowns (Λ : Finset (Fin 3 → ℤ)) (M : ℕ) : Type :=
  (Λ → ℂ) × Matrix (Λ × Fin M) (Λ × Fin M) ℂ × Matrix Λ Λ ℂ × Matrix Λ Λ ℂ × (Λ → ℂ) × Matrix (Λ × Fin M) (Λ × Fin M) ℂ

/-- The states `(t, H, Hr)`. -/
abbrev LiveState (Λ : Finset (Fin 3 → ℤ)) (M : ℕ) : Type :=
  ℝ × Matrix (Λ × Fin M) (Λ × Fin M) ℂ × Matrix (Λ × Fin M) (Λ × Fin M) ℂ

/-- The length frozen after `t₁`. -/
noncomputable def frozenLen (t₁ η t : ℝ) : ℝ :=
  heightLength (1 - min t t₁) η

lemma frozenLen_eq {t₁ η t : ℝ} (ht : t ≤ t₁) : frozenLen t₁ η t = heightLength (1 - t) η := by
  rw [frozenLen, min_eq_left ht]

lemma continuous_frozenLen {t₁ η : ℝ} (hη : 0 < 1 - t₁ + η) : Continuous (frozenLen t₁ η) := by
  unfold frozenLen heightLength
  refine Continuous.rpow_const (by fun_prop) fun t => Or.inl ?_
  have := min_le_right t t₁
  exact (show 0 < 1 - min t t₁ + η by linarith).ne'

/-- The live states on `[t₀, t₁]`: those with a solution of the conditions. -/
def liveSet (S : Matrix Λ Λ ℝ) (z m : ℂ) (tr R ε₂ υ b B t₀ t₁ : ℝ) : Set (LiveState Λ M) :=
  {p | p.1 ∈ Set.Icc t₀ t₁ ∧ ∃ g G J K gr Gr,
    LiveAt S z m tr R ε₂ υ b B p.1 (frozenLen t₁ z.im p.1) p.2.1 p.2.2 g G J K gr Gr}

open QD.Lib.BranchRegularity in
/-- The conditions cut out a closed set of states and unknowns. -/
lemma isClosed_liveZ (S : Matrix Λ Λ ℝ) (z m : ℂ) (tr R ε₂ υ b B t₀ t₁ : ℝ) (K : Set (LiveUnknowns Λ M))
    {hl : ℝ → ℝ} (hlc : Continuous hl) (Z : Set (LiveState Λ M × K))
    (hZ : Z = {q | q.1.1 ∈ Set.Icc t₀ t₁ ∧ LiveAt S z m tr R ε₂ υ b B q.1.1 (hl q.1.1) q.1.2.1
      q.1.2.2 q.2.1.1 q.2.1.2.1 q.2.1.2.2.1 q.2.1.2.2.2.1 q.2.1.2.2.2.2.1 q.2.1.2.2.2.2.2}) : IsClosed Z := by
  have ht : Continuous fun q : LiveState Λ M × K => q.1.1 := by fun_prop
  have hH : Continuous fun q : LiveState Λ M × K => q.1.2.1 := by fun_prop
  have hHr : Continuous fun q : LiveState Λ M × K => q.1.2.2 := by fun_prop
  have hu : Continuous fun q : LiveState Λ M × K => (q.2 : LiveUnknowns Λ M) := by fun_prop
  have hg : Continuous fun q : LiveState Λ M × K => q.2.1.1 := continuous_fst.comp hu
  have hG : Continuous fun q : LiveState Λ M × K => q.2.1.2.1 := (continuous_fst.comp continuous_snd).comp hu
  have hJ : Continuous fun q : LiveState Λ M × K => q.2.1.2.2.1 :=
    (continuous_fst.comp (continuous_snd.comp continuous_snd)).comp hu
  have hK : Continuous fun q : LiveState Λ M × K => q.2.1.2.2.2.1 :=
    (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).comp hu
  have hgr : Continuous fun q : LiveState Λ M × K => q.2.1.2.2.2.2.1 := (continuous_fst.comp
    (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))).comp hu
  have hGr : Continuous fun q : LiveState Λ M × K => q.2.1.2.2.2.2.2 := (continuous_snd.comp
    (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))).comp hu
  have hτ : Continuous fun q : LiveState Λ M × K => ((1 - q.1.1 : ℝ) : ℂ) := by fun_prop
  have hA : Continuous fun q : LiveState Λ M × K => shiftedArg q.1.2.1 S q.1.1 z q.2.1.1 :=
    (continuous_shiftedArg S z).comp (hH.prodMk (ht.prodMk hg))
  have hAr : Continuous fun q : LiveState Λ M × K => shiftedArg q.1.2.2 S tr z q.2.1.2.2.2.2.1 :=
    (continuous_shiftedArg S z).comp (hHr.prodMk (continuous_const.prodMk hgr))
  have htwo : Continuous fun q : LiveState Λ M × K => twoRes q.2.1.2.1 q.2.1.2.1 := continuous_twoRes.comp hG
  have htwoH : Continuous fun q : LiveState Λ M × K => twoRes q.2.1.2.1 q.2.1.2.1ᴴ := continuous_twoRes_adj.comp hG
  have hl' : Continuous fun q : LiveState Λ M × K => hl q.1.1 := hlc.comp ht
  have hst : Continuous fun Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ => fun x => siteTrace Z x := by
    refine continuous_pi fun x => ?_
    unfold siteTrace
    exact continuous_const.mul (continuous_finsetSum _ fun a _ => continuous_id.matrix_elem _ _)
  have hcw : ∀ (x₀ : Λ) (ψ : Fin M → ℂ), Continuous fun G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ =>
      √(∑ x, M3.columnWeight G x₀ ψ x ^ 2) := fun x₀ ψ =>
    Real.continuous_sqrt.comp (continuous_finsetSum _ fun x _ => (continuous_columnWeight x₀ ψ x).pow 2)
  have key : Z = {q | q.1.1 ∈ Set.Icc t₀ t₁} ∩
      ({q | shiftedArg q.1.2.1 S q.1.1 z q.2.1.1 * q.2.1.2.1 = 1} ∩
      ((⋂ x, {q | q.2.1.1 x = siteTrace q.2.1.2.1 x}) ∩
      ((⋂ x, {q | 0 ≤ (q.2.1.1 x).im}) ∩
      ({q | (1 - ((1 - q.1.1 : ℝ) : ℂ) • (twoRes q.2.1.2.1 q.2.1.2.1 * cplx S)) * q.2.1.2.2.1 = 1} ∩
      ({q | ‖q.2.1.2.2.1‖ ≤ 2} ∩
      ({q | (walkLambda m m • (1 : Matrix Λ Λ ℂ) - (q.1.1 : ℂ) • cplx S) * q.2.1.2.2.2.1 = 1} ∩
      ((⋂ x, ⋂ y, {q | ‖block q.2.1.2.1 x y‖ ≤ R ^ 2}) ∩
      ((⋂ x, {q | (R ^ 2)⁻¹ ≤ (q.2.1.1 x).im}) ∩
      ((⋂ x, {q | (q.2.1.1 x).im ≤ R ^ 2}) ∩
      ({q | ‖twoRes q.2.1.2.1 q.2.1.2.1ᴴ‖ ≤ 4 * hl q.1.1 ^ 2} ∩
      ({q | ‖twoRes q.2.1.2.1 q.2.1.2.1 - q.2.1.2.2.2.1‖ ≤ ε₂ * hl q.1.1 ^ 2} ∩
      ((⋂ x₀, ⋂ ψ, ⋂ (_ : M3.IsUnitVec ψ), {q | √(∑ x, M3.columnWeight q.2.1.2.1 x₀ ψ x ^ 2) ≤ υ * hl q.1.1}) ∩
      ((⋂ x₀, ⋂ ψ, ⋂ (_ : M3.IsUnitVec ψ), {q | √(∑ x, M3.columnWeight q.2.1.2.1ᴴ x₀ ψ x ^ 2) ≤ υ * hl q.1.1}) ∩
      ({q | shiftedArg q.1.2.2 S tr z q.2.1.2.2.2.2.1 * q.2.1.2.2.2.2.2 = 1} ∩
      ((⋂ x, {q | q.2.1.2.2.2.2.1 x = siteTrace q.2.1.2.2.2.2.2 x}) ∩
      ((⋂ x, {q | 0 ≤ (q.2.1.2.2.2.2.1 x).im}) ∩
      ((⋂ x, {q | ‖q.2.1.1 x - q.2.1.2.2.2.2.1 x‖ ≤ b}) ∩
      ({q | ‖q.2.1.1‖ ≤ B} ∩ ({q | ‖q.2.1.2.1‖ ≤ B} ∩ ({q | ‖q.2.1.2.2.2.1‖ ≤ B} ∩
      ({q | ‖q.2.1.2.2.2.2.1‖ ≤ B} ∩ {q | ‖q.2.1.2.2.2.2.2‖ ≤ B}))))))))))))))))))))) := by
    rw [hZ]
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨h0, h⟩
      exact ⟨h0, h.inv, h.solves, h.upper, h.invJ, h.normJ, h.invK, h.block, h.imLow, h.imUp, h.ward, h.same,
        h.fourth, h.fourthH, h.refInv, h.refSolves, h.refUpper, h.close, h.normg, h.normG, h.normK, h.normgr,
        h.normGr⟩
    · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21,
        h22⟩
      exact ⟨h0, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21,
        h22⟩⟩
  rw [key]
  refine (isClosed_Icc.preimage ht).inter ?_
  refine (isClosed_eq (hA.matrix_mul hG) continuous_const).inter ?_
  refine (isClosed_iInter fun x => isClosed_eq ((continuous_apply x).comp hg)
    ((continuous_apply x).comp (hst.comp hG))).inter ?_
  refine (isClosed_iInter fun x => isClosed_le continuous_const
    (Complex.continuous_im.comp ((continuous_apply x).comp hg))).inter ?_
  refine (isClosed_eq ((continuous_const.sub (hτ.smul (htwo.matrix_mul continuous_const))).matrix_mul hJ)
    continuous_const).inter ?_
  refine (isClosed_le hJ.norm continuous_const).inter ?_
  refine (isClosed_eq ((continuous_const.sub ((Complex.continuous_ofReal.comp ht).smul continuous_const)).matrix_mul
    hK) continuous_const).inter ?_
  refine (isClosed_iInter fun x => isClosed_iInter fun y =>
    isClosed_le ((continuous_block x y).comp hG).norm continuous_const).inter ?_
  refine (isClosed_iInter fun x => isClosed_le continuous_const
    (Complex.continuous_im.comp ((continuous_apply x).comp hg))).inter ?_
  refine (isClosed_iInter fun x => isClosed_le
    (Complex.continuous_im.comp ((continuous_apply x).comp hg)) continuous_const).inter ?_
  refine (isClosed_le htwoH.norm (continuous_const.mul (hl'.pow 2))).inter ?_
  refine (isClosed_le (htwo.sub hK).norm (continuous_const.mul (hl'.pow 2))).inter ?_
  refine (isClosed_iInter fun x₀ => isClosed_iInter fun ψ => isClosed_iInter fun _ =>
    isClosed_le ((hcw x₀ ψ).comp hG) (continuous_const.mul hl')).inter ?_
  refine (isClosed_iInter fun x₀ => isClosed_iInter fun ψ => isClosed_iInter fun _ =>
    isClosed_le ((hcw x₀ ψ).comp hG.matrix_conjTranspose) (continuous_const.mul hl')).inter ?_
  refine (isClosed_eq (hAr.matrix_mul hGr) continuous_const).inter ?_
  refine (isClosed_iInter fun x => isClosed_eq ((continuous_apply x).comp hgr)
    ((continuous_apply x).comp (hst.comp hGr))).inter ?_
  refine (isClosed_iInter fun x => isClosed_le continuous_const
    (Complex.continuous_im.comp ((continuous_apply x).comp hgr))).inter ?_
  refine (isClosed_iInter fun x => isClosed_le
    (((continuous_apply x).comp hg).sub ((continuous_apply x).comp hgr)).norm continuous_const).inter ?_
  exact (isClosed_le hg.norm continuous_const).inter ((isClosed_le hG.norm continuous_const).inter
    ((isClosed_le hK.norm continuous_const).inter ((isClosed_le hgr.norm continuous_const).inter
      (isClosed_le hGr.norm continuous_const))))

/-- The set of live states is closed. -/
theorem isClosed_liveSet (S : Matrix Λ Λ ℝ) (z m : ℂ) (tr R ε₂ υ b B t₀ t₁ : ℝ) (hη : 0 < 1 - t₁ + z.im) (hB : 2 ≤ B) :
    IsClosed (liveSet (M := M) S z m tr R ε₂ υ b B t₀ t₁) := by
  set K : Set (LiveUnknowns Λ M) := Metric.closedBall 0 B ×ˢ Metric.closedBall 0 B ×ˢ Metric.closedBall 0 B ×ˢ
    Metric.closedBall 0 B ×ˢ Metric.closedBall 0 B ×ˢ Metric.closedBall 0 B with hK
  have hKc : IsCompact K := (isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod
    ((isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod
      (isCompact_closedBall _ _)))))
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  set hl : ℝ → ℝ := frozenLen t₁ z.im with hhl
  set Z : Set (LiveState Λ M × K) := {q | q.1.1 ∈ Set.Icc t₀ t₁ ∧ LiveAt S z m tr R ε₂ υ b B q.1.1 (hl q.1.1) q.1.2.1
    q.1.2.2 q.2.1.1 q.2.1.2.1 q.2.1.2.2.1 q.2.1.2.2.2.1 q.2.1.2.2.2.2.1 q.2.1.2.2.2.2.2} with hZ
  have himage : liveSet (M := M) S z m tr R ε₂ υ b B t₀ t₁ = Prod.fst '' Z := by
    ext p
    constructor
    · rintro ⟨hp, g, G, J, K', gr, Gr, h⟩
      have hmem : (g, G, J, K', gr, Gr) ∈ K := by
        simp only [hK, Set.mem_prod, mem_closedBall_zero_iff]
        exact ⟨h.normg, h.normG, h.normJ.trans hB, h.normK, h.normgr, h.normGr⟩
      exact ⟨(p, ⟨_, hmem⟩), ⟨hp, h⟩, rfl⟩
    · rintro ⟨q, ⟨hq, h⟩, rfl⟩
      exact ⟨hq, _, _, _, _, _, _, h⟩
  rw [himage]
  refine isClosedMap_fst_of_compactSpace _ ?_
  exact isClosed_liveZ S z m tr R ε₂ υ b B t₀ t₁ K (continuous_frozenLen hη) Z hZ

end QD.M8Tail
