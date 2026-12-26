module

public import QD.Defs.M2.Ito
public import QD.Defs.M1.Shifted
public import QD.Lib.MatrixNorms
public import QD.Lib.M6Path

/-!
# `M6TraceClaim`: the closed set of the inputs with a nearby solution and the two coefficient bounds

The conditions are written with the inverses `G` and `J` as further unknowns, so that each is closed; the unknowns lie in a
compact set, hence the set of inputs is closed.
-/

@[expose] public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.M6TraceClaim

open QD.Lib.M6Path

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The trace coefficient with the inverse Jacobian `J` as an argument. -/
noncomputable def coeffJ (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (J : Matrix Λ Λ ℂ)
    (V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Λ → ℂ :=
  -(J *ᵥ siteTraces (G * V * G))

/-- The drift of the trace field at a root with the inverse Jacobian `J` as an argument. -/
noncomputable def driftJ (S : Matrix Λ Λ ℝ) (t : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (J : Matrix Λ Λ ℂ)
    (b : Root Λ) : Λ → ℂ :=
  J *ᵥ siteTraces (G *
    (∑ ι ∈ Finset.univ.filter (fun ι : CubeDirection Λ M => ι.root = b),
      ((direction S ι - ((1 - t : ℝ) : ℂ) • orbDiag (cplx S *ᵥ coeffJ G J (direction S ι))) * G *
          (direction S ι - ((1 - t : ℝ) : ℂ) • orbDiag (cplx S *ᵥ coeffJ G J (direction S ι))) -
        direction S ι * G * direction S ι)) * G)

/-- The fixed data of the closed set. -/
structure Data (Λ : Finset (Fin 3 → ℤ)) (M : ℕ) where
  S : Matrix Λ Λ ℝ
  z : ℂ
  m : ℂ
  T : ℝ
  ε : ℝ
  c : ℝ
  C : ℝ
  Cq : ℝ

/-- The length `h`, frozen after the time `T`. -/
noncomputable def Data.len (P : Data Λ M) (t : ℝ) : ℝ :=
  heightLength (1 - min t P.T) P.z.im

/-- The conditions on an input `H'` at time `t`, the trace field `g`, the resolvent `G` and the inverse Jacobian `J`. -/
structure Data.Cond (P : Data Λ M) (t : ℝ) (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : Λ → ℂ)
    (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (J : Matrix Λ Λ ℂ) : Prop where
  inv : shiftedArg H' P.S t P.z g * G = 1
  solves : ∀ x, g x = siteTrace G x
  upper : 0 < P.z.im → ∀ x, 0 ≤ (g x).im
  floor : ∀ x, P.c * (P.len t ^ 2)⁻¹ ≤ P.z.im + (1 - t) * (P.S *ᵥ fun y => (g y).im) x
  normG : ‖G‖ ≤ P.C * P.len t ^ 2
  close : ∀ x, ‖g x - P.m‖ ≤ P.ε
  invJ : (1 - ((1 - t : ℝ) : ℂ) • (twoRes G G * cplx P.S)) * J = 1
  normJ : ‖J‖ ≤ P.C
  bracket : ∀ x, ∑ ι : CubeDirection Λ M, ‖coeffJ G J (direction P.S ι) x‖ ^ 2 ≤ P.Cq * P.len t / (M : ℝ) ^ 2
  drift : ∀ x, ∑ b : Root Λ, ‖driftJ P.S t G J b x‖ ≤ P.Cq * P.len t ^ (3 / 2 : ℝ) / (M : ℝ) ^ 2

/-- The inputs `(t, v)` for which the conditions have a solution. -/
def Data.good (P : Data Λ M) : Set (ℝ × (CubeDirection Λ M → ℝ)) :=
  {p | p.1 ∈ Set.Icc 0 P.T ∧ ∃ g G J, P.Cond p.1 (input P.S p.2) g G J}

lemma Data.isClosed_good (P : Data Λ M) (hT : 0 < 1 - P.T + P.z.im) (hC : 0 ≤ P.C) (B : ℝ) (hB : ∀ t, P.len t ≤ B)
    (hm : ∀ g : Λ → ℂ, (∀ x, ‖g x - P.m‖ ≤ P.ε) → ‖g‖ ≤ 2) : IsClosed P.good := by
  set K : Set ((Λ → ℂ) × Matrix (Λ × Fin M) (Λ × Fin M) ℂ × Matrix Λ Λ ℂ) :=
    Metric.closedBall 0 2 ×ˢ Metric.closedBall 0 (P.C * B ^ 2) ×ˢ Metric.closedBall 0 P.C with hK
  have hKc : IsCompact K :=
    (isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  set Z : Set ((ℝ × (CubeDirection Λ M → ℝ)) × K) :=
    {q | q.1.1 ∈ Set.Icc 0 P.T ∧ P.Cond q.1.1 (input P.S q.1.2) q.2.1.1 q.2.1.2.1 q.2.1.2.2} with hZ
  have hbase : ∀ t : ℝ, 0 < 1 - min t P.T + P.z.im := fun t => by
    have := min_le_right t P.T
    linarith
  have hlen0 : ∀ t, 0 < P.len t := fun t => Real.rpow_pos_of_pos (hbase t) _
  have hlen : Continuous P.len := by
    unfold Data.len heightLength
    refine Continuous.rpow_const (by fun_prop) fun t => Or.inl (hbase t).ne'
  have himage : P.good = Prod.fst '' Z := by
    ext p
    constructor
    · rintro ⟨hp, g, G, J, h⟩
      have h1 : ‖G‖ ≤ P.C * B ^ 2 :=
        h.normG.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hlen0 _).le (hB _) 2) hC)
      have h2 : (g, G, J) ∈ K := by
        refine ⟨?_, ?_, ?_⟩
        · exact mem_closedBall_zero_iff.2 (hm g h.close)
        · exact mem_closedBall_zero_iff.2 h1
        · exact mem_closedBall_zero_iff.2 h.normJ
      exact ⟨(p, ⟨(g, G, J), h2⟩), ⟨hp, h⟩, rfl⟩
    · rintro ⟨q, ⟨hq, h⟩, rfl⟩
      exact ⟨hq, _, _, _, h⟩
  rw [himage]
  refine isClosedMap_fst_of_compactSpace _ ?_
  have ht : Continuous fun q : (ℝ × (CubeDirection Λ M → ℝ)) × K => q.1.1 := by fun_prop
  have hv : Continuous fun q : (ℝ × (CubeDirection Λ M → ℝ)) × K => q.1.2 := by fun_prop
  have hg : Continuous fun q : (ℝ × (CubeDirection Λ M → ℝ)) × K => q.2.1.1 := by fun_prop
  have hG : Continuous fun q : (ℝ × (CubeDirection Λ M → ℝ)) × K => q.2.1.2.1 := by fun_prop
  have hJ : Continuous fun q : (ℝ × (CubeDirection Λ M → ℝ)) × K => q.2.1.2.2 := by fun_prop
  have hτ : Continuous fun q : (ℝ × (CubeDirection Λ M → ℝ)) × K => (((1 - q.1.1 : ℝ)) : ℂ) := by fun_prop
  have hgx : ∀ x, Continuous fun q : (ℝ × (CubeDirection Λ M → ℝ)) × K => q.2.1.1 x :=
    fun x => (continuous_apply x).comp hg
  have hdiag : ∀ f : (ℝ × (CubeDirection Λ M → ℝ)) × K → Λ → ℂ, Continuous f →
      Continuous fun q => (orbDiag (cplx P.S *ᵥ f q) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) := by
    intro f hf
    unfold orbDiag
    refine Continuous.matrix_diagonal (continuous_pi fun a => ?_)
    exact (continuous_apply a.1).comp (continuous_const.matrix_mulVec hf)
  have hH : Continuous fun q : (ℝ × (CubeDirection Λ M → ℝ)) × K => input P.S q.1.2 := by
    unfold input
    refine continuous_finsetSum _ fun ι _ => ?_
    exact (Complex.continuous_ofReal.comp ((continuous_apply ι).comp hv)).smul continuous_const
  have hA : Continuous fun q : (ℝ × (CubeDirection Λ M → ℝ)) × K =>
      shiftedArg (input P.S q.1.2) P.S q.1.1 P.z q.2.1.1 := by
    unfold shiftedArg
    exact (hH.sub continuous_const).sub (hτ.smul (hdiag _ hg))
  have htwo : Continuous fun q : (ℝ × (CubeDirection Λ M → ℝ)) × K => twoRes q.2.1.2.1 q.2.1.2.1 := by
    refine continuous_matrix fun x y => ?_
    unfold twoRes
    refine continuous_const.mul (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => ?_)
    exact (hG.matrix_elem _ _).mul (hG.matrix_elem _ _)
  have hcoeff : ∀ V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
      Continuous fun q : (ℝ × (CubeDirection Λ M → ℝ)) × K => coeffJ q.2.1.2.1 q.2.1.2.2 V := by
    intro V
    unfold coeffJ
    exact (hJ.matrix_mulVec (continuous_siteTraces.comp ((hG.matrix_mul continuous_const).matrix_mul hG))).neg
  have hdrift : ∀ b : Root Λ, Continuous fun q : (ℝ × (CubeDirection Λ M → ℝ)) × K =>
      driftJ P.S q.1.1 q.2.1.2.1 q.2.1.2.2 b := by
    intro b
    unfold driftJ
    refine hJ.matrix_mulVec (continuous_siteTraces.comp ((hG.matrix_mul ?_).matrix_mul hG))
    refine continuous_finsetSum _ fun ι _ => ?_
    have h1 : Continuous fun q : (ℝ × (CubeDirection Λ M → ℝ)) × K => direction P.S ι -
        ((1 - q.1.1 : ℝ) : ℂ) • orbDiag (cplx P.S *ᵥ coeffJ q.2.1.2.1 q.2.1.2.2 (direction P.S ι)) :=
      continuous_const.sub (hτ.smul (hdiag _ (hcoeff _)))
    exact ((h1.matrix_mul hG).matrix_mul h1).sub ((continuous_const.matrix_mul hG).matrix_mul continuous_const)
  have hl : Continuous fun q : (ℝ × (CubeDirection Λ M → ℝ)) × K => P.len q.1.1 := hlen.comp ht
  have key : Z = {q | q.1.1 ∈ Set.Icc 0 P.T} ∩
      ({q | shiftedArg (input P.S q.1.2) P.S q.1.1 P.z q.2.1.1 * q.2.1.2.1 = 1} ∩
      ((⋂ x, {q | q.2.1.1 x = siteTrace q.2.1.2.1 x}) ∩
      ((⋂ (_ : 0 < P.z.im), ⋂ x, {q | 0 ≤ (q.2.1.1 x).im}) ∩
      ((⋂ x, {q | P.c * (P.len q.1.1 ^ 2)⁻¹ ≤ P.z.im + (1 - q.1.1) * (P.S *ᵥ fun y => (q.2.1.1 y).im) x}) ∩
      ({q | ‖q.2.1.2.1‖ ≤ P.C * P.len q.1.1 ^ 2} ∩
      ((⋂ x, {q | ‖q.2.1.1 x - P.m‖ ≤ P.ε}) ∩
      ({q | (1 - ((1 - q.1.1 : ℝ) : ℂ) • (twoRes q.2.1.2.1 q.2.1.2.1 * cplx P.S)) * q.2.1.2.2 = 1} ∩
      ({q | ‖q.2.1.2.2‖ ≤ P.C} ∩
      ((⋂ x, {q | ∑ ι : CubeDirection Λ M, ‖coeffJ q.2.1.2.1 q.2.1.2.2 (direction P.S ι) x‖ ^ 2 ≤
          P.Cq * P.len q.1.1 / (M : ℝ) ^ 2}) ∩
      (⋂ x, {q | ∑ b : Root Λ, ‖driftJ P.S q.1.1 q.2.1.2.1 q.2.1.2.2 b x‖ ≤
          P.Cq * P.len q.1.1 ^ (3 / 2 : ℝ) / (M : ℝ) ^ 2})))))))))) := by
    ext q
    simp only [hZ, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨h0, h⟩
      exact ⟨h0, h.inv, h.solves, h.upper, h.floor, h.normG, h.close, h.invJ, h.normJ, h.bracket, h.drift⟩
    · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
      exact ⟨h0, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩⟩
  rw [key]
  refine (isClosed_Icc.preimage ht).inter ?_
  refine (isClosed_eq (hA.matrix_mul hG) continuous_const).inter ?_
  refine (isClosed_iInter fun x => isClosed_eq (hgx x)
    ((continuous_apply x).comp (continuous_siteTraces.comp hG))).inter ?_
  refine (isClosed_iInter fun _ => isClosed_iInter fun x =>
    isClosed_le continuous_const (Complex.continuous_im.comp (hgx x))).inter ?_
  refine (isClosed_iInter fun x => isClosed_le ?_ ?_).inter ?_
  · exact continuous_const.mul ((hl.pow 2).inv₀ fun q => pow_ne_zero 2 (hlen0 _).ne')
  · have h1 : Continuous fun q : (ℝ × (CubeDirection Λ M → ℝ)) × K => (P.S *ᵥ fun y => (q.2.1.1 y).im) x :=
      (continuous_apply x).comp (continuous_const.matrix_mulVec
        (continuous_pi fun y => Complex.continuous_im.comp (hgx y)))
    exact continuous_const.add ((continuous_const.sub ht).mul h1)
  refine (isClosed_le hG.norm (continuous_const.mul (hl.pow 2))).inter ?_
  refine (isClosed_iInter fun x => isClosed_le ((hgx x).sub continuous_const).norm continuous_const).inter ?_
  refine (isClosed_eq ((continuous_const.sub (hτ.smul (htwo.matrix_mul continuous_const))).matrix_mul hJ)
    continuous_const).inter ?_
  refine (isClosed_le hJ.norm continuous_const).inter ?_
  refine (isClosed_iInter fun x => isClosed_le ?_ ?_).inter (isClosed_iInter fun x => isClosed_le ?_ ?_)
  · exact continuous_finsetSum _ fun ι _ => ((continuous_apply x).comp (hcoeff _)).norm.pow 2
  · exact (continuous_const.mul hl).div_const _
  · exact continuous_finsetSum _ fun b _ => ((continuous_apply x).comp (hdrift b)).norm
  · exact (continuous_const.mul (hl.rpow_const fun q => Or.inl (hlen0 _).ne')).div_const _

end QD.M6TraceClaim
