module

public import QD.Lib.BranchRegularity.Closed
public import QD.Lib.BranchRegularity.Thresholds
public import QD.Defs.M4.Bounds

/-!
# Persistence: the basic and evolution bounds are closed conditions

Proposition 8.11, Definition 8.10. The bounds (8.3), (8.4), the conditions of
the evolution (`QD.M4.EvolutionCore`), (8.10) (`QD.M4.MomentHyp`) and (8.11) (`QD.M4.JumpWeightedHyp`) are inequalities between
continuous functions of the time, the resolvent and the trace field, where the walk kernels are continuous; so they pass to the
limit along converging data. For (8.11) the premise `h̃ ≤ h L^{10⁻⁸}` must hold along the sequence; it does when it is strict at
the limit.
(Moved from the proof of Proposition 8.11.)
-/

public section

open Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate ComplexOrder

namespace QD.Lib.BranchRegularity

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma continuous_twoRes₂ :
    Continuous fun p : Matrix (Λ × Fin M) (Λ × Fin M) ℂ × Matrix (Λ × Fin M) (Λ × Fin M) ℂ => twoRes p.1 p.2 := by
  unfold twoRes
  refine continuous_pi fun x => continuous_pi fun y => ?_
  refine continuous_const.mul (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => ?_)
  fun_prop

lemma continuous_twoRes_adj :
    Continuous fun G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ => twoRes G Gᴴ :=
  continuous_twoRes₂.comp (continuous_id.prodMk continuous_id.matrix_conjTranspose)

lemma continuous_siteDisplace (k : Fin 3 → ℕ) : Continuous fun Z : Matrix Λ Λ ℂ => siteDisplace k Z := by
  unfold siteDisplace
  refine continuous_pi fun x => continuous_pi fun y => continuous_const.mul ?_
  exact (continuous_apply y).comp (continuous_apply x)

variable {Gk : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {G G₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}

/-- Positive semidefiniteness is a closed condition. -/
lemma isClosed_posSemidef {n : Type*} [Fintype n] : IsClosed {A : Matrix n n ℂ | A.PosSemidef} := by
  simp only [Matrix.posSemidef_iff_dotProduct_mulVec, Set.ofPred_and, Set.ofPred_forall]
  refine IsClosed.inter (isClosed_eq continuous_id.matrix_conjTranspose continuous_id) (isClosed_iInter fun x => ?_)
  refine isClosed_le continuous_const ?_
  simp only [Matrix.mulVec, dotProduct]
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_finsetSum _ fun j _ =>
    (show Continuous fun A : Matrix n n ℂ => A i j from (continuous_apply j).comp (continuous_apply i)).mul
      continuous_const)

lemma continuous_matImPart_block (x : Λ) :
    Continuous fun G₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ => matImPart (block G₀ x x) := by
  have hb := continuous_block (M := M) x x
  unfold matImPart
  exact (continuous_const_smul ((2 * Complex.I)⁻¹)).comp (show Continuous fun G₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ =>
    block G₀ x x - (block G₀ x x)ᴴ from hb.sub hb.matrix_conjTranspose)

/-- (8.3) passes to limits. -/
lemma basicBounds_of_tendsto {n : ℕ} {L R : ℝ} {hk : ℕ → ℝ} {h : ℝ} {G₀k : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hh : Tendsto hk atTop (𝓝 h)) (hG₀ : Tendsto G₀k atTop (𝓝 G₀))
    (hG : Tendsto Gk atTop (𝓝 G)) (hB : ∀ k, M4.BasicBounds n L R (hk k) (G₀k k) (Gk k)) :
    M4.BasicBounds n L R h G₀ G := by
  have hI : ∀ x, Tendsto (fun k => matImPart (block (G₀k k) x x)) atTop (𝓝 (matImPart (block G₀ x x))) := fun x =>
    ((continuous_matImPart_block x).tendsto _).comp hG₀
  refine ⟨(hB 0).1, ge_of_tendsto' hh fun k => (hB k).2.1, fun x => ⟨?_, ?_, ?_⟩⟩
  · exact isClosed_posSemidef.mem_of_tendsto ((hI x).sub tendsto_const_nhds)
      (Eventually.of_forall fun k => ((hB k).2.2 x).1)
  · exact isClosed_posSemidef.mem_of_tendsto (tendsto_const_nhds.sub (hI x))
      (Eventually.of_forall fun k => ((hB k).2.2 x).2.1)
  · exact le_of_tendsto' ((continuous_matOpNorm.tendsto _).comp
      ((((continuous_block x x).tendsto G).comp hG).sub (((continuous_block x x).tendsto G₀).comp hG₀)))
      fun k => ((hB k).2.2 x).2.2

/-- (8.4) passes to limits. -/
lemma offDiagonalBound_of_tendsto {R : ℝ} {Hk : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : Tendsto Hk atTop (𝓝 H)) (hB : ∀ k, M4.OffDiagonalBound R (Hk k)) :
    M4.OffDiagonalBound R H := by
  have hc : Continuous fun A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ => A - ∑ x, siteProj M x * A * siteProj M x :=
    continuous_id.sub (continuous_finsetSum _ fun x _ =>
      (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const)
  exact le_of_tendsto' (((continuous_matOpNorm.comp hc).tendsto H).comp hH) hB

variable {S : Matrix Λ Λ ℝ} {η : ℝ} {m : ℂ} {sk : ℕ → ℝ} {s : ℝ}

/-- The conditions of the evolution common to both systems pass to limits where the walk kernels are continuous. -/
lemma evolutionCore_of_tendsto {n : ℕ} {R ε₂ : ℝ} {gk : ℕ → Λ → ℂ} {g : Λ → ℂ} (hs : Tendsto sk atTop (𝓝 s))
    (hG : Tendsto Gk atTop (𝓝 G)) (hg : Tendsto gk atTop (𝓝 g)) (hpos : 0 < 1 - s + η)
    (hK : ContinuousAt (fun u => walkKernel S u m m) s) (hK' : ContinuousAt (fun u => walkKernel S u m (conj m)) s)
    (hE : ∀ k, M4.EvolutionCore S (sk k) η m n R ε₂ (Gk k) (gk k)) :
    M4.EvolutionCore S s η m n R ε₂ G g := by
  have hh : Tendsto (fun k => heightLength (1 - sk k) η) atTop (𝓝 (heightLength (1 - s) η)) :=
    (continuousAt_heightLength hpos).tendsto.comp hs
  have hX : Tendsto (fun k => twoRes (Gk k) (Gk k)ᴴ) atTop (𝓝 (twoRes G Gᴴ)) :=
    (continuous_twoRes_adj.tendsto G).comp hG
  have hXX : Tendsto (fun k => twoRes (Gk k) (Gk k)) atTop (𝓝 (twoRes G G)) :=
    (continuous_twoRes.tendsto G).comp hG
  have hgx : ∀ x, Tendsto (fun k => (gk k x).im) atTop (𝓝 (g x).im) := fun x =>
    (Complex.continuous_im.tendsto _).comp (((continuous_apply x).tendsto g).comp hg)
  refine ⟨fun x y => ?_, fun x => ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact le_of_tendsto' (((continuous_matOpNorm.comp (continuous_block x y)).tendsto G).comp hG)
      fun k => (hE k).1 x y
  · exact ge_of_tendsto' (hgx x) fun k => ((hE k).2.1 x).1
  · exact le_of_tendsto' (hgx x) fun k => ((hE k).2.1 x).2
  · exact le_of_tendsto_of_tendsto' ((continuous_matOpNorm.tendsto _).comp hX) ((hh.pow 2).const_mul 4)
      fun k => (hE k).2.2.1
  · exact le_of_tendsto_of_tendsto' ((continuous_matOpNorm.tendsto _).comp (hXX.sub (hK.tendsto.comp hs)))
      ((hh.pow 2).const_mul ε₂) fun k => (hE k).2.2.2.1
  · exact le_of_tendsto' hh fun k => (hE k).2.2.2.2.1
  · exact le_of_tendsto_of_tendsto' ((continuous_matOpNorm.tendsto _).comp (hX.sub (hK'.tendsto.comp hs)))
      ((hh.pow 2).const_mul ε₂) fun k => (hE k).2.2.2.2.2

/-- (8.10) passes to limits where the walk kernel is continuous. -/
lemma momentHyp_of_tendsto (hs : Tendsto sk atTop (𝓝 s)) (hG : Tendsto Gk atTop (𝓝 G)) (hpos : 0 < 1 - s + η)
    (hK' : ContinuousAt (fun u => walkKernel S u m (conj m)) s) (hE : ∀ k, M4.MomentHyp S (sk k) η m (Gk k)) :
    M4.MomentHyp S s η m G := by
  intro i
  have hh : Tendsto (fun k => heightLength (1 - sk k) η) atTop (𝓝 (heightLength (1 - s) η)) :=
    (continuousAt_heightLength hpos).tendsto.comp hs
  have hX : Tendsto (fun k => twoRes (Gk k) (Gk k)ᴴ - walkKernel S (sk k) m (conj m)) atTop
      (𝓝 (twoRes G Gᴴ - walkKernel S s m (conj m))) :=
    ((continuous_twoRes_adj.tendsto G).comp hG).sub (hK'.tendsto.comp hs)
  have h0 : heightLength (1 - s) η ^ 200 ≠ 0 := pow_ne_zero _ (heightLength_pos hpos).ne'
  refine le_of_tendsto_of_tendsto' ?_ (hh.pow 2) fun k => hE k i
  exact ((hh.pow 200).inv₀ h0).mul ((continuous_matOpNorm.tendsto _).comp
    (((continuous_siteDisplace _).tendsto _).comp hX))

/-- The premise `h̃ ≤ h L^{10⁻⁸}` of (8.11) holds near a time where it is strict. -/
lemma eventually_premise_of_lt {L : ℝ} (hs1 : s < 1) (hpos : 0 < 1 - s + η) (hs : Tendsto sk atTop (𝓝 s))
    (hlt : heightLength (1 - s) 0 < heightLength (1 - s) η * L ^ (1 / 10 ^ 8 : ℝ)) :
    ∀ᶠ k in atTop, heightLength (1 - sk k) 0 ≤ heightLength (1 - sk k) η * L ^ (1 / 10 ^ 8 : ℝ) := by
  have h0 : 0 < 1 - s + 0 := by linarith
  have hc : ContinuousAt (fun u => heightLength (1 - u) η * L ^ (1 / 10 ^ 8 : ℝ) - heightLength (1 - u) 0) s :=
    ((continuousAt_heightLength hpos).mul continuousAt_const).sub (continuousAt_heightLength h0)
  filter_upwards [(hc.tendsto.comp hs).eventually (lt_mem_nhds (sub_pos.2 hlt))] with k hk
  exact (sub_pos.1 hk).le

/-- The denominators (7.16) are continuous in `h̃ > 0` and positive. -/
lemma continuousAt_jumpDenominators {L ht : ℝ} (qstar j : ℕ) :
    ContinuousAt (fun u => M3.jumpDenominators L u qstar j) ht := by
  unfold M3.jumpDenominators
  fun_prop

lemma jumpDenominators_pos {L ht : ℝ} (hL : 0 < L) (hht : 0 < ht) (qstar j : ℕ) : 0 < M3.jumpDenominators L ht qstar j := by
  unfold M3.jumpDenominators
  have : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast j.factorial_pos
  positivity

/-- (8.11) passes to limits along times at which its premise holds eventually when it holds at the limit. -/
lemma jumpWeightedHyp_of_tendsto {L : ℝ} {qstar : ℕ} {g₀ : Λ → ℂ} {g₀k : ℕ → Λ → ℂ} (hg₀ : Tendsto g₀k atTop (𝓝 g₀))
    (hL : 0 < L) (hs1 : s < 1) (hη : 0 ≤ η)
    (hs : Tendsto sk atTop (𝓝 s)) (hG : Tendsto Gk atTop (𝓝 G))
    (hprem : heightLength (1 - s) 0 ≤ heightLength (1 - s) η * L ^ (1 / 10 ^ 8 : ℝ) →
      ∀ᶠ k in atTop, heightLength (1 - sk k) 0 ≤ heightLength (1 - sk k) η * L ^ (1 / 10 ^ 8 : ℝ))
    (hE : ∀ k, M4.JumpWeightedHyp S L (sk k) η qstar (g₀k k) (Gk k)) : M4.JumpWeightedHyp S L s η qstar g₀ G := by
  intro hp κ hκ0 hκq y
  have h0 : 0 < 1 - s + 0 := by linarith
  have hpos : 0 < 1 - s + η := by linarith
  have hht : Tendsto (fun k => heightLength (1 - sk k) 0) atTop (𝓝 (heightLength (1 - s) 0)) :=
    (continuousAt_heightLength h0).tendsto.comp hs
  have hh : Tendsto (fun k => heightLength (1 - sk k) η) atTop (𝓝 (heightLength (1 - s) η)) :=
    (continuousAt_heightLength hpos).tendsto.comp hs
  have hγ : Tendsto (fun k => M3.jumpDenominators L (heightLength (1 - sk k) 0) qstar (multiIndexAbs κ)) atTop
      (𝓝 (M3.jumpDenominators L (heightLength (1 - s) 0) qstar (multiIndexAbs κ))) :=
    (continuousAt_jumpDenominators qstar _).tendsto.comp hht
  have hγ0 : M3.jumpDenominators L (heightLength (1 - s) 0) qstar (multiIndexAbs κ) ^ 2 ≠ 0 :=
    pow_ne_zero _ (jumpDenominators_pos hL (heightLength_pos h0) qstar _).ne'
  have hX : Tendsto (fun k => twoRes (Gk k) (Gk k)ᴴ) atTop (𝓝 (twoRes G Gᴴ)) :=
    (continuous_twoRes_adj.tendsto G).comp hG
  have hl : Tendsto (fun k => ∑ x, M4.weightField S (g₀k k) x * ((displacementMonomial κ (x.1 - y.1) : ℝ) ^ 2 /
      M3.jumpDenominators L (heightLength (1 - sk k) 0) qstar (multiIndexAbs κ) ^ 2) *
        (twoRes (Gk k) (Gk k)ᴴ x y + twoRes (Gk k) (Gk k)ᴴ y x).re) atTop
      (𝓝 (∑ x, M4.weightField S g₀ x * ((displacementMonomial κ (x.1 - y.1) : ℝ) ^ 2 /
        M3.jumpDenominators L (heightLength (1 - s) 0) qstar (multiIndexAbs κ) ^ 2) *
          (twoRes G Gᴴ x y + twoRes G Gᴴ y x).re)) := by
    refine tendsto_finsetSum _ fun x _ => ((((continuous_weightField S x).tendsto _).comp hg₀).mul
      (tendsto_const_nhds.div (hγ.pow 2) hγ0)).mul ?_
    have hxy : Tendsto (fun k => twoRes (Gk k) (Gk k)ᴴ x y + twoRes (Gk k) (Gk k)ᴴ y x) atTop
        (𝓝 (twoRes G Gᴴ x y + twoRes G Gᴴ y x)) :=
      (((continuous_apply y).comp (continuous_apply x)).tendsto _ |>.comp hX).add
        (((continuous_apply x).comp (continuous_apply y)).tendsto _ |>.comp hX)
    exact (Complex.continuous_re.tendsto _).comp hxy
  have hht2 : 0 < heightLength (1 - s) 0 ^ 2 := pow_pos (heightLength_pos h0) 2
  have hh2 : 0 < heightLength (1 - s) η ^ 2 := pow_pos (heightLength_pos hpos) 2
  have hr : Tendsto (fun k => (3 : ℝ) ^ (-(2 * (qstar : ℝ))) / 100 *
      ((heightLength (1 - sk k) 0 ^ 2) ^ (1 - (multiIndexAbs κ : ℝ) / qstar) *
        (heightLength (1 - sk k) η ^ 2) ^ ((multiIndexAbs κ : ℝ) / qstar)) * (g₀k k y).im) atTop
      (𝓝 ((3 : ℝ) ^ (-(2 * (qstar : ℝ))) / 100 *
        ((heightLength (1 - s) 0 ^ 2) ^ (1 - (multiIndexAbs κ : ℝ) / qstar) *
          (heightLength (1 - s) η ^ 2) ^ ((multiIndexAbs κ : ℝ) / qstar)) * (g₀ y).im)) := by
    refine (tendsto_const_nhds.mul (((hht.pow 2).rpow_const (Or.inl hht2.ne')).mul
      ((hh.pow 2).rpow_const (Or.inl hh2.ne')))).mul
      ((Complex.continuous_im.tendsto _).comp (((continuous_apply y).tendsto _).comp hg₀))
  refine le_of_tendsto_of_tendsto hl hr ?_
  filter_upwards [hprem hp] with k hk
  exact hE k hk κ hκ0 hκq y

end QD.Lib.BranchRegularity
