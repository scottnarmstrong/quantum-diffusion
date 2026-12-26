module

public import QD.Lib.M6Path
public import QD.Lib.CoeffContinuity
public import QD.Lib.BranchRegularity.Closed
public import QD.Defs.M6.Stopping

/-!
# Library: the constants of a block, its noise blocks and brackets, the profile along the frozen length, the Jacobian equation and closed sets cut out by continuous inequalities on a closed set
-/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace QD.Lib.BlockRun

open QD.Lib.M6Path

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The constants read up to the stopping time: the profile constants, the stopping constants, the constants `C_B`, `C_q` of
Lemma 10.8 and the end `T_f` of the far interval. -/
structure Consts where
  Cpr : ℝ
  q : ℝ
  Cmom : ℝ
  Cop : ℝ
  CB : ℝ
  CqB : ℝ
  Tf : ℝ

/-- The noise blocks `B_ι = (G'_ι)_{xy}`. -/
noncomputable def noise (S : Matrix Λ Λ ℝ) (t : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ)
    (ι : CubeDirection Λ M) : Matrix (Fin M) (Fin M) ℂ :=
  block (resolventNoise S t G ι) x y

/-- The bracket `∑_ι B_ι B_ι^*`. -/
noncomputable def brL (B : CubeDirection Λ M → Matrix (Fin M) (Fin M) ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  ∑ ι, B ι * (B ι)ᴴ

/-- The bracket `∑_ι B_ι^* B_ι`. -/
noncomputable def brR (B : CubeDirection Λ M → Matrix (Fin M) (Fin M) ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  ∑ ι, (B ι)ᴴ * B ι

/-- The profile `f = f_{h(t)}` along the frozen length. -/
noncomputable def prof (D : Setup Λ M) (K : Consts) (t : ℝ) (x y : Λ) : ℝ :=
  M6.sqProfile K.Cpr K.q (D.len t) x.1 y.1

/-- The Jacobian equation `(1 - τ X S) J = 1` on the unknowns. -/
def jacSet (D : Setup Λ M) : Set (Unknowns Λ M) :=
  {u | (1 - ((1 - u.1 : ℝ) : ℂ) • (twoRes u.2.2.2.1 u.2.2.2.1 * cplx D.S)) * u.2.2.2.2 = 1}

section Closed

variable {X : Type*} [TopologicalSpace X] {A : Set X}

lemma isClosed_inter_le (hA : IsClosed A) {f g : X → ℝ} (hf : ContinuousOn f A) (hg : ContinuousOn g A) :
    IsClosed (A ∩ {u | f u ≤ g u}) :=
  (hf.prodMk hg).preimage_isClosed_of_isClosed hA (isClosed_le continuous_fst continuous_snd)

lemma isClosed_inter_and {P Q : X → Prop} (hP : IsClosed (A ∩ {u | P u})) (hQ : IsClosed (A ∩ {u | Q u})) :
    IsClosed (A ∩ {u | P u ∧ Q u}) := by
  have e : A ∩ {u | P u ∧ Q u} = (A ∩ {u | P u}) ∩ (A ∩ {u | Q u}) := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    tauto
  rw [e]
  exact hP.inter hQ

lemma isClosed_inter_or {P Q : X → Prop} (hP : IsClosed (A ∩ {u | P u})) (hQ : IsClosed (A ∩ {u | Q u})) :
    IsClosed (A ∩ {u | P u ∨ Q u}) := by
  have e : A ∩ {u | P u ∨ Q u} = (A ∩ {u | P u}) ∪ (A ∩ {u | Q u}) := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq]
    tauto
  rw [e]
  exact hP.union hQ

lemma isClosed_inter_imp (hA : IsClosed A) {p : Prop} {P : X → Prop} (h : p → IsClosed (A ∩ {u | P u})) :
    IsClosed (A ∩ {u | p → P u}) := by
  by_cases hp : p
  · simpa only [hp, forall_const] using h hp
  · simpa only [hp, false_imp_iff, Set.ofPred_true, Set.inter_univ] using hA

lemma isClosed_inter_forall {ι : Type*} [Nonempty ι] {P : ι → X → Prop} (h : ∀ i, IsClosed (A ∩ {u | P i u})) :
    IsClosed (A ∩ {u | ∀ i, P i u}) := by
  have e : A ∩ {u | ∀ i, P i u} = ⋂ i, A ∩ {u | P i u} := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun h i => ⟨h.1, h.2 i⟩, fun h => ⟨(h (Classical.arbitrary ι)).1, fun i => (h i).2⟩⟩
  rw [e]
  exact isClosed_iInter h

end Closed

/-- The profile along the frozen length is continuous in time. -/
lemma continuous_prof (D : Setup Λ M) (K : Consts) (hCpr : 0 < K.Cpr) (hq : 0 < K.q) (hT : 0 < 1 - D.T + D.z.im)
    (a b : Λ) : Continuous fun t => prof D K t a b := by
  unfold prof M6.sqProfile
  have hl := D.continuous_len hT
  have hl0 := D.len_pos hT
  have hd : ∀ t, 0 < K.Cpr * K.q * D.len t := fun t => mul_pos (mul_pos hCpr hq) (hl0 t)
  refine continuous_const.mul (Continuous.rpow_const ?_ fun t => Or.inl ?_)
  · exact continuous_const.add (continuous_const.div (continuous_const.mul hl) fun t => (hd t).ne')
  · exact (add_pos_of_pos_of_nonneg one_pos (div_nonneg (Nat.cast_nonneg _) (hd t).le)).ne'

/-- The profile `p` along the frozen length is continuous in time. -/
lemma continuous_profile (D : Setup Λ M) (K : Consts) (hCpr : 0 < K.Cpr) (hq : 0 < K.q) (hT : 0 < 1 - D.T + D.z.im)
    (a b : Λ) : Continuous fun t => profile K.Cpr K.q (D.len t) a.1 b.1 := by
  unfold profile
  have hl := D.continuous_len hT
  have hl0 := D.len_pos hT
  have hd : ∀ t, 0 < K.Cpr * K.q * D.len t := fun t => mul_pos (mul_pos hCpr hq) (hl0 t)
  refine continuous_const.mul (Continuous.rpow_const ?_ fun t => Or.inl ?_)
  · exact continuous_const.add (continuous_const.div (continuous_const.mul hl) fun t => (hd t).ne')
  · exact (add_pos_of_pos_of_nonneg one_pos (div_nonneg (Nat.cast_nonneg _) (hd t).le)).ne'

lemma isClosed_jacSet (D : Setup Λ M) : IsClosed (jacSet D) := by
  have hτ : Continuous fun u : Unknowns Λ M => (((1 - u.1 : ℝ)) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_const.sub continuous_fst)
  have hG : Continuous fun u : Unknowns Λ M => u.2.2.2.1 :=
    continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  have hJ : Continuous fun u : Unknowns Λ M => u.2.2.2.2 :=
    continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  have htwo : Continuous fun u : Unknowns Λ M => twoRes u.2.2.2.1 u.2.2.2.1 := by
    unfold twoRes
    refine continuous_pi fun a => continuous_pi fun b => ?_
    refine continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_)
    exact ((hG.matrix_elem _ _).mul (hG.matrix_elem _ _))
  exact isClosed_eq ((continuous_const.sub (hτ.smul (htwo.matrix_mul continuous_const))).matrix_mul hJ)
    continuous_const

end QD.Lib.BlockRun
