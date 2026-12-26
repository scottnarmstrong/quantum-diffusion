module

public import QD.Statements.M5.M5ChoicesClaim
public import QD.Statements.Background.CauchyBinet
public import QD.Lib.SchurComplement
public import QD.Lib.ImaginaryTools
public import QD.Lib.EigFrame
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Proof of `M5ChoicesClaim`: the choices are made from `𝓕_Ω`

`Γ` is a measurable function of the exterior entries. The ordered eigenvalues of a Hermitian matrix are measurable, since the set
where they lie in a closed set is the projection of a closed set along the compact set of orthonormal frames. A leading
eigenframe is built column by column: the projection onto the eigenvectors not yet used is a limit of `(1 + n C)⁻¹`, and the new
column is the first nonzero projection of a coordinate vector, normalized. The large minor follows from Cauchy–Binet.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped Matrix ComplexOrder

namespace QD.M5ChoicesClaim

open QD.Lib.ImaginaryTools QD.Lib.EigFrame

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Type*} [MeasurableSpace X]

omit [Fintype ι] [DecidableEq ι] in
/-- A matrix-valued map is measurable when its entries are. -/
lemma measurable_matrix {m n : Type*} [Countable m] [Countable n] {F : X → Matrix m n ℂ}
    (h : ∀ i j, Measurable fun x => F x i j) : Measurable F :=
  Measurable.of_eval fun i => Measurable.of_eval fun j => h i j

omit [Fintype ι] [DecidableEq ι] in
lemma measurable_entry {m n : Type*} {F : X → Matrix m n ℂ} (hF : Measurable F) (i : m) (j : n) :
    Measurable fun x => F x i j :=
  (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hF)

/-- The matrix inverse is measurable. -/
lemma measurable_inv {F : X → Matrix ι ι ℂ} (hF : Measurable F) : Measurable fun x => (F x)⁻¹ := by
  have hdet : Measurable fun x => (F x).det :=
    (Continuous.matrix_det (continuous_id : Continuous fun A : Matrix ι ι ℂ => A)).measurable.comp hF
  have hadj : Measurable fun x => (F x).adjugate :=
    (Continuous.matrix_adjugate (continuous_id : Continuous fun A : Matrix ι ι ℂ => A)).measurable.comp hF
  refine measurable_matrix fun i j => ?_
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  exact hdet.inv.mul (measurable_entry hadj i j)

/-! ### The kernel projection -/

/-- The kernel projection of a positive semidefinite matrix as the limit of `(1 + n C)⁻¹`. -/
lemma exists_kernel_limit {C : Matrix ι ι ℂ} (hC : C.PosSemidef) :
    ∃ P : Matrix ι ι ℂ, Tendsto (fun n : ℕ => (1 + (n : ℂ) • C)⁻¹) atTop (𝓝 P) ∧ C * P = 0 ∧
      ∀ v, C *ᵥ v = 0 → P *ᵥ v = v := by
  set W : Matrix ι ι ℂ := (hC.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) with hW
  have h1 : Wᴴ * W = 1 := Matrix.mem_unitaryGroup_iff'.1 hC.isHermitian.eigenvectorUnitary.2
  have h2 : W * Wᴴ = 1 := Matrix.mem_unitaryGroup_iff.1 hC.isHermitian.eigenvectorUnitary.2
  set μ := hC.isHermitian.eigenvalues with hμ
  have hμ0 : ∀ i, 0 ≤ μ i := hC.eigenvalues_nonneg
  set D : (ι → ℂ) → Matrix ι ι ℂ := fun f => W * Matrix.diagonal f * Wᴴ with hD
  have hmul : ∀ f g, D f * D g = D fun i => f i * g i := fun f g => by
    simp only [hD, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Wᴴ W, h1, Matrix.one_mul, ← Matrix.mul_assoc (Matrix.diagonal f),
      Matrix.diagonal_mul_diagonal]
  have hone : D (fun _ => 1) = 1 := by rw [hD]; simp only [Matrix.diagonal_one, Matrix.mul_one, h2]
  have hspec : C = D fun i => (μ i : ℂ) := by
    conv_lhs => rw [hC.isHermitian.spectral_theorem]
    rfl
  have hinv : ∀ n : ℕ, (1 + (n : ℂ) • C)⁻¹ = D fun i => (1 + (n : ℂ) * μ i)⁻¹ := by
    intro n
    have e : 1 + (n : ℂ) • C = D fun i => 1 + (n : ℂ) * μ i := by
      rw [← hone]
      conv_lhs => rw [hspec]
      simp only [hD]
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.diagonal_smul,
        Matrix.diagonal_add]
      rfl
    refine Matrix.inv_eq_right_inv ?_
    rw [e, hmul, ← hone]
    congr 1
    funext i
    refine mul_inv_cancel₀ ?_
    have h0 : (0 : ℝ) < 1 + n * μ i := by
      have := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (hμ0 i)
      linarith
    exact_mod_cast h0.ne'
  refine ⟨D fun i => if μ i = 0 then 1 else 0, ?_, ?_, ?_⟩
  · simp only [hinv]
    have hcont : Continuous D := by
      have : Continuous fun f : ι → ℂ => Matrix.diagonal f := Continuous.matrix_diagonal continuous_id
      exact (continuous_const.matrix_mul this).matrix_mul continuous_const
    refine (hcont.tendsto _).comp (tendsto_pi_nhds.2 fun i => ?_)
    by_cases hi : μ i = 0
    · simp [hi]
    · rw [ite_eq_right hi]
      have hpos : 0 < μ i := lt_of_le_of_ne (hμ0 i) (Ne.symm hi)
      have h : Tendsto (fun n : ℕ => (1 + (n : ℝ) * μ i)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const hpos))
      have h' := (Complex.continuous_ofReal.tendsto 0).comp h
      simpa [Function.comp_def] using h'
  · conv_lhs => arg 1; rw [hspec]
    rw [hmul]
    have : (fun i => (μ i : ℂ) * if μ i = 0 then 1 else 0) = fun _ => 0 := by
      funext i
      by_cases h : μ i = 0 <;> simp [h]
    rw [this, hD]
    simp
  · intro v hv
    have hfix : ∀ n : ℕ, (1 + (n : ℂ) • C)⁻¹ *ᵥ v = v := by
      intro n
      have hu : IsUnit (1 + (n : ℂ) • C).det := by
        refine (Matrix.isUnit_iff_isUnit_det _).1 ?_
        have hpd : (1 + (n : ℂ) • C).PosDef :=
          Matrix.PosDef.one.add_posSemidef (hC.smul (Nat.cast_nonneg n))
        exact hpd.isUnit
      have e : (1 + (n : ℂ) • C) *ᵥ v = v := by
        rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hv, smul_zero, add_zero]
      conv_lhs => arg 2; rw [← e]
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
    have hlim : Tendsto (fun n : ℕ => (1 + (n : ℂ) • C)⁻¹ *ᵥ v) atTop
        (𝓝 ((D fun i => if μ i = 0 then 1 else 0) *ᵥ v)) := by
      have hcont : Continuous fun M : Matrix ι ι ℂ => M *ᵥ v := continuous_id.matrix_mulVec continuous_const
      refine (hcont.tendsto _).comp ?_
      simp only [hinv]
      have hcD : Continuous D := by
        have : Continuous fun f : ι → ℂ => Matrix.diagonal f := Continuous.matrix_diagonal continuous_id
        exact (continuous_const.matrix_mul this).matrix_mul continuous_const
      refine (hcD.tendsto _).comp (tendsto_pi_nhds.2 fun i => ?_)
      by_cases hi : μ i = 0
      · simp [hi]
      · rw [ite_eq_right hi]
        have hpos : 0 < μ i := lt_of_le_of_ne (hμ0 i) (Ne.symm hi)
        have h : Tendsto (fun n : ℕ => (1 + (n : ℝ) * μ i)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp
            (tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const hpos))
        have h' := (Complex.continuous_ofReal.tendsto 0).comp h
        simpa [Function.comp_def] using h'
    simp only [hfix] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds

/-! ### The frame, column by column -/

/-- The first nonzero column of `P` in the order of the list, and `0` if there is none. -/
noncomputable def firstColumn (P : Matrix ι ι ℂ) : List ι → ι → ℂ
  | [] => 0
  | i :: l => open Classical in if (fun a => P a i) = 0 then firstColumn P l else fun a => P a i

omit [DecidableEq ι] in
lemma measurable_firstColumn {P : X → Matrix ι ι ℂ} [Countable ι] (hP : Measurable P) (l : List ι) :
    Measurable fun x => firstColumn (P x) l := by
  classical
  induction l with
  | nil => exact measurable_const
  | cons i l ih =>
    have hc : Measurable fun x => fun a => P x a i := Measurable.of_eval fun a => measurable_entry hP a i
    exact Measurable.ite (measurableSet_eq_fun hc measurable_const) ih hc

omit [DecidableEq ι] in
lemma firstColumn_spec (P : Matrix ι ι ℂ) (l : List ι) (h : ∃ i ∈ l, (fun a => P a i) ≠ 0) :
    ∃ i, firstColumn P l = (fun a => P a i) ∧ firstColumn P l ≠ 0 := by
  induction l with
  | nil => simp at h
  | cons j l ih =>
    by_cases hj : (fun a => P a j) = 0
    · have e : firstColumn P (j :: l) = firstColumn P l := by simp only [firstColumn, ite_eq_left hj]
      rw [e]
      obtain ⟨i, hi, hne⟩ := h
      rcases List.mem_cons.1 hi with rfl | hi
      · exact absurd hj hne
      · exact ih ⟨i, hi, hne⟩
    · have e : firstColumn P (j :: l) = fun a => P a j := by simp only [firstColumn, ite_eq_right hj]
      exact ⟨j, e, e ▸ hj⟩

/-- An eigenvector for `λ_{q+1}` orthogonal to `q` orthonormal eigenvectors for `λ_1, …, λ_q`. -/
lemma exists_next {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {q : ℕ} (hq : q < Fintype.card ι)
    (U : Matrix ι (Fin q) ℂ)
    (hU : A * U = U * Matrix.diagonal fun j : Fin q => (hA.eigenvalues₀ ⟨j.1, j.2.trans hq⟩ : ℂ)) :
    ∃ v : ι → ℂ, v ≠ 0 ∧ A *ᵥ v = (hA.eigenvalues₀ ⟨q, hq⟩ : ℂ) • v ∧ Uᴴ *ᵥ v = 0 := by
  classical
  obtain ⟨V, hV, -, hVA⟩ := exists_sorted_frame hA
  set μ := hA.eigenvalues₀ with hμ
  set t := μ ⟨q, hq⟩ with ht
  set S := {k : Fin (Fintype.card ι) // μ k = t} with hS
  set T := {j : Fin q // μ ⟨j.1, j.2.trans hq⟩ = t} with hT
  have hcard : Fintype.card T < Fintype.card S := by
    let f : Option T → S := fun o => o.elim ⟨⟨q, hq⟩, rfl⟩ fun j => ⟨⟨j.1.1, j.1.2.trans hq⟩, j.2⟩
    have hf : Function.Injective f := by
      rintro (_ | a) (_ | b) h
      · rfl
      · have := congrArg (fun s : S => s.1.1) h
        exact absurd this (Nat.ne_of_gt b.1.2)
      · have := congrArg (fun s : S => s.1.1) h
        exact absurd this (Nat.ne_of_lt a.1.2)
      · have := congrArg (fun s : S => s.1.1) h
        exact congrArg some (Subtype.ext (Fin.ext this))
    have := Fintype.card_le_of_injective f hf
    rw [Fintype.card_option] at this
    omega
  set E : Matrix ι S ℂ := V.submatrix id Subtype.val with hE
  have hEE : Eᴴ * E = 1 := by
    rw [hE, Matrix.conjTranspose_submatrix, ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, hV]
    exact Matrix.submatrix_one _ Subtype.val_injective
  have hAE : A * E = (t : ℂ) • E := by
    have hAV : A * V = V * Matrix.diagonal (fun k => (μ k : ℂ)) := by
      conv_lhs => rw [hVA]
      rw [Matrix.mul_assoc, hV, Matrix.mul_one]
    ext a k
    have := congrFun (congrFun hAV a) k.1
    rw [Matrix.mul_diagonal] at this
    change (A * V) a k.1 = (t : ℂ) * V a k.1
    rw [this, k.2, mul_comm]
  set R : Matrix T ι ℂ := Uᴴ.submatrix Subtype.val id with hR
  have hker : LinearMap.ker (Matrix.mulVecLin (R * E)) ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simpa only [Module.finrank_fintype_fun_eq_card] using hcard)
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hc
  set v := E *ᵥ c with hv
  have hv0 : v ≠ 0 := by
    intro h
    have := congrArg (Eᴴ *ᵥ ·) h
    simp only [hv, Matrix.mulVec_mulVec, hEE, Matrix.one_mulVec, Matrix.mulVec_zero] at this
    exact hc0 this
  have hAv : A *ᵥ v = (t : ℂ) • v := by
    rw [hv, Matrix.mulVec_mulVec, hAE, Matrix.smul_mulVec]
  refine ⟨v, hv0, hAv, funext fun j => ?_⟩
  by_cases hj : μ ⟨j.1, j.2.trans hq⟩ = t
  · have := congrFun hc ⟨j, hj⟩
    rw [← Matrix.mulVec_mulVec] at this
    exact this
  · have hUA : Uᴴ * A = Matrix.diagonal (fun j : Fin q => (μ ⟨j.1, j.2.trans hq⟩ : ℂ)) * Uᴴ := by
      have := congrArg Matrix.conjTranspose hU
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hA.eq, Matrix.diagonal_conjTranspose] at this
      rw [this]
      congr 2
      funext k
      exact Complex.conj_ofReal _
    have h1 : (Uᴴ *ᵥ (A *ᵥ v)) j = (μ ⟨j.1, j.2.trans hq⟩ : ℂ) * (Uᴴ *ᵥ v) j := by
      rw [Matrix.mulVec_mulVec, hUA, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
    rw [hAv, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] at h1
    have h2 : ((t : ℂ) - μ ⟨j.1, j.2.trans hq⟩) * (Uᴴ *ᵥ v) j = 0 := by rw [sub_mul, h1, sub_self]
    refine (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 fun h => hj ?_)
    exact (Complex.ofReal_injective h).symm

/-- A measurable family of orthonormal eigenvectors for the `q` largest eigenvalues. -/
lemma exists_measurable_frame {A : X → Matrix ι ι ℂ} (hm : Measurable A) (hA : ∀ x, (A x).IsHermitian) :
    ∀ (q : ℕ) (hq : q ≤ Fintype.card ι), ∃ U : X → Matrix ι (Fin q) ℂ, Measurable U ∧
      ∀ x, (U x)ᴴ * U x = 1 ∧ A x * U x =
        U x * Matrix.diagonal fun j : Fin q => ((hA x).eigenvalues₀ ⟨j.1, j.2.trans_le hq⟩ : ℂ) := by
  intro q
  induction q with
  | zero =>
    intro _
    refine ⟨fun _ => 0, measurable_const, fun x => ⟨?_, ?_⟩⟩
    · exact Matrix.ext fun i => i.elim0
    · exact Matrix.ext fun _ j => j.elim0
  | succ q ih =>
    intro hq
    have hq' : q < Fintype.card ι := hq
    obtain ⟨U, hUm, hU⟩ := ih hq'.le
    set t : X → ℝ := fun x => (hA x).eigenvalues₀ ⟨q, hq'⟩ with ht
    have htm : Measurable fun x => (t x : ℂ) :=
      Complex.measurable_ofReal.comp ((measurable_pi_apply _).comp (measurable_eigenvalues₀ hm hA))
    set B : X → Matrix ι ι ℂ := fun x => A x - (t x : ℂ) • 1 with hB
    set C : X → Matrix ι ι ℂ := fun x => (B x)ᴴ * B x + U x * (U x)ᴴ with hC
    have hBm : Measurable B := measurable_matrix fun i j =>
      (measurable_entry hm i j).sub (htm.mul_const ((1 : Matrix ι ι ℂ) i j))
    have hCm : Measurable C := by
      refine measurable_matrix fun i j => ?_
      simp only [hC, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
      exact (Finset.measurable_sum _ fun k _ => (continuous_star.measurable.comp (measurable_entry hBm k i)).mul (measurable_entry hBm k j)).add
        (Finset.measurable_sum _ fun k _ => (measurable_entry hUm i k).mul (continuous_star.measurable.comp (measurable_entry hUm j k)))
    have hCp : ∀ x, (C x).PosSemidef := fun x =>
      (Matrix.posSemidef_conjTranspose_mul_self _).add (Matrix.posSemidef_self_mul_conjTranspose _)
    choose P hPt hCP hPfix using fun x => exists_kernel_limit (hCp x)
    have hPm : Measurable P := by
      refine measurable_matrix fun i j => ?_
      have hn : ∀ n : ℕ, Measurable fun x => ((1 + (n : ℂ) • C x)⁻¹ : Matrix ι ι ℂ) i j := fun n =>
        measurable_entry (measurable_inv (F := fun x => 1 + (n : ℂ) • C x) (measurable_matrix fun a b =>
          measurable_const.add ((measurable_entry hCm a b).const_mul _))) i j
      exact measurable_of_tendsto_metrizable hn (tendsto_pi_nhds.2 fun x =>
        tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (hPt x) i) j)
    set l : List ι := Finset.univ.toList with hl
    set w : X → ι → ℂ := fun x => firstColumn (P x) l with hw
    set r : X → ℝ := fun x => √(∑ a, ‖w x a‖ ^ 2) with hr
    set v : X → ι → ℂ := fun x a => (r x : ℂ)⁻¹ * w x a with hv
    have hwm : Measurable w := measurable_firstColumn hPm l
    have hrm : Measurable r :=
      (Finset.measurable_sum _ fun a _ => ((measurable_pi_apply a).comp hwm).norm.pow_const 2).sqrt
    have hvm : ∀ a, Measurable fun x => v x a := fun a =>
      (Complex.measurable_ofReal.comp hrm).inv.mul ((measurable_pi_apply a).comp hwm)
    have hvec : ∀ x, star (v x) ⬝ᵥ v x = 1 ∧ A x *ᵥ v x = (t x : ℂ) • v x ∧ (U x)ᴴ *ᵥ v x = 0 := by
      intro x
      obtain ⟨u, hu0, huA, huU⟩ := exists_next (hA x) hq' (U x) (hU x).2
      have hCu : C x *ᵥ u = 0 := by
        have hBu : B x *ᵥ u = 0 := by
          rw [hB]
          simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, huA, ht, sub_self]
        rw [hC]
        simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hBu, huU, Matrix.mulVec_zero, add_zero]
      have hPu := hPfix x u hCu
      have hex : ∃ i ∈ l, (fun a => P x a i) ≠ 0 := by
        by_contra h
        push Not at h
        refine hu0 ?_
        rw [← hPu]
        have : P x = 0 := by
          ext a i
          exact congrFun (h i (by simp [hl])) a
        rw [this, Matrix.zero_mulVec]
      obtain ⟨i, hwi, hw0⟩ := firstColumn_spec (P x) l hex
      have hwe : w x = P x *ᵥ Pi.single i 1 := by
        rw [Matrix.mulVec_single_one]
        exact hwi
      have hCw : C x *ᵥ w x = 0 := by rw [hwe, Matrix.mulVec_mulVec, hCP, Matrix.zero_mulVec]
      have hker : B x *ᵥ w x = 0 ∧ (U x)ᴴ *ᵥ w x = 0 := by
        have h0 : star (w x) ⬝ᵥ (C x *ᵥ w x) = 0 := by rw [hCw, dotProduct_zero]
        have e : star (w x) ⬝ᵥ (C x *ᵥ w x) = star (B x *ᵥ w x) ⬝ᵥ (B x *ᵥ w x) +
            star ((U x)ᴴ *ᵥ w x) ⬝ᵥ ((U x)ᴴ *ᵥ w x) := by
          simp only [hC, Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec, Matrix.star_mulVec,
            Matrix.dotProduct_mulVec, Matrix.conjTranspose_conjTranspose]
        rw [e] at h0
        have h := (add_eq_zero_iff_of_nonneg (dotProduct_star_self_nonneg _) (dotProduct_star_self_nonneg _)).1 h0
        exact ⟨dotProduct_star_self_eq_zero.1 h.1, dotProduct_star_self_eq_zero.1 h.2⟩
      have hsum : 0 < ∑ a, ‖w x a‖ ^ 2 := by
        obtain ⟨a, ha⟩ := Function.ne_iff.1 (show w x ≠ 0 from hw0)
        have h0 : w x a ≠ 0 := ha
        exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨a, Finset.mem_univ _, pow_pos (norm_pos_iff.2 h0) 2⟩
      have hr0 : (r x : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hsum).ne'
      have hvs : v x = (r x : ℂ)⁻¹ • w x := rfl
      refine ⟨?_, ?_, ?_⟩
      · have hww : star (w x) ⬝ᵥ w x = ((r x : ℂ)) ^ 2 := by
          rw [← Complex.ofReal_pow, hr]
          simp only [Real.sq_sqrt hsum.le, Complex.ofReal_sum, dotProduct, Pi.star_apply, Complex.star_def,
            Complex.conj_mul', Complex.ofReal_pow]
        rw [hvs, star_smul, smul_dotProduct, dotProduct_smul, hww, star_inv₀, Complex.star_def, Complex.conj_ofReal,
          smul_eq_mul, smul_eq_mul]
        field_simp
      · have hAw : A x *ᵥ w x = (t x : ℂ) • w x := by
          have h := hker.1
          rwa [hB, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at h
        rw [hvs, Matrix.mulVec_smul, hAw, smul_comm]
      · rw [hvs, Matrix.mulVec_smul, hker.2, smul_zero]
    refine ⟨fun x => Matrix.of fun a => Fin.snoc (α := fun _ => ℂ) (U x a) (v x a), ?_, fun x => ⟨?_, ?_⟩⟩
    · refine measurable_matrix fun a k => ?_
      induction k using Fin.lastCases with
      | last => simpa only [Matrix.of_apply, Fin.snoc_last] using hvm a
      | cast k => simpa only [Matrix.of_apply, Fin.snoc_castSucc] using measurable_entry hUm a k
    · obtain ⟨hv1, -, hvU⟩ := hvec x
      have hUv : ∀ k, ∑ a, star (U x a k) * v x a = 0 := fun k => congrFun hvU k
      have hvU' : ∀ k, ∑ a, star (v x a) * U x a k = 0 := fun k => by
        have := congrArg star (hUv k)
        simpa only [star_sum, star_mul', star_star, star_zero, mul_comm] using this
      ext j k
      induction j using Fin.lastCases with
      | last =>
        induction k using Fin.lastCases with
        | last =>
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fin.snoc_last,
            Matrix.one_apply_eq]
          exact hv1
        | cast k =>
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fin.snoc_last,
            Fin.snoc_castSucc, Matrix.one_apply_ne (Fin.castSucc_lt_last k).ne']
          exact hvU' k
      | cast j =>
        induction k using Fin.lastCases with
        | last =>
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fin.snoc_last,
            Fin.snoc_castSucc, Matrix.one_apply_ne (Fin.castSucc_lt_last j).ne]
          exact hUv j
        | cast k =>
          have := congrFun (congrFun (hU x).1 j) k
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at this
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fin.snoc_castSucc,
            Matrix.one_apply, Fin.castSucc_inj]
          exact this
    · ext a k
      rw [Matrix.mul_diagonal]
      induction k using Fin.lastCases with
      | last =>
        have := congrFun (hvec x).2.1 a
        simp only [Matrix.mul_apply, Matrix.of_apply, Fin.snoc_last]
        rw [mul_comm]
        exact this
      | cast k =>
        have := congrFun (congrFun (hU x).2 a) k
        rw [Matrix.mul_diagonal] at this
        simp only [Matrix.mul_apply, Matrix.of_apply, Fin.snoc_castSucc]
        exact this

/-- The frame in the terms of `IsLeadingEigenframe`. -/
lemma exists_leading {A : X → Matrix ι ι ℂ} (hm : Measurable A) (hA : ∀ x, (A x).IsHermitian) {q : ℕ}
    (hq : q ≤ Fintype.card ι) :
    ∃ U : X → Matrix ι (Fin q) ℂ, Measurable U ∧ ∀ x, IsLeadingEigenframe (A x) (U x) := by
  obtain ⟨U, hU, h⟩ := exists_measurable_frame hm hA q hq
  refine ⟨U, hU, fun x => ⟨(h x).1, ?_⟩⟩
  have e : (fun j : Fin q => ((eigDesc (A x) (j.1 + 1) : ℝ) : ℂ)) =
      fun j : Fin q => ((hA x).eigenvalues₀ ⟨j.1, j.2.trans_le hq⟩ : ℂ) := by
    funext j
    rw [eigDesc, dite_eq_left ⟨hA x, Nat.le_add_left 1 j.1, j.2.trans_le hq⟩]
    rfl
  rw [e]
  exact (h x).2

theorem proof : QD.CauchyBinet.Stmt → QD.M5ChoicesClaim.Stmt := by
  intro hCB
  refine ⟨?_, ?_⟩
  · intro σ _ _ M Ω z hz q hq
    set I := orbitalsOf M Ω with hI
    set H0 : ({p : (σ × Fin M) × (σ × Fin M) // ¬ (p.1 ∈ I ∧ p.2 ∈ I)} → ℂ) → Matrix (σ × Fin M) (σ × Fin M) ℂ :=
      fun x a b => if h : a ∈ I ∧ b ∈ I then 0 else x ⟨(a, b), h⟩ with hH0
    set Γ := fun x => compressionGamma (H0 x) z I with hΓ
    have hH0m : Measurable H0 := by
      refine measurable_matrix fun a b => ?_
      by_cases h : a ∈ I ∧ b ∈ I
      · simp only [hH0, dite_eq_left h]
        exact measurable_const
      · simp only [hH0, dite_eq_right h]
        exact measurable_pi_apply _
    have hR : Measurable fun x => matResolvent (H0 x) z :=
      measurable_inv (F := fun x => H0 x - z • (1 : Matrix (σ × Fin M) (σ × Fin M) ℂ))
        (measurable_matrix fun a b => (measurable_entry hH0m a b).sub_const _)
    have hK : Measurable fun x => compressionInverse (H0 x) z I :=
      measurable_inv (F := fun x => compressedResolvent (H0 x) z I)
        (measurable_matrix fun a b => measurable_entry hR a.1 b.1)
    have hΓm : Measurable Γ := by
      refine measurable_matrix fun a b => ?_
      simp only [hΓ, compressionGamma, matImPart, Matrix.neg_apply, Matrix.smul_apply, Matrix.sub_apply,
        Matrix.conjTranspose_apply, smul_eq_mul]
      exact (((measurable_entry hK a b).sub (continuous_star.measurable.comp (measurable_entry hK b a))).const_mul _).neg
    have hΓh : ∀ x, (Γ x).IsHermitian := fun x => (isHermitian_matImPart _).neg
    have hΓe : ∀ H : Matrix (σ × Fin M) (σ × Fin M) ℂ, H.IsHermitian →
        compressionGamma H z I = Γ (exteriorEntries I H) := by
      intro H hH
      refine Lib.SchurComplement.gamma_eq_of_exterior I hH hz ?_ ?_
      · refine Matrix.IsHermitian.ext fun a b => ?_
        by_cases h : a ∈ I ∧ b ∈ I
        · simp only [hH0, dite_eq_left h, dite_eq_left h.symm, star_zero]
        · have h' : ¬ (b ∈ I ∧ a ∈ I) := fun c => h c.symm
          simp only [hH0, dite_eq_right h, dite_eq_right h', exteriorEntries]
          exact hH.apply a b
      · funext p
        simp only [exteriorEntries, hH0, dite_eq_right p.2]
    have hq' : q ≤ Fintype.card I := by rwa [Fintype.card_coe]
    refine ⟨?_, ?_⟩
    · obtain ⟨U, hU, h⟩ := exists_leading hΓm hΓh hq'
      exact ⟨U, hU, fun H hH => hΓe H hH ▸ h _⟩
    · obtain ⟨U, hU, h⟩ := exists_leading (measurable_inv hΓm) (fun x => (hΓh x).inv) hq'
      exact ⟨U, hU, fun H hH => hΓe H hH ▸ h _⟩
  · intro ι _ _ q U hU hq
    have hsum : ∑ f : Fin q ↪ ι, ‖(U.submatrix f id).det‖ ^ 2 = (q.factorial : ℝ) := by
      have h := hCB ℂ (Fin q) ι Uᴴ U
      rw [hU, Matrix.det_one, mul_one, Fintype.card_fin] at h
      have e : ∀ f : Fin q ↪ ι, (Uᴴ.submatrix id f).det * (U.submatrix f id).det =
          ((‖(U.submatrix f id).det‖ ^ 2 : ℝ) : ℂ) := fun f => by
        rw [← Matrix.conjTranspose_submatrix, Matrix.det_conjTranspose, Complex.star_def, Complex.conj_mul',
          Complex.ofReal_pow]
      simp only [e] at h
      exact_mod_cast h
    have hch : 0 < (Fintype.card ι).choose q := Nat.choose_pos hq
    have hne : Nonempty (Fin q ↪ ι) := Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_fin])
    obtain ⟨f, -, hf⟩ : ∃ f ∈ (Finset.univ : Finset (Fin q ↪ ι)),
        (((Fintype.card ι).choose q : ℝ))⁻¹ ≤ ‖(U.submatrix f id).det‖ ^ 2 := by
      refine Finset.exists_le_of_sum_le Finset.univ_nonempty (le_of_eq ?_)
      rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin,
        Nat.descFactorial_eq_factorial_mul_choose, nsmul_eq_mul, Nat.cast_mul,
        mul_inv_cancel_right₀ (by exact_mod_cast hch.ne')]
    have hJ : (Finset.univ.map f).card = q := by rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
    let e : Fin q ≃ (Finset.univ.map f : Finset ι) := Equiv.ofBijective
      (fun k => ⟨f k, Finset.mem_map_of_mem f (Finset.mem_univ k)⟩)
      ((Fintype.bijective_iff_injective_and_card _).2
        ⟨fun a b h => f.injective (congrArg Subtype.val h), by rw [Fintype.card_coe, hJ, Fintype.card_fin]⟩)
    refine ⟨Finset.univ.map f, hJ, e, ?_⟩
    change _ ≤ ‖(U.submatrix f id).det‖
    have h0 : (0 : ℝ) ≤ ((Fintype.card ι).choose q : ℝ) := Nat.cast_nonneg _
    rw [Real.rpow_neg h0, ← Real.sqrt_eq_rpow, ← Real.sqrt_inv]
    exact (Real.sqrt_le_sqrt hf).trans_eq (Real.sqrt_sq (norm_nonneg _))

end QD.M5ChoicesClaim
