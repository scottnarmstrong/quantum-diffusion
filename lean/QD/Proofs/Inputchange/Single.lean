module

public import QD.Proofs.Inputchange.Branch
public import QD.Proofs.Inputchange.Tails
public import QD.Lib.ExcessLipschitz
public import QD.Lib.MatImPart
public import QD.Lib.Schur

/-!
# Proposition 12.3: the changes at one parameter (Step 2)

"The bounds (12.7) already give the assertions for the trace, all cell root mean squares, the diagonal imaginary parts
and the operator norms without displacements. Inversion of a diagonal imaginary block or of `Im gₓ` costs at most a factor `4R²`
in a difference. The positive part is Lipschitz, so the triangle inequality gives the empirical assertions on every box. … Beyond
`J⁵` use the exponential estimate at both endpoints of the segment …"

For an old solution (`Old`) and the moved one (`Moved`: `‖g' - g‖_∞ ≤ J^{42}‖V‖`, `‖G' - G‖ ≤ J^{50}‖V‖`), with `ε = ‖V‖`,
`εJ^{N} ≤ 1` for `N = 2000 + 18(q₀+1)`, and `J` above fixed constants:
* `changes`: the six clauses of `Changes` of the statement (input norm, trace field, profile, imaginary parts, the two excesses
  on every box, the three displacement errors).
The profile: `‖(G' - G)_{xy}‖ ≤ min(J^{50}ε, 8J³e^{-κd})`, so its square is at most `8J^{53}εe^{-κd}`, and
`(1+d)^{2(q₀+1)}e^{-κd} ≤ (2q₀+2)! e J^{18(q₀+1)}` (`Tails.pow_mul_exp_le`). The displacements: Schur's test with the entries
`d^{200}|(X' - X)_{xy}| ≤ 8J^{53}ε(1+d)^{200}e^{-κd}` (`Tails.weighted_row_le`), in place of the paper's smooth cutoff at `J⁵`.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator
open QD.Lib.ExcessLipschitz

namespace QD.Inputchange

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma rpow_neg_hundred {J : ℝ} (hJ : 0 < J) : J ^ (-100 : ℝ) = (J ^ 100)⁻¹ := by
  rw [Real.rpow_neg hJ.le, show ((100 : ℝ)) = ((100 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- `J^L ε ≤ J^{-100}` once `ε J^N ≤ 1` and `L + 100 ≤ N`. -/
lemma small_of {J ε : ℝ} (hJ : 1 ≤ J) (hε0 : 0 ≤ ε) {N L : ℕ} (hε : ε * J ^ N ≤ 1) (hL : L + 100 ≤ N) :
    J ^ L * ε ≤ J ^ (-100 : ℝ) := by
  have hJ0 : 0 < J := by linarith
  rw [rpow_neg_hundred hJ0, ← one_div, le_div_iff₀ (by positivity)]
  calc J ^ L * ε * J ^ 100 = ε * J ^ (L + 100) := by ring
    _ ≤ ε * J ^ N := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hJ hL) hε0
    _ ≤ 1 := hε

lemma natAbs_le_supDist (x y : Fin 3 → ℤ) (i : Fin 3) : ((x i - y i).natAbs : ℝ) ≤ supDist x y := by
  exact_mod_cast Finset.le_sup (f := fun i => (x i - y i).natAbs) (Finset.mem_univ i)

/-- The blocks of the change of the resolvent: bounded by the operator norm and by the decay at both ends. -/
lemma Moved.block_sub_le {H V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {S : Matrix Λ Λ ℝ} {J : ℝ} {z : ℂ} {g g' : Λ → ℂ}
    (hold : Old H S J z g) (hmv : Moved H V S J z g g') (hS : WalkFacts S) (hJ : 4000 ≤ J) (x y : Λ) :
    ‖block (shiftedResolvent (H + V) S (timeOf J) z g' - shiftedResolvent H S (timeOf J) z g) x y‖ ≤ J ^ 50 * ‖V‖ ∧
      ‖block (shiftedResolvent (H + V) S (timeOf J) z g' - shiftedResolvent H S (timeOf J) z g) x y‖ ≤
        8 * J ^ 3 * Real.exp (-((J ^ 9)⁻¹ * supDist x.1 y.1)) := by
  refine ⟨(QD.Lib.norm_block_le _ x y).trans hmv.res, ?_⟩
  have e : block (shiftedResolvent (H + V) S (timeOf J) z g' - shiftedResolvent H S (timeOf J) z g) x y =
      block (shiftedResolvent (H + V) S (timeOf J) z g') x y - block (shiftedResolvent H S (timeOf J) z g) x y := rfl
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  have h1 := hmv.old.block_le hS hJ x y
  have h2 := hold.block_le hS hJ x y
  linarith

/-- **The profile clause.** -/
lemma Moved.profile_le {H V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {S : Matrix Λ Λ ℝ} {J : ℝ} {z : ℂ} {g g' : Λ → ℂ}
    (hold : Old H S J z g) (hmv : Moved H V S J z g g') (hS : WalkFacts S) (hJ : 4000 ≤ J) {Cpr : ℝ} {q₀ : ℕ}
    (hq : 1 ≤ Cpr * q₀ * J) (hJk : 24 * ((2 * (q₀ + 1)).factorial : ℝ) ≤ J)
    (hε : ‖V‖ * J ^ (2000 + 18 * (q₀ + 1)) ≤ 1) (x y : Λ) :
    matOpNorm (block (shiftedResolvent (H + V) S (timeOf J) z g' - shiftedResolvent H S (timeOf J) z g) x y) ≤
      J ^ (-100 : ℝ) * profile Cpr q₀ J x.1 y.1 := by
  have hJ0 : 0 < J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  obtain ⟨ha, hb⟩ := hmv.block_sub_le hold hS hJ x y
  set u := ‖block (shiftedResolvent (H + V) S (timeOf J) z g' - shiftedResolvent H S (timeOf J) z g) x y‖
  change u ≤ _
  set d : ℝ := (supDist x.1 y.1 : ℝ)
  set k := q₀ + 1
  set ε := ‖V‖
  have hε0 : 0 ≤ ε := norm_nonneg _
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hκ : 0 < (J ^ 9)⁻¹ := by positivity
  have hT : (J ^ 100)⁻¹ * ((1 + d) ^ k)⁻¹ ≤ J ^ (-100 : ℝ) * profile Cpr q₀ J x.1 y.1 := by
    rw [rpow_neg_hundred hJ0]
    exact mul_le_mul_of_nonneg_left (profile_ge hq x.1 y.1) (by positivity)
  refine le_trans ?_ hT
  have hu0 : 0 ≤ u := norm_nonneg _
  have hT0 : 0 < (J ^ 100)⁻¹ * ((1 + d) ^ k)⁻¹ := by positivity
  refine (pow_le_pow_iff_left₀ hu0 hT0.le two_ne_zero).1 ?_
  have hab : u ^ 2 ≤ 8 * J ^ 53 * ε * Real.exp (-((J ^ 9)⁻¹ * d)) := by
    calc u ^ 2 = u * u := sq u
      _ ≤ (J ^ 50 * ε) * (8 * J ^ 3 * Real.exp (-((J ^ 9)⁻¹ * d))) :=
          mul_le_mul ha hb hu0 (by positivity)
      _ = 8 * J ^ 53 * ε * Real.exp (-((J ^ 9)⁻¹ * d)) := by ring
  refine hab.trans ?_
  have hP := pow_mul_exp_le hκ hd (2 * k)
  have he : Real.exp (J ^ 9)⁻¹ ≤ 3 := by
    have h1 : (J ^ 9)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hJ1)
    have h2 := Real.abs_exp_sub_one_le (x := (J ^ 9)⁻¹) (by rw [abs_of_pos hκ]; exact h1)
    rw [abs_of_pos hκ] at h2
    linarith [(abs_le.mp h2).2]
  have hκk : 1 / ((J ^ 9)⁻¹) ^ (2 * k) = J ^ (18 * k) := by
    rw [inv_pow, one_div, inv_inv, ← pow_mul]
    ring_nf
  have hP' : (1 + d) ^ (2 * k) * Real.exp (-((J ^ 9)⁻¹ * d)) ≤ 3 * (2 * k).factorial * J ^ (18 * k) := by
    refine hP.trans ?_
    rw [div_eq_mul_one_div, hκk]
    calc ((2 * k).factorial : ℝ) * Real.exp (J ^ 9)⁻¹ * J ^ (18 * k) ≤ (2 * k).factorial * 3 * J ^ (18 * k) := by
          gcongr
      _ = 3 * (2 * k).factorial * J ^ (18 * k) := by ring
  have hfin : 24 * (2 * k).factorial * J ^ (253 + 18 * k) * ε ≤ 1 := by
    calc 24 * (2 * k).factorial * J ^ (253 + 18 * k) * ε ≤ J * J ^ (253 + 18 * k) * ε := by gcongr
      _ = ε * J ^ (254 + 18 * k) := by ring
      _ ≤ ε * J ^ (2000 + 18 * k) := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hJ1 (by omega)) hε0
      _ ≤ 1 := hε
  have e2 : ((J ^ 100)⁻¹ * ((1 + d) ^ k)⁻¹) ^ 2 = 1 / (J ^ 200 * (1 + d) ^ (2 * k)) := by
    field_simp
    ring
  rw [e2, le_div_iff₀ (by positivity)]
  calc 8 * J ^ 53 * ε * Real.exp (-((J ^ 9)⁻¹ * d)) * (J ^ 200 * (1 + d) ^ (2 * k)) =
      8 * J ^ 253 * ε * ((1 + d) ^ (2 * k) * Real.exp (-((J ^ 9)⁻¹ * d))) := by ring
    _ ≤ 8 * J ^ 253 * ε * (3 * (2 * k).factorial * J ^ (18 * k)) := by gcongr
    _ = 24 * (2 * k).factorial * J ^ (253 + 18 * k) * ε := by ring
    _ ≤ 1 := hfin

/-- **The imaginary parts of the diagonal blocks.** -/
lemma Moved.imPart_le {H V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {S : Matrix Λ Λ ℝ} {J : ℝ} {z : ℂ} {g g' : Λ → ℂ}
    (hmv : Moved H V S J z g g') (x : Λ) :
    matOpNorm (matImPart (block (shiftedResolvent (H + V) S (timeOf J) z g') x x) -
      matImPart (block (shiftedResolvent H S (timeOf J) z g) x x)) ≤ J ^ 50 * ‖V‖ := by
  have e : matImPart (block (shiftedResolvent (H + V) S (timeOf J) z g') x x) -
      matImPart (block (shiftedResolvent H S (timeOf J) z g) x x) =
      matImPart (block (shiftedResolvent (H + V) S (timeOf J) z g' - shiftedResolvent H S (timeOf J) z g) x x) := by
    have eb : block (shiftedResolvent (H + V) S (timeOf J) z g' - shiftedResolvent H S (timeOf J) z g) x x =
        block (shiftedResolvent (H + V) S (timeOf J) z g') x x - block (shiftedResolvent H S (timeOf J) z g) x x := rfl
    rw [eb, matImPart, matImPart, matImPart, Matrix.conjTranspose_sub, ← smul_sub]
    congr 1
    abel
  change ‖_‖ ≤ _
  rw [e]
  exact (QD.Lib.MatImPart.norm_matImPart_le _).trans ((QD.Lib.norm_block_le _ x x).trans hmv.res)

/-- **The excesses** change by at most `J^{50}ε` and `4J²·J^{42}ε`. -/
lemma Moved.excess_le {H V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {S : Matrix Λ Λ ℝ} {J : ℝ} {z : ℂ} {g g' : Λ → ℂ}
    (hold : Old H S J z g) (hmv : Moved H V S J z g g') (hJ : 4 ≤ J) (Q : Finset (Fin 3 → ℤ)) (C : ℝ) :
    |excessNorm Q C (fun x => matOpNorm (block (shiftedResolvent (H + V) S (timeOf J) z g') x x)) -
        excessNorm Q C (fun x => matOpNorm (block (shiftedResolvent H S (timeOf J) z g) x x))| ≤ J ^ 50 * ‖V‖ ∧
      |excessNorm Q C (fun x => ((g' x).im)⁻¹) - excessNorm Q C (fun x => ((g x).im)⁻¹)| ≤ J ^ 45 * ‖V‖ := by
  have hJ0 : 0 < J := by linarith
  have hε0 := norm_nonneg V
  refine ⟨abs_excessNorm_sub_le Q C (by positivity) fun x => ?_, abs_excessNorm_sub_le Q C (by positivity) fun x => ?_⟩
  · have eb : block (shiftedResolvent (H + V) S (timeOf J) z g' - shiftedResolvent H S (timeOf J) z g) x x =
        block (shiftedResolvent (H + V) S (timeOf J) z g') x x - block (shiftedResolvent H S (timeOf J) z g) x x := rfl
    change |‖block (shiftedResolvent (H + V) S (timeOf J) z g') x x‖ - ‖block (shiftedResolvent H S (timeOf J) z g) x x‖|
      ≤ _
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [← eb]
    exact (QD.Lib.norm_block_le _ x x).trans hmv.res
  · have ha := hold.im_g x
    have ha' := hmv.old.im_g x
    have hpos : 0 < (2 * J)⁻¹ := by positivity
    have hd : |(g x).im - (g' x).im| ≤ J ^ 42 * ‖V‖ := by
      have h1 : |(g' x - g x).im| ≤ ‖g' x - g x‖ := Complex.abs_im_le_norm _
      have h2 : ‖g' x - g x‖ ≤ ‖g' - g‖ := norm_le_pi_norm (g' - g) x
      rw [Complex.sub_im, abs_sub_comm] at h1
      linarith [hmv.near]
    have hg' : 0 < (g' x).im := lt_of_lt_of_le hpos ha'
    have hg : 0 < (g x).im := lt_of_lt_of_le hpos ha
    rw [inv_sub_inv hg'.ne' hg.ne', abs_div, abs_of_pos (mul_pos hg' hg), div_le_iff₀ (mul_pos hg' hg)]
    have hprod : (2 * J)⁻¹ * (2 * J)⁻¹ ≤ (g' x).im * (g x).im := mul_le_mul ha' ha hpos.le hg'.le
    have e : J ^ 45 * ‖V‖ * ((2 * J)⁻¹ * (2 * J)⁻¹) = J ^ 42 * ‖V‖ * (J / 4) := by
      field_simp
      ring
    have hJ4 : J ^ 42 * ‖V‖ ≤ J ^ 42 * ‖V‖ * (J / 4) := le_mul_of_one_le_right (by positivity) (by linarith)
    calc |(g x).im - (g' x).im| ≤ J ^ 42 * ‖V‖ := hd
      _ ≤ J ^ 45 * ‖V‖ * ((2 * J)⁻¹ * (2 * J)⁻¹) := by rw [e]; exact hJ4
      _ ≤ J ^ 45 * ‖V‖ * ((g' x).im * (g x).im) := mul_le_mul_of_nonneg_left hprod (by positivity)

/-- The entries of the change of `X⁺ = 𝒳(G, G^*)` decay. -/
lemma Moved.twoResAdj_entry_le {H V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {S : Matrix Λ Λ ℝ} {J : ℝ} {z : ℂ}
    {g g' : Λ → ℂ} (hold : Old H S J z g) (hmv : Moved H V S J z g g') (hS : WalkFacts S) (hJ : 4000 ≤ J) (x y : Λ) :
    ‖(twoRes (shiftedResolvent (H + V) S (timeOf J) z g') (shiftedResolvent (H + V) S (timeOf J) z g')ᴴ -
        twoRes (shiftedResolvent H S (timeOf J) z g) (shiftedResolvent H S (timeOf J) z g)ᴴ) x y‖ ≤
      8 * J ^ 53 * ‖V‖ * Real.exp (-((J ^ 9)⁻¹ * supDist x.1 y.1)) := by
  set G' := shiftedResolvent (H + V) S (timeOf J) z g'
  set G := shiftedResolvent H S (timeOf J) z g
  rw [QD.Lib.Approx.twoRes_sub_tel, ← Matrix.conjTranspose_sub, Matrix.add_apply]
  refine (norm_add_le _ _).trans ?_
  have h1 := norm_twoRes_apply_le (G' - G) G'ᴴ x y
  have h2 := norm_twoRes_apply_le G (G' - G)ᴴ x y
  rw [norm_block_conjTranspose] at h1 h2
  obtain ⟨ha, -⟩ := hmv.block_sub_le hold hS hJ x y
  have hb' := hmv.old.block_le hS hJ x y
  have hb := hold.block_le hS hJ x y
  have hJ0 : 0 < J := by linarith
  calc ‖twoRes (G' - G) G'ᴴ x y‖ + ‖twoRes G (G' - G)ᴴ x y‖
      ≤ ‖block (G' - G) x y‖ * ‖block G' x y‖ + ‖block G x y‖ * ‖block (G' - G) x y‖ := add_le_add h1 h2
    _ ≤ (J ^ 50 * ‖V‖) * (4 * J ^ 3 * Real.exp (-((J ^ 9)⁻¹ * supDist x.1 y.1))) +
        (4 * J ^ 3 * Real.exp (-((J ^ 9)⁻¹ * supDist x.1 y.1))) * (J ^ 50 * ‖V‖) :=
        add_le_add (mul_le_mul ha hb' (norm_nonneg _) (by positivity))
          (mul_le_mul hb ha (norm_nonneg _) (by positivity))
    _ = 8 * J ^ 53 * ‖V‖ * Real.exp (-((J ^ 9)⁻¹ * supDist x.1 y.1)) := by ring

/-- The displacement weight is at most `(1 + d)^{200}` for `h ≥ 1`. -/
lemma norm_dispWeight_le {h : ℝ} (hh : 1 ≤ h) (i : Fin 3) (x y : Fin 3 → ℤ) :
    ‖(((x i - y i : ℤ) : ℂ) / (h : ℂ)) ^ Numbers.displacementPower‖ ≤ (1 + (supDist x y : ℝ)) ^ 200 := by
  have hp : Numbers.displacementPower = 200 := rfl
  rw [hp, norm_pow, norm_div, Complex.norm_real, Complex.norm_intCast, Real.norm_of_nonneg (by linarith)]
  refine pow_le_pow_left₀ (by positivity) ?_ 200
  have h1 : |((x i - y i : ℤ) : ℝ)| ≤ supDist x y := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast natAbs_le_supDist x y i
  calc |((x i - y i : ℤ) : ℝ)| / h ≤ |((x i - y i : ℤ) : ℝ)| := div_le_self (abs_nonneg _) hh
    _ ≤ 1 + supDist x y := by linarith

lemma abs_matOpNorm_sub_le {n : Type*} [Fintype n] [DecidableEq n] (A' A : Matrix n n ℂ) :
    |matOpNorm A' - matOpNorm A| ≤ ‖A' - A‖ := by
  change |‖A'‖ - ‖A‖| ≤ _
  exact abs_norm_sub_norm_le _ _

/-- The numbers of the displacement bound. -/
lemma disp_numbers {J ε F P : ℝ} (hJ1 : 1 ≤ J) (hε0 : 0 ≤ ε) (hF : 0 ≤ F) (hP : 0 ≤ P) (hJd : 24 * F * P ≤ J) {N : ℕ}
    (hN : 1989 ≤ N) (hε : ε * J ^ N ≤ 1) {A B : ℝ} (hA : A ≤ F * 3 * (P * J ^ 1800)) (hB0 : 0 ≤ B) (hB : B ≤ J ^ 35) :
    8 * J ^ 53 * ε * A * B ≤ J ^ (-100 : ℝ) := by
  have hJ0 : 0 < J := by linarith
  have hc : 0 ≤ 8 * J ^ 53 * ε := by positivity
  calc 8 * J ^ 53 * ε * A * B ≤ 8 * J ^ 53 * ε * (F * 3 * (P * J ^ 1800)) * J ^ 35 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hA hc) hB hB0
          (mul_nonneg hc (mul_nonneg (mul_nonneg hF (by norm_num)) (mul_nonneg hP (by positivity))))
    _ = (24 * F * P) * (J ^ 1888 * ε) := by ring
    _ ≤ J * (J ^ 1888 * ε) := mul_le_mul_of_nonneg_right hJd (by positivity)
    _ = J ^ 1889 * ε := by ring
    _ ≤ J ^ (-100 : ℝ) := small_of hJ1 hε0 hε (by omega)

/-- **The displacement clause.** -/
lemma Moved.disp_le {H V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {S : Matrix Λ Λ ℝ} {J : ℝ} {z : ℂ} {g g' : Λ → ℂ}
    (hold : Old H S J z g) (hmv : Moved H V S J z g g') (hS : WalkFacts S) (hJ : 4000 ≤ J)
    (hcard : (Fintype.card Λ : ℝ) ≤ Real.exp (3 * J)) (hJd : 24 * ((200).factorial : ℝ) * 2 ^ 200 ≤ J) {N : ℕ}
    (hN : 1989 ≤ N) (hε : ‖V‖ * J ^ N ≤ 1) (hz0 : 0 ≤ z.im) (hz1 : z.im ≤ 1 / 2) (K : Matrix Λ Λ ℂ) (i : Fin 3) :
    |displacementError (tauOf J) z.im i
          (twoRes (shiftedResolvent (H + V) S (timeOf J) z g') (shiftedResolvent (H + V) S (timeOf J) z g')ᴴ) K -
        displacementError (tauOf J) z.im i
          (twoRes (shiftedResolvent H S (timeOf J) z g) (shiftedResolvent H S (timeOf J) z g)ᴴ) K| ≤
      J ^ (-100 : ℝ) := by
  have hJ0 : 0 < J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  set X' := twoRes (shiftedResolvent (H + V) S (timeOf J) z g') (shiftedResolvent (H + V) S (timeOf J) z g')ᴴ
  set X := twoRes (shiftedResolvent H S (timeOf J) z g) (shiftedResolvent H S (timeOf J) z g)ᴴ
  set a := tauOf J + z.im
  have hτ : tauOf J ≤ 1 / 2 := by
    rw [tauOf_eq hJ0]
    exact inv_le_of_inv_le₀ (by norm_num) (by nlinarith)
  have ha0 : 0 < a := by have := tauOf_pos hJ0; positivity
  have ha1 : a ≤ 1 := by linarith
  obtain ⟨h, hhdef⟩ : ∃ h, h = heightLength (tauOf J) z.im := ⟨_, rfl⟩
  have hh1 : 1 ≤ h := hhdef ▸ Real.one_le_rpow_of_pos_of_le_one_of_nonpos ha0 ha1 (by norm_num)
  have hh2 : h ^ (-2 : ℝ) = a := by
    rw [hhdef, heightLength, ← Real.rpow_mul ha0.le]
    norm_num
  set B : Matrix Λ Λ ℂ := Matrix.of fun x y =>
    (((x.1 i - y.1 i : ℤ) : ℂ) / (h : ℂ)) ^ Numbers.displacementPower * (X' - X) x y
  have hB : (Matrix.of fun x y : Λ => (((x.1 i - y.1 i : ℤ) : ℂ) / (h : ℂ)) ^ Numbers.displacementPower * (X' - K) x y) -
      (Matrix.of fun x y : Λ => (((x.1 i - y.1 i : ℤ) : ℂ) / (h : ℂ)) ^ Numbers.displacementPower * (X - K) x y) = B := by
    ext x y
    simp only [B, Matrix.sub_apply, Matrix.of_apply]
    ring
  set κ := (J ^ 9)⁻¹
  have hκ : 0 < κ := by positivity
  have hent : ∀ x y : Λ, ‖B x y‖ ≤
      8 * J ^ 53 * ‖V‖ * ((1 + (supDist x.1 y.1 : ℝ)) ^ 200 * Real.exp (-(κ * supDist x.1 y.1))) := by
    intro x y
    simp only [B, Matrix.of_apply, norm_mul]
    calc _ ≤ (1 + (supDist x.1 y.1 : ℝ)) ^ 200 * (8 * J ^ 53 * ‖V‖ * Real.exp (-(κ * supDist x.1 y.1))) :=
          mul_le_mul (norm_dispWeight_le hh1 i x.1 y.1) (hmv.twoResAdj_entry_le hold hS hJ x y) (norm_nonneg _)
            (by positivity)
      _ = _ := by ring
  have hentT : ∀ x y : Λ, ‖Bᵀ x y‖ ≤
      8 * J ^ 53 * ‖V‖ * ((1 + (supDist x.1 y.1 : ℝ)) ^ 200 * Real.exp (-(κ * supDist x.1 y.1))) := by
    intro x y
    rw [Matrix.transpose_apply, QD.Lib.SupDist.supDist_comm]
    exact hent y x
  set r := radius J
  have hr : 3 * J ≤ κ / 2 * r := by
    have h1 : J ^ 11 ≤ (r : ℝ) := le_radius J
    calc 3 * J ≤ J ^ 2 / 2 := by nlinarith
      _ = κ / 2 * J ^ 11 := by simp only [κ]; field_simp
      _ ≤ κ / 2 * r := by gcongr
  have hc1 := card_mul_exp_le hcard hr
  have hrb := rowBound_le hJ
  rw [rowBound_eq] at hrb
  have he : Real.exp (κ / 2) ≤ 3 := by
    have h1 : κ / 2 ≤ 1 := by have : κ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hJ1); linarith
    have h3 : |κ / 2| = κ / 2 := abs_of_pos (half_pos hκ)
    have h2 := Real.abs_exp_sub_one_le (x := κ / 2) (by rw [h3]; exact h1)
    rw [h3] at h2
    linarith [(abs_le.mp h2).2]
  have hk : 1 / (κ / 2) ^ 200 = 2 ^ 200 * J ^ 1800 := by
    simp only [κ]
    field_simp
  have hS0 : (0 : ℝ) ≤ (((2 * r + 1) ^ 3 : ℕ) : ℝ) + Fintype.card Λ * Real.exp (-(κ / 2 * r)) := by positivity
  have hS1 : (((2 * r + 1) ^ 3 : ℕ) : ℝ) + Fintype.card Λ * Real.exp (-(κ / 2 * r)) ≤ J ^ 35 := by linarith
  have hA : ((200).factorial : ℝ) * Real.exp (κ / 2) / (κ / 2) ^ 200 ≤
      ((200).factorial : ℝ) * 3 * (2 ^ 200 * J ^ 1800) := by
    rw [div_eq_mul_one_div, hk]
    gcongr
  have hBd := disp_numbers hJ1 (norm_nonneg V) (Nat.cast_nonneg _) (by positivity) hJd hN hε hA hS0 hS1
  have hc0 : 0 ≤ 8 * J ^ 53 * ‖V‖ := mul_nonneg (by positivity) (norm_nonneg V)
  have hfac : 0 ≤ ((200).factorial : ℝ) * Real.exp (κ / 2) / (κ / 2) ^ 200 :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le) (pow_nonneg (half_pos hκ).le _)
  have hBn : ‖B‖ ≤ 8 * J ^ 53 * ‖V‖ * (((200).factorial : ℝ) * Real.exp (κ / 2) / (κ / 2) ^ 200) *
      ((((2 * r + 1) ^ 3 : ℕ) : ℝ) + Fintype.card Λ * Real.exp (-(κ / 2 * r))) :=
    QD.Lib.Schur.norm_le_of_row_col_sum B (mul_nonneg (mul_nonneg hc0 hfac) hS0)
      (fun x => weighted_row_le hc0 hκ 200 hent r x)
      (fun y => (Finset.sum_congr rfl fun x _ => by rw [Matrix.transpose_apply]).trans_le
        (weighted_row_le (A := Bᵀ) hc0 hκ 200 hentT r y))
  rw [displacementError, displacementError, ← hhdef, hh2, ← mul_sub, abs_mul, abs_of_pos ha0]
  refine (mul_le_of_le_one_left (abs_nonneg _) ha1).trans ?_
  refine (abs_matOpNorm_sub_le _ _).trans ?_
  rw [hB]
  exact hBn.trans hBd

/-- **The changes at one parameter** (the clauses of `Changes` in the statement). -/
theorem Moved.changes {H V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {S : Matrix Λ Λ ℝ} {J : ℝ} {z : ℂ} {g g' : Λ → ℂ}
    (hold : Old H S J z g) (hmv : Moved H V S J z g g') (hS : WalkFacts S) (hJ : 4000 ≤ J)
    (hcard : (Fintype.card Λ : ℝ) ≤ Real.exp (3 * J)) {Cpr : ℝ} {q₀ : ℕ} (hq : 1 ≤ Cpr * q₀ * J)
    (hJk : 24 * ((2 * (q₀ + 1)).factorial : ℝ) ≤ J) (hJd : 24 * ((200).factorial : ℝ) * 2 ^ 200 ≤ J)
    (hε : ‖V‖ * J ^ (2000 + 18 * (q₀ + 1)) ≤ 1) (hz0 : 0 ≤ z.im) (hz1 : z.im ≤ 1 / 2) (Cemp : ℝ)
    (K : Matrix Λ Λ ℂ) :
    |matOpNorm (H + V) - matOpNorm H| ≤ J ^ (-100 : ℝ) ∧
      (∀ x, ‖g' x - g x‖ ≤ J ^ (-100 : ℝ)) ∧
      (∀ x y, matOpNorm (block (shiftedResolvent (H + V) S (timeOf J) z g' - shiftedResolvent H S (timeOf J) z g) x y) ≤
        J ^ (-100 : ℝ) * profile Cpr q₀ J x.1 y.1) ∧
      (∀ x, matOpNorm (matImPart (block (shiftedResolvent (H + V) S (timeOf J) z g') x x) -
        matImPart (block (shiftedResolvent H S (timeOf J) z g) x x)) ≤ J ^ (-100 : ℝ)) ∧
      (∀ Q ⊆ Λ, IsBoxWithSidesAtLeast J Q →
        |excessNorm Q Cemp (fun x => matOpNorm (block (shiftedResolvent (H + V) S (timeOf J) z g') x x)) -
            excessNorm Q Cemp (fun x => matOpNorm (block (shiftedResolvent H S (timeOf J) z g) x x))| ≤
          J ^ (-100 : ℝ) ∧
        |excessNorm Q Cemp (fun x => ((g' x).im)⁻¹) - excessNorm Q Cemp (fun x => ((g x).im)⁻¹)| ≤ J ^ (-100 : ℝ)) ∧
      (∀ i : Fin 3,
        |displacementError (tauOf J) z.im i
              (twoRes (shiftedResolvent (H + V) S (timeOf J) z g') (shiftedResolvent (H + V) S (timeOf J) z g')ᴴ) K -
            displacementError (tauOf J) z.im i
              (twoRes (shiftedResolvent H S (timeOf J) z g) (shiftedResolvent H S (timeOf J) z g)ᴴ) K| ≤
          J ^ (-100 : ℝ)) := by
  have hJ1 : 1 ≤ J := by linarith
  have hε0 := norm_nonneg V
  have hN : ∀ L : ℕ, L ≤ 1900 → J ^ L * ‖V‖ ≤ J ^ (-100 : ℝ) := fun L hL => small_of hJ1 hε0 hε (by omega)
  refine ⟨?_, fun x => ?_, fun x y => hmv.profile_le hold hS hJ hq hJk hε x y, fun x => ?_, fun Q _ _ => ?_,
    fun i => hmv.disp_le hold hS hJ hcard hJd (by omega) hε hz0 hz1 K i⟩
  · refine (abs_matOpNorm_sub_le _ _).trans ?_
    rw [add_sub_cancel_left]
    simpa using hN 0 (by norm_num)
  · exact (norm_le_pi_norm (g' - g) x).trans (hmv.near.trans (hN 42 (by norm_num)))
  · exact (hmv.imPart_le x).trans (hN 50 (by norm_num))
  · obtain ⟨h1, h2⟩ := hmv.excess_le hold (by linarith) Q Cemp
    exact ⟨h1.trans (hN 50 (by norm_num)), h2.trans (hN 45 (by norm_num))⟩

end QD.Inputchange
