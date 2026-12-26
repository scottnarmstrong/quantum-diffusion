module

public import QD.Proofs.M9Realrelative.Bounds

/-!
# Lemma 14.22: what the event provides

§14.15: on one input of the event at the new length the trace fields are the selected ones, and the
crude bounds, the comparisons with the nearby parameters and the two real estimates hold.
-/

@[expose] public section

open Matrix
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.M9Realrelative

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The lengths, sizes and smallness conditions used on the event. -/
structure Sizes (Λ : Finset (Fin 3 → ℤ)) (M : ℕ) (cf : Cond) (𝒢 : Finpartition Λ) (J E A a ε N N₀ Cpr : ℝ) (n : ℕ)
    (p : M9.Params) (Z : List ℂ) : Prop where
  nonneg : ∀ x j, 0 ≤ cf x j
  degree : ∀ x, cf.degree x ≤ 1 / 2
  large : 1 ≤ J
  side : IsCubeOfSide Λ n
  many : J ^ (90 : ℝ) ≤ n
  orbital : 0 < M
  orbital_le : (M : ℝ) ≤ J
  energy : |E| ≤ A
  nonneg_A : 0 ≤ A
  bulk : A < 2
  small : J ^ (-5 : ℝ) ≤ kappa A ^ 2 / 40
  nu : 0 < p.ν₀ ∧ p.ν₀ ≤ 1
  order : 0 ≤ p.q₀
  Cpr_nonneg : 0 ≤ Cpr
  grid : IsGridOfLevel (ellOf J) Λ 𝒢
  rms_le : a ≤ kappa A / 20
  same_small : (M : ℝ) ^ (-Numbers.sameSignExp) ≤ 1 ∧ (M : ℝ) ^ (-Numbers.sameSignExp) * (16 / (4 - A ^ 2)) ≤ 1 / 2
  eps : ε ≤ 1 / 4
  tail : N₀ ≤ N
  params : ∀ z ∈ Z, 0 < z.im ∧ z.im ≤ J ^ (-10 : ℝ) ∧ |z.re - E| ≤ J ^ (-10 : ℝ) ∧ |z.re| ≤ A

/-- The parameters of one pair: the energy twice, or two parameters of `Z`. -/
def IsPair (E : ℝ) (Z : List ℂ) (w w' : ℂ) : Prop :=
  (w = E ∧ w' = E) ∨ (w ∈ Z ∧ w' ∈ Z)

/-- What one input of the event provides. -/
structure Facts (S : Matrix Λ Λ ℝ) (cf : Cond) (𝒢 : Finpartition Λ) (J E A a e C : ℝ) (n j : ℕ) (p : M9.Params)
    (Cpr N₀ : ℝ) (Z : List ℂ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop where
  base : Base S cf 𝒢 J E A a n p Cpr H
  near : Near S J E n N₀ p.γ₄ (kappa A) H E
  nearZ : ∀ z ∈ Z, Near S J E n N₀ p.γ₄ (kappa A) H z
  pairs : ∀ w w', IsPair E Z w w' →
    ‖Xmat S J H w w' (gsel S J w H) (gsel S J w' H) - Xmat S J H E E (gsel S J E H) (gsel S J E H)‖ ≤ J ^ (-5 : ℝ) ∧
    IsUnit (1 + (tauOf J : ℂ) • (Xmat S J H w w' (gsel S J w H) (gsel S J w' H) * (1 - cplx S)))
  positive : ∀ g, IsPositiveBranch H S (timeOf J) E g → g = gsel S J E H
  upper : ∀ gZ : ℂ → Λ → ℂ, (∀ z ∈ Z, IsUpperSolution H S (timeOf J) z (gZ z)) → ∀ z ∈ Z, gZ z = gsel S J z H
  real : ‖Dreal S (cellAverage 𝒢) J E H‖ ≤ C * J ^ (-(4 * p.γ₃))
  mixed : ∀ z₁ ∈ Z, ∀ z₂ ∈ Z, ‖Dmix S (cellAverage 𝒢) J E z₁ z₂ H‖ ≤ C * J ^ (-5 : ℝ)
  supported : j ≠ 0 → ∀ f : Λ → ℝ, IsSupportedInBox (J ^ (1.05 : ℝ)) f →
    ‖(fun x => (f x : ℂ)) ⬝ᵥ ((realC S (cellAverage 𝒢) (timeOf J) E (gsel S J E H)
        (shiftedResolvent H S (timeOf J) (E : ℂ) (gsel S J E H)) -
      realU S (cellAverage 𝒢) (timeOf J) E (gsel S J E H)) *ᵥ fun x => (f x : ℂ))‖ ≤
      e * ((fun x => (f x : ℂ)) ⬝ᵥ (realU S (cellAverage 𝒢) (timeOf J) E (gsel S J E H) *ᵥ fun x => (f x : ℂ))).re
  disp : ∀ i, displacementError (tauOf J) 0 i (Xmat S J H E E (gsel S J E H) (gsel S J E H))
    (walkKernel S (timeOf J) (mscBoundary E) (conj (mscBoundary E))) ≤ 1 / 5

lemma normInfInf_nonneg [Nonempty Λ] (Y : Matrix Λ Λ ℂ) : 0 ≤ normInfInf Y := by
  obtain ⟨x⟩ := ‹Nonempty Λ›
  exact le_trans (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (Finset.le_sup' (fun i => ∑ j, ‖Y i j‖) (Finset.mem_univ x))

lemma normOneOne_nonneg [Nonempty Λ] (Y : Matrix Λ Λ ℂ) : 0 ≤ normOneOne Y := by
  obtain ⟨x⟩ := ‹Nonempty Λ›
  exact le_trans (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (Finset.le_sup' (fun j => ∑ i, ‖Y i j‖) (Finset.mem_univ x))

lemma norm_le_of_three [Nonempty Λ] {Y : Matrix Λ Λ ℂ} {r : ℝ} (h : matOpNorm Y + normInfInf Y + normOneOne Y ≤ r) :
    ‖Y‖ ≤ r := by
  rw [← matOpNorm_eq_norm]
  linarith [normInfInf_nonneg Y, normOneOne_nonneg Y]

lemma mOf_upper {z : ℂ} (hz : 0 < z.im) : mOf z = scStieltjes z := by
  rw [mOf, ite_eq_right hz.ne']

/-- The semicircle value at a parameter near the energy. -/
lemma mOf_near {A E J : ℝ} {z : ℂ} (hE : |E| ≤ A) (hre : |z.re| ≤ A) (hA0 : 0 ≤ A) (hA : A < 2) (hJ : 1 ≤ J)
    (him : 0 < z.im) (himJ : z.im ≤ J ^ (-10 : ℝ)) (hd : |z.re - E| ≤ J ^ (-10 : ℝ)) :
    ‖mOf z - mscBoundary E‖ ≤ J ^ (-10 : ℝ) / kappa A ∧ kappa A ≤ (mOf z).im ∧ ‖mOf z‖ ≤ 1 := by
  obtain ⟨hk, -⟩ := kappa_facts hA0 hA
  have h1 : z.im ≤ 1 := himJ.trans (Real.rpow_le_one_of_one_le_of_nonpos hJ (by norm_num))
  have em : QD.Lib.Moment.mval z.re z.im = mOf z := by
    rw [QD.Lib.Moment.mval_eq, ite_eq_left him, mOf_upper him]
  have eE : QD.Lib.Moment.mval E 0 = mscBoundary E := by
    rw [QD.Lib.Moment.mval_eq, ite_eq_right (lt_irrefl 0)]
  obtain ⟨-, hpos, hn1, -, hsq⟩ := QD.Lib.Moment.mval_facts hre hA him.le h1
  rw [em] at hpos hn1 hsq
  refine ⟨?_, ?_, hn1⟩
  · have h2 := QD.Lib.MscLipschitz.norm_mval_sub_le hre hE hA him.le h1 le_rfl zero_le_one
    rw [em, eE] at h2
    refine h2.trans ?_
    have h3 : ‖(⟨z.re, z.im⟩ : ℂ) - ⟨E, 0⟩‖ ≤ 2 * J ^ (-10 : ℝ) := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      rw [Complex.sub_re, Complex.sub_im]
      simp only [sub_zero]
      rw [abs_of_pos him]
      linarith
    change _ / (2 * kappa A) ≤ _
    rw [div_le_div_iff₀ (mul_pos two_pos hk) hk]
    refine (mul_le_mul_of_nonneg_right h3 hk.le).trans_eq ?_
    ring
  · have h4 : √((4 - A ^ 2) / 64) ≤ √((mOf z).im ^ 2) := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq hpos.le] at h4

/-- **The facts of the event** on one input. -/
lemma facts_of_event [Nonempty Λ] {S : Matrix Λ Λ ℝ} {cf : Cond} {𝒢 : Finpartition Λ} {J E A a e C ε N N₀ Cpr Cemp : ℝ}
    {n j : ℕ} {p : M9.Params} {Z : List ℂ} {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hS : S = walkMatrix cf Λ)
    (h : Sizes Λ M cf 𝒢 J E A a ε N N₀ Cpr n p Z)
    (hev : M9EventClauses S p Cpr Cemp J n j E 𝒢 Z a e C ε N H) : Facts S cf 𝒢 J E A a e C n j p Cpr N₀ Z H := by
  obtain ⟨hHm, -, g, hg, hcl, gZ, hgZ, hex⟩ := hev
  have hwalk : Walk S cf J := ⟨hS, h.nonneg, h.degree, h.large⟩
  have hJ0 : 0 < J := lt_of_lt_of_le one_pos h.large
  have hpos : ∀ g', IsPositiveBranch H S (timeOf J) E g' → g' = gsel S J E H := fun g' hg' =>
    (hwalk.gsel_eq h.orbital hHm (Or.inr ⟨Complex.ofReal_im E, by rwa [Complex.ofReal_re]⟩)).symm
  have hup : ∀ gZ' : ℂ → Λ → ℂ, (∀ z ∈ Z, IsUpperSolution H S (timeOf J) z (gZ' z)) → ∀ z ∈ Z,
      gZ' z = gsel S J z H := fun gZ' hu z hz => (hwalk.gsel_eq h.orbital hHm (Or.inl (hu z hz))).symm
  have eg := hpos g hg
  subst eg
  have egZ := hup gZ hgZ
  have hR : M9RealClauses S p Cpr Cemp J n E 𝒢 a C ε N H (gsel S J E H) := by
    split_ifs at hcl
    · exact hcl.1
    · exact hcl.1
  obtain ⟨hG1, hG2, hunit, hreal, htails, -⟩ := hR
  obtain ⟨hcrude, hsame, hdisp⟩ := hG1
  obtain ⟨hplus, hrep, -, -, -, hz, hpair, hmix⟩ := hex
  obtain ⟨hk, -, -, hk2, -⟩ := kappa_facts h.nonneg_A h.bulk
  have hℓ : 0 < ellOf J := Nat.ceil_pos.2 (Real.rpow_pos_of_pos hJ0 _)
  have hrms : ∀ Q ∈ 𝒢.parts, rmsDeviation Q (gsel S J E H) (mscBoundary E) ≤ a := fun Q hQ => by
    obtain ⟨hsub, hsides, -⟩ := cells_of_grid h.grid hℓ Q hQ
    exact (hG2 Q hsub hsides).1
  have ha0 : 0 ≤ a := by
    obtain ⟨x⟩ := ‹Nonempty Λ›
    refine le_trans ?_ (hrms _ (𝒢.part_mem.2 x.2))
    exact Real.sqrt_nonneg _
  have hn1 : (1 : ℝ) ≤ n := le_trans (Real.one_le_rpow h.large (by norm_num)) h.many
  have htailmono : ∀ G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, BlockTailsAtMost (J ^ (1 + p.γ₄ / 4)) ((n : ℝ) ^ (-N)) G →
      BlockTailsAtMost (J ^ (1 + p.γ₄ / 4)) ((n : ℝ) ^ (-N₀)) G := fun G hG => by
    have h1 : (n : ℝ) ^ (-N) ≤ (n : ℝ) ^ (-N₀) := Real.rpow_le_rpow_of_exponent_le hn1 (neg_le_neg h.tail)
    exact ⟨hG.1.trans h1, hG.2.trans h1⟩
  have hbase : Base S cf 𝒢 J E A a n p Cpr H := by
    refine ⟨hwalk, h.side, h.many, h.orbital, h.orbital_le, hHm, h.energy, h.nonneg_A, h.bulk, h.small, h.nu,
      h.order, h.Cpr_nonneg, hrms, h.rms_le, ha0, hcrude, hunit, ?_, hsame, h.same_small⟩
    rw [← matOpNorm_eq_norm]
    exact hplus.trans h.eps
  have hE4 : E ^ 2 ≤ 4 := (QD.Lib.RealFactors.msc_im_lower h.energy h.bulk).2.2
  have hnear : Near S J E n N₀ p.γ₄ (kappa A) H E := by
    refine ⟨Or.inr ⟨Complex.ofReal_im E, by rwa [Complex.ofReal_re]⟩, fun x => ?_, ?_, ?_, ?_, ?_, ?_,
      htailmono _ htails, ?_, hrep⟩
    · rw [sub_self, norm_zero]
      exact Real.rpow_nonneg hJ0.le _
    · rw [sub_self, norm_zero]
      exact Real.rpow_nonneg hJ0.le _
    · rw [mOf_real, sub_self, norm_zero]
      exact div_nonneg (Real.rpow_nonneg hJ0.le _) hk.le
    · rw [mOf_real]
      exact hk2.trans (QD.Lib.RealFactors.msc_im_lower h.energy h.bulk).2.1
    · rw [mOf_real, QD.Lib.BranchRegularity.norm_mscBoundary hE4]
    · rw [Complex.ofReal_im]
    · rw [sub_self, norm_zero]
      exact Real.rpow_nonneg hJ0.le _
  have hnearZ : ∀ z ∈ Z, Near S J E n N₀ p.γ₄ (kappa A) H z := fun z hzZ => by
    obtain ⟨h7, h5, -, htl, hrf⟩ := hz z hzZ
    obtain ⟨him, himJ, hd, hre⟩ := h.params z hzZ
    obtain ⟨hv, hlow, hupn⟩ := mOf_near h.energy hre h.nonneg_A h.bulk h.large him himJ hd
    dsimp only at h7 h5 htl hrf
    rw [egZ z hzZ] at h5 htl hrf h7
    have hsum := (hpair z hzZ z hzZ).1
    dsimp only at hsum
    replace hsum := norm_le_of_three hsum
    rw [egZ z hzZ] at hsum
    refine ⟨Or.inl (by rw [← egZ z hzZ]; exact hgZ z hzZ), fun x => ?_, by rwa [← matOpNorm_eq_norm], hv, hlow, hupn,
      him.le, htailmono _ htl, hsum, hrf.2.1⟩
    refine le_trans (le_trans ?_ (le_add_of_nonneg_right ?_)) h7
    · exact le_ciSup (f := fun x => ‖gsel S J z H x - gsel S J E H x‖) (Finite.bddAbove_range _) x
    · refine Real.iSup_nonneg fun x => Real.iSup_nonneg fun y => ?_
      rw [matOpNorm]
      exact norm_nonneg _
  refine ⟨hbase, hnear, hnearZ, ?_, hpos, hup, ?_, ?_, ?_, fun i => ?_⟩
  · rintro w w' (⟨rfl, rfl⟩ | ⟨hw, hw'⟩)
    · refine ⟨?_, hunit⟩
      rw [sub_self, norm_zero]
      exact Real.rpow_nonneg hJ0.le _
    · have h1 := (hpair w hw w' hw').2
      have h2 := (hmix w hw w' hw').1.2.2.1
      dsimp only at h1 h2
      replace h1 := norm_le_of_three h1
      rw [egZ w hw, egZ w' hw'] at h1 h2
      exact ⟨h1, h2⟩
  · rw [Dreal, Cmat_real, ← matOpNorm_eq_norm]
    exact hreal
  · intro z₁ h₁ z₂ h₂
    have h1 := (hmix z₁ h₁ z₂ h₂).2
    have e₁ := mOf_upper (h.params z₁ h₁).1
    have e₂ : conj (mOf z₂) = scStieltjes (conj z₂) := by
      rw [mOf_upper (h.params z₂ h₂).1, QD.Lib.Semicircle.scStieltjes_conj]
    dsimp only at h1
    rw [egZ z₁ h₁, egZ z₂ h₂] at h1
    rw [Dmix, Cmat_real, Cmat, Amat, Tmat, Xmat, e₁, e₂, ← matOpNorm_eq_norm]
    exact h1
  · intro hj f hf
    rw [ite_eq_right hj] at hcl
    exact hcl.2 f hf
  · exact hdisp i

end QD.M9Realrelative
