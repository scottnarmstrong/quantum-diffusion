module

public import QD.Proofs.M9Realrelative.Diff
public import QD.Defs.M9.Event
public import QD.Lib.RealFactors
public import QD.Lib.MscLipschitz
public import QD.Lib.MomentKernel
public import QD.Lib.GridTerm
public import QD.Lib.BlockSchur
public import QD.Lib.ProfileBounds
public import QD.Lib.SiteFacts
public import QD.Lib.CellAverage

/-!
# Lemma 14.22: the bounds of Lemma 14.10 on the event

proof of Lemma 14.22: "the initial good event is obtained by intersecting `M9EventClaim` with its image under
conjugation"; on it the crude bounds, the factor bounds and the two real estimates hold, with constants that do not depend on
the constant of the event.
-/

@[expose] public section

open Matrix MeasureTheory QD.Lib.PairIncrement
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate ENNReal

namespace QD.M9Realrelative

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The bulk lower bound of `Im msc` near energies `|E| ≤ A`. -/
noncomputable def kappa (A : ℝ) : ℝ :=
  √((4 - A ^ 2) / 64)

/-- The uniform constant of the factor bounds, independent of the constant of the event. -/
noncomputable def Cfac (A : ℝ) : ℝ :=
  4 + 2 / kappa A + 64 / (4 - A ^ 2)

lemma kappa_facts {A : ℝ} (hA0 : 0 ≤ A) (hA : A < 2) :
    0 < kappa A ∧ kappa A ≤ 1 / 4 ∧ kappa A ^ 2 = (4 - A ^ 2) / 64 ∧ kappa A ≤ √(4 - A ^ 2) / 2 ∧
      32 / (4 - A ^ 2) = 1 / (2 * kappa A ^ 2) ∧ 0 < 4 - A ^ 2 := by
  have h4 : 0 < 4 - A ^ 2 := by nlinarith
  have hk : 0 < kappa A := Real.sqrt_pos.2 (by positivity)
  have hk2 : kappa A ^ 2 = (4 - A ^ 2) / 64 := Real.sq_sqrt (by positivity)
  have hk4 : kappa A ≤ 1 / 4 := by nlinarith
  refine ⟨hk, hk4, hk2, ?_, ?_, h4⟩
  · have h1 : √(4 - A ^ 2) ^ 2 = 4 - A ^ 2 := Real.sq_sqrt h4.le
    have h2 := Real.sqrt_nonneg (4 - A ^ 2)
    nlinarith
  · rw [hk2]
    field_simp
    ring

/-! ### The cells of the grid -/

lemma cells_of_grid {ℓ : ℕ} {𝒢 : Finpartition Λ} (h𝒢 : IsGridOfLevel ℓ Λ 𝒢) (hℓ : 0 < ℓ) :
    ∀ Q ∈ 𝒢.parts, Q ⊆ Λ ∧ IsBoxWithSidesAtLeast ℓ Q ∧ IsBox Q ∧ ∀ x ∈ Q, ∀ y ∈ Q, supDist x y ≤ 3 * ℓ := by
  intro Q hQ
  have hsub : Q ⊆ Λ := 𝒢.le hQ
  obtain ⟨a, n, rfl, P, hP, hparts⟩ := h𝒢
  rw [hparts] at hQ
  obtain ⟨I, hI, rfl⟩ := Finset.mem_image.1 hQ
  have hIm := Fintype.mem_piFinset.1 hI
  choose u v huv using fun i => (hP i (I i) (hIm i)).1
  have hcard : ∀ i, (ℓ : ℤ) ≤ v i + 1 - u i ∧ v i + 1 - u i ≤ 3 * ℓ := fun i => by
    have h := (hP i (I i) (hIm i)).2
    rw [huv i, Int.card_Icc] at h
    omega
  have hbox : Fintype.piFinset I = box u v := by
    ext x
    simp only [Fintype.mem_piFinset, box, Finset.mem_Icc, huv]
    exact ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩, fun h i => ⟨h.1 i, h.2 i⟩⟩
  have hle : u ≤ v := fun i => by
    have := (hcard i).1
    change u i ≤ v i
    omega
  refine ⟨hsub, ⟨u, v, hle, hbox, fun i => ?_⟩, ⟨u, v, hle, hbox⟩, fun x hx y hy => ?_⟩
  · have h : (ℓ : ℤ) ≤ boxSide u v i := by
      have := (hcard i).1
      unfold boxSide
      omega
    exact_mod_cast h
  · refine Finset.sup_le fun i _ => ?_
    have hx' := Fintype.mem_piFinset.1 hx i
    have hy' := Fintype.mem_piFinset.1 hy i
    rw [huv i, Finset.mem_Icc] at hx' hy'
    have := (hcard i).2
    omega

/-! ### The abstract estimates -/

lemma norm_transform_sub_one_le (𝒢 : Finpartition Λ) {τ κ a δ : ℝ} {Δ vs : ℂ} {v e : Λ → ℂ} (hτ : 0 < τ)
    (hκ : 0 < κ) (hΔ : 0 ≤ Δ.re) (hvs : κ ≤ vs.re) (ha : a ≤ κ / 20) (ha0 : 0 ≤ a) (hδ : δ ≤ κ / 20)
    (hδ0 : 0 ≤ δ) (hv : ∀ x, ‖v x - vs‖ ≤ ‖e x‖ + δ) (he : ∀ Q ∈ 𝒢.parts, boxMean Q (fun x => ‖e x‖ ^ 2) ≤ a ^ 2) :
    ‖transformT (cellAverage 𝒢) τ Δ vs v - 1‖ ≤ 1 / 10 := by
  have hbm : ∀ Q ∈ 𝒢.parts, boxMean Q (fun x => ‖v x - vs‖ ^ 2) ≤ (κ / 10) ^ 2 := by
    intro Q hQ
    have hQΛ : Q ⊆ Λ := 𝒢.le hQ
    have hQne : Q.Nonempty := 𝒢.nonempty_of_mem_parts hQ
    have hcard : (0 : ℝ) < Q.card := by exact_mod_cast hQne.card_pos
    have h1 : boxMean Q (fun x => ‖v x - vs‖ ^ 2) ≤ 2 * boxMean Q (fun x => ‖e x‖ ^ 2) + 2 * δ ^ 2 := by
      have hc : (Finset.univ.filter fun x : Λ => x.1 ∈ Q).card = Q.card := by
        refine Finset.card_bij (fun x _ => x.1) (fun x hx => (Finset.mem_filter.1 hx).2)
          (fun x _ y _ h => Subtype.ext h) fun y hy => ?_
        exact ⟨⟨y, hQΛ hy⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩, rfl⟩
      have h2 : ∑ x ∈ Finset.univ.filter (fun x : Λ => x.1 ∈ Q), ‖v x - vs‖ ^ 2 ≤
          2 * ∑ x ∈ Finset.univ.filter (fun x : Λ => x.1 ∈ Q), ‖e x‖ ^ 2 + 2 * δ ^ 2 * Q.card := by
        refine (Finset.sum_le_sum (g := fun x => 2 * ‖e x‖ ^ 2 + 2 * δ ^ 2) fun x _ => ?_).trans_eq ?_
        · have h3 := pow_le_pow_left₀ (norm_nonneg _) (hv x) 2
          nlinarith [sq_nonneg (‖e x‖ - δ)]
        · rw [Finset.sum_add_distrib, Finset.sum_const, hc, nsmul_eq_mul, ← Finset.mul_sum, mul_comm (Q.card : ℝ)]
      unfold boxMean
      rw [div_le_iff₀ hcard]
      refine h2.trans_eq ?_
      field_simp
    have h4 := he Q hQ
    have h5 : a ^ 2 ≤ (κ / 20) ^ 2 := pow_le_pow_left₀ ha0 ha 2
    have h6 : δ ^ 2 ≤ (κ / 20) ^ 2 := pow_le_pow_left₀ hδ0 hδ 2
    nlinarith [sq_nonneg κ]
  have h7 := QD.Lib.GridTerm.norm_diagonal_mul_cellAverage_le 𝒢 (fun x => v x - vs) (r := κ / 10) (by positivity) hbm
  have hden : τ * κ ≤ ‖Δ + τ * vs‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [Complex.add_re, Complex.re_ofReal_mul]
    exact (mul_le_mul_of_nonneg_left hvs hτ.le).trans (le_add_of_nonneg_left hΔ)
  have hc : ‖(τ : ℂ) / (Δ + τ * vs)‖ ≤ 1 / κ := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hτ.le, div_le_div_iff₀ ((mul_pos hτ hκ).trans_le hden) hκ,
      one_mul]
    exact hden
  rw [transformT, add_sub_cancel_left, norm_smul]
  refine (mul_le_mul hc h7 (norm_nonneg _) (by positivity)).trans_eq ?_
  field_simp

lemma norm_alpha_le {τ κ : ℝ} {Δ vs : ℂ} (hτ : 0 < τ) (hκ : 0 < κ) (hΔ : 0 ≤ Δ.re) (hvs : κ ≤ vs.re)
    (hvs1 : ‖vs‖ ≤ 1) : ‖(τ : ℂ) / (Δ + τ * vs)‖ + ‖alphaTau τ Δ vs‖ ≤ 1 + 2 / κ := by
  have hden : τ * κ ≤ ‖Δ + τ * vs‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [Complex.add_re, Complex.re_ofReal_mul]
    exact (mul_le_mul_of_nonneg_left hvs hτ.le).trans (le_add_of_nonneg_left hΔ)
  have hne : Δ + τ * vs ≠ 0 := norm_pos_iff.1 ((mul_pos hτ hκ).trans_le hden)
  have hc : ‖(τ : ℂ) / (Δ + τ * vs)‖ ≤ 1 / κ := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hτ.le, div_le_div_iff₀ ((mul_pos hτ hκ).trans_le hden) hκ,
      one_mul]
    exact hden
  have e : alphaTau τ Δ vs = 1 - (τ : ℂ) / (Δ + τ * vs) * vs := by
    rw [alphaTau]
    field_simp
    ring
  have h1 : ‖alphaTau τ Δ vs‖ ≤ 1 + 1 / κ := by
    rw [e]
    refine (norm_sub_le _ _).trans (add_le_add (by rw [norm_one]) ?_)
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hvs1).trans hc
  refine (add_le_add hc h1).trans_eq ?_
  ring

lemma norm_one_sub_cplx_le {S : Matrix Λ Λ ℝ} (hS : ‖cplx S‖ ≤ 1) : ‖(1 : Matrix Λ Λ ℂ) - cplx S‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  have h1 : ‖(1 : Matrix Λ Λ ℂ)‖ ≤ 1 := by
    rw [Matrix.cstar_norm_def, map_one]
    exact ContinuousLinearMap.norm_id_le
  linarith

/-- At the opposite boundary the transfer factor of the walk itself has an inverse of norm at most `1`. -/
lemma reference_inverse {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {E s : ℝ} (hE : E ^ 2 ≤ 4)
    (hs0 : 0 ≤ s) (hs1 : s < 1) :
    ∃ Bi : Matrix Λ Λ ℂ, Bi * (1 + ((1 - s : ℝ) : ℂ) • (walkKernel (walkMatrix c Λ) s (mscBoundary E)
      (conj (mscBoundary E)) * (1 - cplx (walkMatrix c Λ)))) = 1 ∧ ‖Bi‖ ≤ 1 := by
  obtain ⟨-, -, -, hS, -⟩ := QD.Lib.Walk.walkMatrix_facts (cf := c) (Λ := Λ) hc hdeg
  set S := cplx (walkMatrix c Λ) with hSdef
  set τ : ℝ := 1 - s with hτ
  have hτ0 : 0 < τ := by
    rw [hτ]
    linarith
  have hl : walkLambda (mscBoundary E) (conj (mscBoundary E)) = 1 := by
    rw [walkLambda, Complex.mul_conj, Complex.normSq_eq_norm_sq, QD.Lib.BranchRegularity.norm_mscBoundary hE]
    simp
  have hsS : ‖(s : ℂ) • S‖ < 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs0]
    exact (mul_le_of_le_one_right hs0 hS).trans_lt hs1
  have hK : walkKernel (walkMatrix c Λ) s (mscBoundary E) (conj (mscBoundary E)) = (1 - (s : ℂ) • S)⁻¹ := by
    rw [walkKernel, hl, one_smul]
  have hu1 : IsUnit (1 - (s : ℂ) • S) := isUnit_one_sub_of_norm_lt_one hsS
  have hn : ‖((1 + τ : ℝ) : ℂ)‖ = 1 + τ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  obtain ⟨hu2, hinv⟩ := QD.Lib.Walk.isUnit_and_norm_inv_le (a := ((1 + τ : ℝ) : ℂ)) hS (by rw [hn]; linarith)
  rw [hn, add_sub_cancel_left] at hinv
  set D := ((1 + τ : ℝ) : ℂ) • (1 : Matrix Λ Λ ℂ) - S with hD
  set K := (1 - (s : ℂ) • S)⁻¹ with hKdef
  have hKK : (1 - (s : ℂ) • S) * K = 1 := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hu1)
  have hDD : D⁻¹ * D = 1 := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hu2)
  have hst : (s : ℂ) = 1 - (τ : ℂ) := by
    rw [hτ]
    push_cast
    ring
  have hcomm : K * (1 - S) = (1 - S) * K := by
    have h1 : Commute (1 - (s : ℂ) • S) (1 - S) :=
      (Commute.one_left _).sub_left (((Commute.one_right S).sub_right (Commute.refl S)).smul_left _)
    have h2 : K * (1 - S) * (1 - (s : ℂ) • S) = 1 - S := by
      rw [Matrix.mul_assoc, ← h1.eq, ← Matrix.mul_assoc, show K * (1 - (s : ℂ) • S) = 1 from
        nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hu1), Matrix.one_mul]
    calc K * (1 - S) = K * (1 - S) * ((1 - (s : ℂ) • S) * K) := by rw [hKK, Matrix.mul_one]
      _ = (1 - S) * K := by rw [← Matrix.mul_assoc, h2]
  set F := 1 + (τ : ℂ) • (K * (1 - S)) with hF
  have h3 : (1 - (s : ℂ) • S) * F = D := by
    rw [hF, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc, hKK, Matrix.one_mul, hD, hst]
    push_cast
    module
  have h4 : D⁻¹ * (1 - (s : ℂ) • S) * F = 1 := by rw [Matrix.mul_assoc, h3, hDD]
  refine ⟨D⁻¹ * (1 - (s : ℂ) • S), by rw [hK]; exact h4, ?_⟩
  have h5 : D⁻¹ * (1 - (s : ℂ) • S) = (s : ℂ) • 1 + ((τ : ℂ) ^ 2) • D⁻¹ := by
    have e : 1 - (s : ℂ) • S = (s : ℂ) • D + ((τ : ℂ) ^ 2) • 1 := by
      rw [hD, hst]
      push_cast
      module
    rw [e, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, hDD, Matrix.mul_one]
  rw [h5]
  refine (norm_add_le _ _).trans ?_
  have h6 : ‖(s : ℂ) • (1 : Matrix Λ Λ ℂ)‖ ≤ s := by
    have h1 : ‖(1 : Matrix Λ Λ ℂ)‖ ≤ 1 := by
      rw [Matrix.cstar_norm_def, map_one]
      exact ContinuousLinearMap.norm_id_le
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs0]
    exact mul_le_of_le_one_right hs0 h1
  have h7 : ‖((τ : ℂ) ^ 2) • D⁻¹‖ ≤ τ := by
    rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hτ0.le]
    refine (mul_le_mul_of_nonneg_left hinv (sq_nonneg _)).trans_eq ?_
    field_simp
  refine (add_le_add h6 h7).trans_eq ?_
  rw [hτ]
  ring

/-! ### The facts carried by one parameter -/

/-- What the event provides at one parameter `z` near the energy `E`. -/
structure Near (S : Matrix Λ Λ ℝ) (J E : ℝ) (n : ℕ) (N₀ γ₄ κ : ℝ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (z : ℂ) :
    Prop where
  branch : M4.IsStabilityBranch H S (timeOf J) z (gsel S J z H)
  field : ∀ x, ‖gsel S J z H x - gsel S J E H x‖ ≤ J ^ (-7 : ℝ)
  res : ‖shiftedResolvent H S (timeOf J) z (gsel S J z H) - shiftedResolvent H S (timeOf J) E (gsel S J E H)‖ ≤
    J ^ (-5 : ℝ)
  value : ‖mOf z - mscBoundary E‖ ≤ J ^ (-10 : ℝ) / κ
  lower : κ ≤ (mOf z).im
  upper : ‖mOf z‖ ≤ 1
  height : 0 ≤ z.im
  tails : BlockTailsAtMost (J ^ (1 + γ₄ / 4)) ((n : ℝ) ^ (-N₀)) (shiftedResolvent H S (timeOf J) z (gsel S J z H))
  repeated : ‖twoRes (shiftedResolvent H S (timeOf J) z (gsel S J z H)) (shiftedResolvent H S (timeOf J) z (gsel S J z H)) -
      twoRes (shiftedResolvent H S (timeOf J) E (gsel S J E H)) (shiftedResolvent H S (timeOf J) E (gsel S J E H))‖ ≤
    J ^ (-5 : ℝ)
  unit : IsUnit (1 - (tauOf J : ℂ) • (twoRes (shiftedResolvent H S (timeOf J) z (gsel S J z H))
    (shiftedResolvent H S (timeOf J) z (gsel S J z H)) * cplx S))

/-- What the event provides at the energy `E`, with the sizes of the lengths. -/
structure Base (S : Matrix Λ Λ ℝ) (cf : Cond) (𝒢 : Finpartition Λ) (J E A a : ℝ) (n : ℕ) (p : M9.Params) (Cpr : ℝ)
    (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop extends Walk S cf J where
  side : IsCubeOfSide Λ n
  many : J ^ (90 : ℝ) ≤ n
  orbital : 0 < M
  orbital_le : (M : ℝ) ≤ J
  hermitian : H.IsHermitian
  energy : |E| ≤ A
  nonneg_A : 0 ≤ A
  bulk : A < 2
  small : J ^ (-5 : ℝ) ≤ kappa A ^ 2 / 40
  nu : 0 < p.ν₀ ∧ p.ν₀ ≤ 1
  order : 0 ≤ p.q₀
  Cpr_nonneg : 0 ≤ Cpr
  rms : ∀ Q ∈ 𝒢.parts, rmsDeviation Q (gsel S J E H) (mscBoundary E) ≤ a
  rms_le : a ≤ kappa A / 20
  rms_nonneg : 0 ≤ a
  crude : CrudeBoundsCore Cpr p.q₀ J (J ^ (p.ν₀ / 2)) H (shiftedResolvent H S (timeOf J) E (gsel S J E H))
  unit_plus : IsUnit (1 + (tauOf J : ℂ) • (twoRes (shiftedResolvent H S (timeOf J) E (gsel S J E H))
    (shiftedResolvent H S (timeOf J) E (gsel S J E H))ᴴ * (1 - cplx S)))
  plus : tauOf J * ‖twoRes (shiftedResolvent H S (timeOf J) E (gsel S J E H))
    (shiftedResolvent H S (timeOf J) E (gsel S J E H))ᴴ -
      walkKernel S (timeOf J) (mscBoundary E) (conj (mscBoundary E))‖ ≤ 1 / 4
  same : tauOf J * ‖twoRes (shiftedResolvent H S (timeOf J) E (gsel S J E H))
    (shiftedResolvent H S (timeOf J) E (gsel S J E H)) - walkKernel S (timeOf J) (mscBoundary E) (mscBoundary E)‖ ≤
      (M : ℝ) ^ (-Numbers.sameSignExp)
  same_small : (M : ℝ) ^ (-Numbers.sameSignExp) ≤ 1 ∧ (M : ℝ) ^ (-Numbers.sameSignExp) * (16 / (4 - A ^ 2)) ≤ 1 / 2

variable {S : Matrix Λ Λ ℝ} {cf : Cond} {𝒢 : Finpartition Λ} {J E A a Cpr : ℝ} {n : ℕ} {p : M9.Params} {N₀ : ℝ}
  {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}

lemma Base.sizes (h : Base S cf 𝒢 J E A a n p Cpr H) :
    0 < J ∧ J ^ (-5 : ℝ) ≤ 1 / 640 ∧ 2 ≤ J ∧ J ≤ n ∧ 0 < tauOf J ∧ tauOf J ≤ 1 ∧ 1 - timeOf J = tauOf J := by
  have hJ1 := h.large
  have hJ0 : 0 < J := lt_of_lt_of_le one_pos hJ1
  obtain ⟨hk, hk4, -⟩ := kappa_facts h.nonneg_A h.bulk
  have h5 : J ^ (-5 : ℝ) ≤ 1 / 640 := by
    have h1 := pow_le_pow_left₀ hk.le hk4 2
    linarith [h.small]
  have hJ2 : 2 ≤ J := by
    by_contra hc
    have h1 : (2 : ℝ) ^ (-5 : ℝ) ≤ J ^ (-5 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hJ0 (not_le.1 hc).le (by norm_num)
    have h2 : (2 : ℝ) ^ (-5 : ℝ) = 1 / 32 := by
      rw [Real.rpow_neg two_pos.le, show (5 : ℝ) = (5 : ℕ) by norm_num, Real.rpow_natCast]
      norm_num
    exact absurd (h2.symm.le.trans (h1.trans h5)) (by norm_num)
  have hJn : J ≤ n := by
    refine le_trans ?_ h.many
    have h1 := Real.rpow_le_rpow_of_exponent_le hJ1 (show (1 : ℝ) ≤ 90 by norm_num)
    rwa [Real.rpow_one] at h1
  exact ⟨hJ0, h5, hJ2, hJn, Real.rpow_pos_of_pos hJ0 _, Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num),
    sub_sub_cancel 1 _⟩

lemma Base.im_field (h : Base S cf 𝒢 J E A a n p Cpr H) (hb : M4.IsStabilityBranch H S (timeOf J) E (gsel S J E H))
    (x : Λ) : (J ^ (p.ν₀ / 2))⁻¹ ≤ (gsel S J E H x).im := by
  have hp := positive_of_stability hb
  have hM : 1 ≤ M := h.orbital
  exact (QD.Lib.SiteFacts.im_g_bounds hM (R := J ^ (p.ν₀ / 2)) (fun x => hp.2.1.2 x) h.crude.2.1 x).1

lemma Base.radius (h : Base S cf 𝒢 J E A a n p Cpr H) : 0 < J ^ (p.ν₀ / 2) ∧ J ^ (p.ν₀ / 2) ≤ J := by
  refine ⟨Real.rpow_pos_of_pos h.sizes.1 _, ?_⟩
  have h1 := Real.rpow_le_rpow_of_exponent_le h.large (show p.ν₀ / 2 ≤ 1 by linarith [h.nu.2])
  rwa [Real.rpow_one] at h1

lemma Base.norm_res (h : Base S cf 𝒢 J E A a n p Cpr H) :
    ‖shiftedResolvent H S (timeOf J) E (gsel S J E H)‖ ≤ (n : ℝ) ^ 4 := by
  have hJn := h.sizes.2.2.2.1
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  obtain ⟨hR0, hR⟩ := h.radius
  have hcard : Fintype.card Λ = n ^ 3 := QD.Lib.SiteFacts.card_of_isCubeOfSide h.side
  refine QD.Lib.BlockSchur.norm_le_of_block_le _ (fun _ _ => (n : ℝ)) ((n : ℝ) ^ 4) (pow_nonneg hn0 _)
    (fun _ _ => hn0) (fun _ _ => rfl) (fun _ => ?_) fun x y => ?_
  · rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, Nat.cast_pow, ← pow_succ]
  · rw [← matOpNorm_eq_norm]
    refine (h.crude.2.2 x y).trans ?_
    have hp := QD.Lib.ProfileBounds.profile_le_one h.Cpr_nonneg h.order h.sizes.1.le x.1 y.1
    exact (mul_le_of_le_one_right hR0.le hp).trans (hR.trans hJn)

lemma Base.n_pow (h : Base S cf 𝒢 J E A a n p Cpr H) : (n : ℝ) ≤ (n : ℝ) ^ (7 : ℝ) ∧
    (n : ℝ) ^ 4 + 1 ≤ (n : ℝ) ^ (7 : ℝ) ∧ 2 * J ≤ (n : ℝ) ^ (7 : ℝ) := by
  have h2 := h.sizes.2.2.1
  have hJn := h.sizes.2.2.2.1
  have hn : (2 : ℝ) ≤ n := h2.trans hJn
  have h7 : (n : ℝ) ^ (7 : ℝ) = (n : ℝ) ^ 7 := by
    rw [show (7 : ℝ) = (7 : ℕ) by norm_num, Real.rpow_natCast]
  have hn4 : (1 : ℝ) ≤ (n : ℝ) ^ 4 := one_le_pow₀ (by linarith)
  have hn3 : (8 : ℝ) ≤ (n : ℝ) ^ 3 := le_trans (by norm_num) (pow_le_pow_left₀ two_pos.le hn 3)
  have e : (n : ℝ) ^ 7 = (n : ℝ) ^ 4 * (n : ℝ) ^ 3 := by ring
  have h47 : (n : ℝ) ^ 4 + 1 ≤ (n : ℝ) ^ 7 := by nlinarith
  have hn14 : (n : ℝ) ≤ (n : ℝ) ^ 4 := by
    have := pow_le_pow_right₀ (show (1 : ℝ) ≤ n by linarith) (show 1 ≤ 4 by norm_num)
    rwa [pow_one] at this
  rw [h7]
  refine ⟨by linarith, h47, ?_⟩
  have h2n : 2 * (n : ℝ) ≤ (n : ℝ) ^ 7 := by
    rw [e, mul_comm 2]
    exact mul_le_mul hn14 (le_trans (by norm_num) hn3) two_pos.le (by positivity)
  linarith

/-- The trace field at a nearby parameter has a positive imaginary part, bounded below. -/
lemma Base.im_near (h : Base S cf 𝒢 J E A a n p Cpr H) (hE : Near S J E n N₀ p.γ₄ (kappa A) H E) {z : ℂ}
    (hz : Near S J E n N₀ p.γ₄ (kappa A) H z) (x : Λ) :
    0 < (gsel S J z H x).im ∧ ((gsel S J z H x).im)⁻¹ ≤ (n : ℝ) ^ (7 : ℝ) := by
  obtain ⟨hJ0, h5, hJ2, -⟩ := h.sizes
  have h1 := h.im_field hE.branch x
  have h2 : J⁻¹ ≤ (J ^ (p.ν₀ / 2))⁻¹ := inv_anti₀ h.radius.1 h.radius.2
  have h3 : J ^ (-7 : ℝ) ≤ J⁻¹ / 2 := by
    have e : J ^ (-7 : ℝ) = J⁻¹ * J ^ (-6 : ℝ) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hJ0]
      norm_num
    have h4 : J ^ (-6 : ℝ) ≤ J ^ (-5 : ℝ) := Real.rpow_le_rpow_of_exponent_le h.large (by norm_num)
    rw [e, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hJ0.le)
  have h6 : J⁻¹ / 2 ≤ (gsel S J z H x).im := by
    have h7 := (Complex.abs_im_le_norm (gsel S J z H x - gsel S J E H x)).trans (hz.field x)
    rw [Complex.sub_im] at h7
    have h8 := (abs_le.1 h7).1
    linarith
  have hpos : 0 < J⁻¹ / 2 := div_pos (inv_pos.2 hJ0) two_pos
  refine ⟨hpos.trans_le h6, (inv_anti₀ hpos h6).trans ?_⟩
  rw [inv_div, div_inv_eq_mul]
  exact h.n_pow.2.2

/-- The transform of a pair of nearby parameters is close to the identity. -/
lemma Base.norm_T (h : Base S cf 𝒢 J E A a n p Cpr H) {z z' : ℂ} (hz : Near S J E n N₀ p.γ₄ (kappa A) H z)
    (hz' : Near S J E n N₀ p.γ₄ (kappa A) H z') :
    ‖Tmat (cellAverage 𝒢) J z z' (gsel S J z H) (gsel S J z' H) - 1‖ ≤ 1 / 10 ∧
      ‖(tauOf J : ℂ) / (specGap z (conj z') + tauOf J * vStarPair (mOf z) (conj (mOf z')))‖ +
        ‖alphaTau (tauOf J) (specGap z (conj z')) (vStarPair (mOf z) (conj (mOf z')))‖ ≤ 1 + 2 / kappa A := by
  obtain ⟨hJ0, h5, -, -, hτ, -, hs⟩ := h.sizes
  obtain ⟨hk, hk4, -⟩ := kappa_facts h.nonneg_A h.bulk
  set κ := kappa A with hκ
  set δ : ℝ := J ^ (-7 : ℝ) + J ^ (-10 : ℝ) / κ with hδ
  have hδ0 : 0 ≤ δ := add_nonneg (Real.rpow_nonneg hJ0.le _) (div_nonneg (Real.rpow_nonneg hJ0.le _) hk.le)
  have hδk : δ ≤ κ / 20 := by
    have h1 : J ^ (-7 : ℝ) ≤ J ^ (-5 : ℝ) := Real.rpow_le_rpow_of_exponent_le h.large (by norm_num)
    have h2 : J ^ (-10 : ℝ) ≤ J ^ (-5 : ℝ) := Real.rpow_le_rpow_of_exponent_le h.large (by norm_num)
    have h3 : J ^ (-10 : ℝ) / κ ≤ (κ ^ 2 / 40) / κ := by
      gcongr
      exact h2.trans h.small
    have h4 : (κ ^ 2 / 40) / κ = κ / 40 := by field_simp
    have h6 : κ ^ 2 / 40 ≤ κ / 40 := by nlinarith
    linarith [h.small]
  have hΔ : 0 ≤ (specGap z (conj z')).re := by
    have e : (specGap z (conj z')).re = (z.im + z'.im) / 2 := by
      simp [specGap, Complex.div_re, Complex.normSq_apply]
      ring
    rw [e]
    exact div_nonneg (add_nonneg hz.height hz'.height) two_pos.le
  have hvs : κ ≤ (vStarPair (mOf z) (conj (mOf z'))).re := by
    have e : (vStarPair (mOf z) (conj (mOf z'))).re = ((mOf z).im + (mOf z').im) / 2 := by
      simp [vStarPair, Complex.div_re, Complex.normSq_apply]
      ring
    rw [e]
    linarith [hz.lower, hz'.lower]
  have h2i : ‖(2 * Complex.I : ℂ)‖ = 2 := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_two]
  have hvs1 : ‖vStarPair (mOf z) (conj (mOf z'))‖ ≤ 1 := by
    rw [vStarPair, norm_div, h2i, div_le_one two_pos]
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_conj]
    linarith [hz.upper, hz'.upper]
  refine ⟨?_, norm_alpha_le hτ hk hΔ hvs hvs1⟩
  have hfield : ∀ {w : ℂ}, Near S J E n N₀ p.γ₄ κ H w → ∀ x,
      ‖gsel S J w H x - mOf w‖ ≤ ‖gsel S J E H x - mscBoundary E‖ + δ := by
    intro w hw x
    have e : gsel S J w H x - mOf w = (gsel S J E H x - mscBoundary E) +
        ((gsel S J w H x - gsel S J E H x) - (mOf w - mscBoundary E)) := by ring
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sub_le _ _).trans (add_le_add (hw.field x) hw.value)))
  rw [Tmat, pairT, hs]
  refine norm_transform_sub_one_le 𝒢 (e := fun x => gsel S J E H x - mscBoundary E) hτ hk hΔ hvs h.rms_le
    h.rms_nonneg hδk hδ0 (fun x => ?_) fun Q hQ => ?_
  · have e : traceGap (gsel S J z H) (fun y => conj (gsel S J z' H y)) x - vStarPair (mOf z) (conj (mOf z')) =
        ((gsel S J z H x - mOf z) - conj (gsel S J z' H x - mOf z')) / (2 * Complex.I) := by
      rw [traceGap, vStarPair, map_sub]
      ring
    rw [e, norm_div, h2i, div_le_iff₀ two_pos]
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_conj]
    linarith [hfield hz x, hfield hz' x]
  · have h1 := h.rms Q hQ
    rw [rmsDeviation] at h1
    exact (Real.sqrt_le_left h.rms_nonneg).1 h1

/-- The inverse of the transfer factor at the energy. -/
lemma Base.inv_plus (h : Base S cf 𝒢 J E A a n p Cpr H) :
    ‖(1 + (tauOf J : ℂ) • (Xmat S J H E E (gsel S J E H) (gsel S J E H) * (1 - cplx S)))⁻¹‖ ≤ 2 ∧
      ‖(tauOf J : ℂ) • Xmat S J H E E (gsel S J E H) (gsel S J E H)‖ ≤ 5 / 4 := by
  obtain ⟨hJ0, -, -, -, hτ, -, hs⟩ := h.sizes
  have hE4 : E ^ 2 ≤ 4 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) h.energy 2
    rw [sq_abs] at h1
    nlinarith [h.bulk, h.nonneg_A]
  have hc : ∀ x j, 0 ≤ cf x j := h.toWalk.nonneg
  obtain ⟨-, -, -, hS, -⟩ := QD.Lib.Walk.walkMatrix_facts (cf := cf) (Λ := Λ) hc h.degree
  rw [← h.walk] at hS
  have hs0 := h.toWalk.time.1
  have hs1 := h.toWalk.time.2
  obtain ⟨Bi, hBi, hBin⟩ := reference_inverse (Λ := Λ) hc h.degree hE4 hs0 hs1
  have hKn := QD.Lib.RealFactors.norm_kernel_opp (Λ := Λ) hc h.degree hE4 hs0 hs1
  rw [hs] at hBi hKn
  rw [← h.walk] at hBi hKn
  have hτn : ‖(tauOf J : ℂ)‖ = tauOf J := by rw [Complex.norm_real, Real.norm_of_nonneg hτ.le]
  have hp := h.plus
  have hu := h.unit_plus
  unfold Xmat
  set X := twoRes (shiftedResolvent H S (timeOf J) E (gsel S J E H))
    (shiftedResolvent H S (timeOf J) E (gsel S J E H))ᴴ with hX
  set K := walkKernel S (timeOf J) (mscBoundary E) (conj (mscBoundary E)) with hK
  constructor
  · have he : ‖(1 + (tauOf J : ℂ) • (K * (1 - cplx S))) - (1 + (tauOf J : ℂ) • (X * (1 - cplx S)))‖ ≤ 1 / 2 := by
      have e : (1 + (tauOf J : ℂ) • (K * (1 - cplx S))) - (1 + (tauOf J : ℂ) • (X * (1 - cplx S))) =
          -((tauOf J : ℂ) • ((X - K) * (1 - cplx S))) := by
        rw [Matrix.sub_mul, smul_sub]
        abel
      rw [e, norm_neg, norm_smul, hτn]
      refine (mul_le_mul_of_nonneg_left (norm_mul_le _ _) hτ.le).trans ?_
      rw [← mul_assoc]
      refine (mul_le_mul hp (norm_one_sub_cplx_le hS) (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)
    refine (QD.Lib.RealFactors.norm_inv_le_of_near (b := 1) hu hBi hBin he (by norm_num)).trans_eq (by norm_num)
  · have e : (tauOf J : ℂ) • X = (tauOf J : ℂ) • K + (tauOf J : ℂ) • (X - K) := by
      rw [smul_sub]
      abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, hτn]
    have h1 := mul_le_mul_of_nonneg_left hKn hτ.le
    rw [mul_inv_cancel₀ hτ.ne'] at h1
    linarith

/-- The transfer factor bounds of a pair of nearby parameters. -/
lemma Base.transferBounds (h : Base S cf 𝒢 J E A a n p Cpr H) {z z' : ℂ} (hz : Near S J E n N₀ p.γ₄ (kappa A) H z)
    (hz' : Near S J E n N₀ p.γ₄ (kappa A) H z')
    (hX : ‖Xmat S J H z z' (gsel S J z H) (gsel S J z' H) - Xmat S J H E E (gsel S J E H) (gsel S J E H)‖ ≤
      J ^ (-5 : ℝ))
    (hu : IsUnit (1 + (tauOf J : ℂ) • (Xmat S J H z z' (gsel S J z H) (gsel S J z' H) * (1 - cplx S)))) :
    TransferFactorBounds S (tauOf J) (Cfac A) (Tmat (cellAverage 𝒢) J z z' (gsel S J z H) (gsel S J z' H))
      (Xmat S J H z z' (gsel S J z H) (gsel S J z' H)) ∧
    ‖(tauOf J : ℂ) / (specGap z (conj z') + tauOf J * vStarPair (mOf z) (conj (mOf z')))‖ +
      ‖alphaTau (tauOf J) (specGap z (conj z')) (vStarPair (mOf z) (conj (mOf z')))‖ ≤ Cfac A := by
  obtain ⟨hJ0, h5, -, -, hτ, hτ1, -⟩ := h.sizes
  obtain ⟨hk, hk4, -, -, hc0, h4⟩ := kappa_facts h.nonneg_A h.bulk
  have hC : 4 + 2 / kappa A ≤ Cfac A := le_add_of_nonneg_right (div_nonneg (by norm_num) h4.le)
  have hC4 : 4 ≤ Cfac A := le_trans (le_add_of_nonneg_right (div_nonneg two_pos.le hk.le)) hC
  obtain ⟨hT, hα⟩ := h.norm_T hz hz'
  obtain ⟨hinv, hτX⟩ := h.inv_plus
  have hc : ∀ x j, 0 ≤ cf x j := h.toWalk.nonneg
  obtain ⟨-, -, -, hS, -⟩ := QD.Lib.Walk.walkMatrix_facts (cf := cf) (Λ := Λ) hc h.degree
  rw [← h.walk] at hS
  have hτn : ‖(tauOf J : ℂ)‖ = tauOf J := by rw [Complex.norm_real, Real.norm_of_nonneg hτ.le]
  set X := Xmat S J H z z' (gsel S J z H) (gsel S J z' H) with hXdef
  set X₀ := Xmat S J H E E (gsel S J E H) (gsel S J E H) with hX0
  have hτd : ‖(tauOf J : ℂ) • (X - X₀)‖ ≤ J ^ (-5 : ℝ) := by
    rw [norm_smul, hτn]
    exact (mul_le_of_le_one_left (norm_nonneg _) hτ1).trans hX
  refine ⟨⟨?_, ?_, hu, ?_⟩, hα.trans (le_trans (by linarith) hC)⟩
  · rw [matOpNorm_eq_norm]
    have h1 : ‖(1 : Matrix Λ Λ ℂ)‖ ≤ 1 := by
      rw [Matrix.cstar_norm_def, map_one]
      exact ContinuousLinearMap.norm_id_le
    have h2 := norm_le_norm_add_norm_sub' (Tmat (cellAverage 𝒢) J z z' (gsel S J z H) (gsel S J z' H)) 1
    linarith
  · rw [matOpNorm_eq_norm]
    have e : (tauOf J : ℂ) • X = (tauOf J : ℂ) • X₀ + (tauOf J : ℂ) • (X - X₀) := by
      rw [smul_sub]
      abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    linarith
  · rw [matOpNorm_eq_norm]
    have hu₀ : IsUnit (1 + (tauOf J : ℂ) • (X₀ * (1 - cplx S))) := h.unit_plus
    have hB : (1 + (tauOf J : ℂ) • (X₀ * (1 - cplx S)))⁻¹ * (1 + (tauOf J : ℂ) • (X₀ * (1 - cplx S))) = 1 :=
      nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hu₀)
    have he : ‖(1 + (tauOf J : ℂ) • (X₀ * (1 - cplx S))) - (1 + (tauOf J : ℂ) • (X * (1 - cplx S)))‖ ≤
        J ^ (-5 : ℝ) * 2 := by
      have e : (1 + (tauOf J : ℂ) • (X₀ * (1 - cplx S))) - (1 + (tauOf J : ℂ) • (X * (1 - cplx S))) =
          -(((tauOf J : ℂ) • (X - X₀)) * (1 - cplx S)) := by
        rw [Matrix.smul_mul, Matrix.sub_mul, smul_sub]
        abel
      rw [e, norm_neg]
      exact (norm_mul_le _ _).trans (mul_le_mul hτd (norm_one_sub_cplx_le hS) (norm_nonneg _)
        (Real.rpow_nonneg hJ0.le _))
    exact (QD.Lib.RealFactors.norm_inv_le_of_near (b := 2) hu hB hinv he (by linarith)).trans (le_trans (by norm_num) hC4)

/-- The factor bounds of the repeated matrix at a nearby parameter. -/
lemma Base.repeatedBounds (h : Base S cf 𝒢 J E A a n p Cpr H) (hE : Near S J E n N₀ p.γ₄ (kappa A) H E) {z : ℂ}
    (hz : Near S J E n N₀ p.γ₄ (kappa A) H z) :
    RepeatedFactorBounds S (tauOf J) (Cfac A)
      (twoRes (shiftedResolvent H S (timeOf J) z (gsel S J z H)) (shiftedResolvent H S (timeOf J) z (gsel S J z H))) := by
  obtain ⟨hJ0, h5, -, -, hτ, hτ1, hs⟩ := h.sizes
  obtain ⟨hk, hk4, hk2, -, hc0, h4⟩ := kappa_facts h.nonneg_A h.bulk
  set c0 : ℝ := 32 / (4 - A ^ 2) with hc0def
  have hc0pos : 0 ≤ c0 := div_nonneg (by norm_num) h4.le
  have hC : 2 * c0 + 4 ≤ Cfac A := by
    have e : 64 / (4 - A ^ 2) = 2 * c0 := by
      rw [hc0def]
      ring
    have h1 : 0 ≤ 2 / kappa A := div_nonneg two_pos.le hk.le
    rw [Cfac, e]
    linarith
  have hc : ∀ x j, 0 ≤ cf x j := h.toWalk.nonneg
  obtain ⟨-, -, -, hS, -⟩ := QD.Lib.Walk.walkMatrix_facts (cf := cf) (Λ := Λ) hc h.degree
  rw [← h.walk] at hS
  have hτn : ‖(tauOf J : ℂ)‖ = tauOf J := by rw [Complex.norm_real, Real.norm_of_nonneg hτ.le]
  set X := twoRes (shiftedResolvent H S (timeOf J) z (gsel S J z H)) (shiftedResolvent H S (timeOf J) z (gsel S J z H))
    with hXdef
  set X₀ := twoRes (shiftedResolvent H S (timeOf J) E (gsel S J E H))
    (shiftedResolvent H S (timeOf J) E (gsel S J E H)) with hX0
  have hu₀ : IsUnit (1 - (tauOf J : ℂ) • (X₀ * cplx S)) := hE.unit
  have hsame : (1 - timeOf J) * ‖X₀ - walkKernel (walkMatrix cf Λ) (timeOf J) (mscBoundary E) (mscBoundary E)‖ ≤
      (M : ℝ) ^ (-Numbers.sameSignExp) := by
    rw [hs, ← h.walk]
    exact h.same
  have hrb := QD.Lib.RealFactors.repeated_bounds (Λ := Λ) (c := cf) hc h.degree h.energy h.bulk h.toWalk.time.1
    h.toWalk.time.2 hsame (by rw [hs, ← h.walk]; exact hu₀) h.same_small.2
  rw [hs, ← h.walk] at hrb
  have hτd : ‖(tauOf J : ℂ) • (X - X₀)‖ ≤ J ^ (-5 : ℝ) := by
    rw [norm_smul, hτn]
    exact (mul_le_of_le_one_left (norm_nonneg _) hτ1).trans hz.repeated
  refine ⟨?_, hz.unit, ?_⟩
  · rw [matOpNorm_eq_norm]
    have e : (tauOf J : ℂ) • X = (tauOf J : ℂ) • X₀ + (tauOf J : ℂ) • (X - X₀) := by
      rw [smul_sub]
      abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have h8 : 8 / (4 - A ^ 2) ≤ c0 := by
      rw [hc0def]
      gcongr
      norm_num
    linarith [hrb.1, h.same_small.1]
  · rw [matOpNorm_eq_norm]
    have hB : (1 - (tauOf J : ℂ) • (X₀ * cplx S))⁻¹ * (1 - (tauOf J : ℂ) • (X₀ * cplx S)) = 1 :=
      nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hu₀)
    have he : ‖(1 - (tauOf J : ℂ) • (X₀ * cplx S)) - (1 - (tauOf J : ℂ) • (X * cplx S))‖ ≤ J ^ (-5 : ℝ) := by
      have e : (1 - (tauOf J : ℂ) • (X₀ * cplx S)) - (1 - (tauOf J : ℂ) • (X * cplx S)) =
          ((tauOf J : ℂ) • (X - X₀)) * cplx S := by
        rw [Matrix.smul_mul, Matrix.sub_mul, smul_sub]
        abel
      rw [e]
      refine (norm_mul_le _ _).trans ?_
      have h1 := mul_le_mul hτd hS (norm_nonneg _) (Real.rpow_nonneg hJ0.le _)
      rwa [mul_one] at h1
    have hbe : c0 * J ^ (-5 : ℝ) ≤ 1 / 2 := by
      have h1 := mul_le_mul_of_nonneg_left h.small hc0pos
      have h2 : c0 * (kappa A ^ 2 / 40) = 1 / 80 := by
        rw [hc0]
        field_simp
        ring
      linarith
    exact (QD.Lib.RealFactors.norm_inv_le_of_near (b := c0) hz.unit hB hrb.2 he hbe).trans (by linarith)

/-- **The hypothesis of Lemma 14.10 on the event.** -/
lemma Base.bnd (h : Base S cf 𝒢 J E A a n p Cpr H) (hE : Near S J E n N₀ p.γ₄ (kappa A) H E) {z z' : ℂ}
    (hz : Near S J E n N₀ p.γ₄ (kappa A) H z) (hz' : Near S J E n N₀ p.γ₄ (kappa A) H z')
    (hX : ∀ w w', (w = z ∨ w = z') → (w' = z ∨ w' = z') →
      ‖Xmat S J H w w' (gsel S J w H) (gsel S J w' H) - Xmat S J H E E (gsel S J E H) (gsel S J E H)‖ ≤ J ^ (-5 : ℝ) ∧
      IsUnit (1 + (tauOf J : ℂ) • (Xmat S J H w w' (gsel S J w H) (gsel S J w' H) * (1 - cplx S)))) :
    Bnd S (cellAverage 𝒢) J n (Cfac A) N₀ p.γ₄ H z z' (gsel S J z H) (gsel S J z' H) := by
  have hsingle : ∀ w, (w = z ∨ w = z') → Near S J E n N₀ p.γ₄ (kappa A) H w →
      Single S (cellAverage 𝒢) J n (Cfac A) N₀ p.γ₄ H w (gsel S J w H) := by
    intro w hw hn
    have hHn : matOpNorm H ≤ (n : ℝ) ^ (7 : ℝ) :=
      h.crude.1.trans (h.radius.2.trans (h.sizes.2.2.2.1.trans h.n_pow.1))
    have hG : matOpNorm (shiftedResolvent H S (timeOf J) w (gsel S J w H)) ≤ (n : ℝ) ^ (7 : ℝ) := by
      rw [matOpNorm_eq_norm]
      refine (norm_le_norm_add_norm_sub' _ (shiftedResolvent H S (timeOf J) E (gsel S J E H))).trans
        (le_trans (add_le_add h.norm_res (hn.res.trans ?_)) h.n_pow.2.1)
      exact h.sizes.2.1.trans (by norm_num)
    exact ⟨hn.branch, hHn, hG, fun x => h.im_near hE hn x,
      ⟨(h.transferBounds hn hn (hX w w hw hw).1 (hX w w hw hw).2).1, h.repeatedBounds hE hn⟩, hn.tails⟩
  have hp := h.transferBounds hz hz' (hX z z' (Or.inl rfl) (Or.inr rfl)).1 (hX z z' (Or.inl rfl) (Or.inr rfl)).2
  exact ⟨hsingle z (Or.inl rfl) hz, hsingle z' (Or.inr rfl) hz', hp.1, hp.2⟩

end QD.M9Realrelative
