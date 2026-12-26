module

public import QD.Proofs.PHomresp.PairBound

/-!
# Proposition 16.3: the commutators

"Commuting `Ψ̃_{r,i}` past `B_J` costs `C J^{101}` times its Lipschitz constant on the enlarged box (`QD.CommutatorClaim.Stmt`)."
On a cell `Q` of the partition, the real and imaginary parts of `ψᵢ = ∂ᵢΨ(·/r)` are Lipschitz on the enlarged box `Q⁺` with
constant `2^{10}P wt(x)/r` for every `x ∈ Q` (`lip_psiD`), so the commutator has cell average at most
`β wt(x)`, `β = C J^{101} 2^{10} P K/r` (`boxRms_comm_le`), and the commutator part is at most
`cn(p') √(36 β²(1 + 2r)³)` (`norm_commTerm_le`).
-/

@[expose] public section

namespace QD.PHomresp

open QD.Lib.ResponseWeight


variable {M : ℕ} {sol : UpperSolMap M} {E J : ℝ} {ω : Input M} {Λ : Finset Site}

/-- The enlarged box `Q⁺` of the commutator estimate. -/
noncomputable def boxPlus (J : ℝ) (qlo qhi : Site) : Finset Site :=
  box (fun i => qlo i - 10 * ⌈J ^ (101 : ℝ)⌉₊) (fun i => qhi i + 10 * ⌈J ^ (101 : ℝ)⌉₊)

lemma box_subset_boxPlus (J : ℝ) (qlo qhi : Site) : box qlo qhi ⊆ boxPlus J qlo qhi := fun x hx => by
  simp only [box, boxPlus, Finset.mem_Icc] at hx ⊢
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have := hx.1 i
    have : (0 : ℤ) ≤ 10 * ⌈J ^ (101 : ℝ)⌉₊ := by positivity
    linarith
  · have := hx.2 i
    have : (0 : ℤ) ≤ 10 * ⌈J ^ (101 : ℝ)⌉₊ := by positivity
    linarith

/-- The parts of a sampled derivative are Lipschitz near `x`. -/
lemma lip_psiD {P r : ℝ} {Ψ : EuclideanSpace ℝ (Fin 3) → ℂ} (hΨ : ContDiff ℝ 3 Ψ) (hD : DecayBound 3 P Ψ) (hr : 0 < r) (i : Fin 3)
    {x y z : Site} (hy : Site.norm (y - x) ≤ r) (hz : Site.norm (z - x) ≤ r) :
    |(psiD r Ψ i y).re - (psiD r Ψ i z).re| ≤ 2 ^ 10 * P * wt r x / r * Site.norm (y - z) ∧
      |(psiD r Ψ i y).im - (psiD r Ψ i z).im| ≤ 2 ^ 10 * P * wt r x / r * Site.norm (y - z) := by
  have h := norm_dd_sample_sub_le hΨ hD hr (n := 1) (by norm_num) ![Site.toE (coordVec i)] hz hy
  simp only [Fin.prod_univ_one, Matrix.cons_val_fin_one, toE_coordVec_norm, mul_one] at h
  have h' : ‖psiD r Ψ i y - psiD r Ψ i z‖ ≤ 2 ^ 10 * P * wt r x / r * Site.norm (y - z) := by
    unfold psiD
    refine h.trans (le_of_eq ?_)
    ring
  refine ⟨le_trans ?_ h', le_trans ?_ h'⟩
  · rw [← Complex.sub_re]
    exact Complex.abs_re_le_norm _
  · rw [← Complex.sub_im]
    exact Complex.abs_im_le_norm _

/-- The commutator estimate on a cell. -/
lemma boxRms_comm_le {P r Cc Kp : ℝ} {Ψ : EuclideanSpace ℝ (Fin 3) → ℂ} (hΨ : ContDiff ℝ 3 Ψ) (hD : DecayBound 3 P Ψ) (hr : 0 < r)
    (hCc : 0 ≤ Cc) (hJ : 0 ≤ J)
    (hcomm : ∀ (qlo qhi : Site), IsBoxWithSidesAtLeast (J ^ (150 : ℝ)) (box qlo qhi) →
      ∀ (Y : Site → ℝ) (K : ℝ), 0 ≤ K →
        (∀ x ∈ boxPlus J qlo qhi, ∀ y ∈ boxPlus J qlo qhi, |Y x - Y y| ≤ K * Site.norm (x - y)) →
      ∀ p : EdgeScalarField Site, boxRms (box qlo qhi) (comm sol E J ω Y p) ≤ Cc * J ^ (101 : ℝ) * K * boxRms (boxPlus J qlo qhi) p)
    {qlo qhi : Site} (hQ : IsBoxWithSidesAtLeast (J ^ (150 : ℝ)) (box qlo qhi))
    (hdiam : ∀ y ∈ boxPlus J qlo qhi, ∀ z ∈ boxPlus J qlo qhi, Site.norm (y - z) ≤ r)
    (Pf : EdgeScalarField Site) (hP : boxRms (boxPlus J qlo qhi) Pf ≤ Kp) (i : Fin 3) {x : Site} (hx : x ∈ box qlo qhi) :
    boxRms (box qlo qhi) (comm sol E J ω (fun y => (psiD r Ψ i y).re) Pf) ≤
        Cc * J ^ (101 : ℝ) * 2 ^ 10 * P * Kp / r * wt r x ∧
      boxRms (box qlo qhi) (comm sol E J ω (fun y => (psiD r Ψ i y).im) Pf) ≤
        Cc * J ^ (101 : ℝ) * 2 ^ 10 * P * Kp / r * wt r x := by
  have hx' := box_subset_boxPlus J qlo qhi hx
  have hP0 := decay_P_nonneg hD
  have hK0 : 0 ≤ 2 ^ 10 * P * wt r x / r := by
    have := (wt_pos hr x).le
    positivity
  have hc0 : 0 ≤ Cc * J ^ (101 : ℝ) := mul_nonneg hCc (Real.rpow_nonneg hJ _)
  have hlip := fun y (hy : y ∈ boxPlus J qlo qhi) z (hz : z ∈ boxPlus J qlo qhi) =>
    lip_psiD hΨ hD hr i (hdiam y hy x hx') (hdiam z hz x hx')
  have e : Cc * J ^ (101 : ℝ) * 2 ^ 10 * P * Kp / r * wt r x =
      Cc * J ^ (101 : ℝ) * (2 ^ 10 * P * wt r x / r) * Kp := by ring
  rw [e]
  constructor
  · exact (hcomm qlo qhi hQ _ _ hK0 (fun y hy z hz => (hlip y hy z hz).1) Pf).trans
      (mul_le_mul_of_nonneg_left hP (mul_nonneg hc0 hK0))
  · exact (hcomm qlo qhi hQ _ _ hK0 (fun y hy z hz => (hlip y hy z hz).2) Pf).trans
      (mul_le_mul_of_nonneg_left hP (mul_nonneg hc0 hK0))

lemma norm_commC_sq_le (ψ : Site → ℂ) (Pf : EdgeScalarField Site) (x : Site) (c : Option (Fin 3)) :
    ‖commC sol E J ω ψ Pf x c‖ ^ 2 ≤
      2 * (comm sol E J ω (fun y => (ψ y).re) Pf x c ^ 2 + comm sol E J ω (fun y => (ψ y).im) Pf x c ^ 2) := by
  have h : ‖commC sol E J ω ψ Pf x c‖ ^ 2 =
      comm sol E J ω (fun y => (ψ y).re) Pf x c ^ 2 + comm sol E J ω (fun y => (ψ y).im) Pf x c ^ 2 := by
    rw [commC, Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  rw [h]
  nlinarith [sq_nonneg (comm sol E J ω (fun y => (ψ y).re) Pf x c),
    sq_nonneg (comm sol E J ω (fun y => (ψ y).im) Pf x c)]

lemma norm_sum3_sq_le (z : Fin 3 → ℂ) : ‖∑ i, z i‖ ^ 2 ≤ 3 * ∑ i, ‖z i‖ ^ 2 := by
  have h1 : ‖∑ i, z i‖ ≤ ∑ i, |‖z i‖| := by
    simp only [abs_norm]
    exact norm_sum_le _ _
  have h2 := sq_sum_le fun i => ‖z i‖
  push_cast at h2
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

/-- **The commutator part.** -/
theorem norm_commTerm_le {P r Cc Kp : ℝ} {Ψ : EuclideanSpace ℝ (Fin 3) → ℂ} (hΨ : ContDiff ℝ 3 Ψ) (hD : DecayBound 3 P Ψ) (hr : 0 < r)
    (hCc : 0 ≤ Cc) (hJ : 0 ≤ J)
    (hcomm : ∀ (qlo qhi : Site), IsBoxWithSidesAtLeast (J ^ (150 : ℝ)) (box qlo qhi) →
      ∀ (Y : Site → ℝ) (K : ℝ), 0 ≤ K →
        (∀ x ∈ boxPlus J qlo qhi, ∀ y ∈ boxPlus J qlo qhi, |Y x - Y y| ≤ K * Site.norm (x - y)) →
      ∀ p : EdgeScalarField Site, boxRms (box qlo qhi) (comm sol E J ω Y p) ≤ Cc * J ^ (101 : ℝ) * K * boxRms (boxPlus J qlo qhi) p)
    (v w : Fin 3 → Input M → ℝ) (Pt : Finpartition Λ)
    (hPt : ∀ Q ∈ Pt.parts, ∃ qlo qhi : Site, Q = box qlo qhi ∧ IsBoxWithSidesAtLeast (J ^ (150 : ℝ)) (box qlo qhi) ∧
      (∀ y ∈ boxPlus J qlo qhi, ∀ z ∈ boxPlus J qlo qhi, Site.norm (y - z) ≤ r) ∧
      ∀ i, boxRms (boxPlus J qlo qhi) (liftField (ptOf v w i) ω) ≤ Kp)
    (p' : CField) :
    ‖commTerm Λ sol E J ω r Ψ v w p'‖ ≤
      cn Λ p' * √(36 * ((Cc * J ^ (101 : ℝ) * 2 ^ 10 * P * Kp / r) ^ 2 * (1 + 2 * r) ^ 3)) := by
  set β := Cc * J ^ (101 : ℝ) * 2 ^ 10 * P * Kp / r with hβ
  have hcell : ∀ i, (∑ x ∈ Λ, ∑ c, comm sol E J ω (fun y => (psiD r Ψ i y).re) (liftField (ptOf v w i) ω) x c ^ 2 ≤
      β ^ 2 * (1 + 2 * r) ^ 3) ∧
      ∑ x ∈ Λ, ∑ c, comm sol E J ω (fun y => (psiD r Ψ i y).im) (liftField (ptOf v w i) ω) x c ^ 2 ≤
      β ^ 2 * (1 + 2 * r) ^ 3 := fun i => by
    have hb : ∀ Q ∈ Pt.parts, ∀ x ∈ Q,
        boxRms Q (comm sol E J ω (fun y => (psiD r Ψ i y).re) (liftField (ptOf v w i) ω)) ≤ β * wt r x ∧
        boxRms Q (comm sol E J ω (fun y => (psiD r Ψ i y).im) (liftField (ptOf v w i) ω)) ≤ β * wt r x := by
      intro Q hQ x hx
      obtain ⟨qlo, qhi, rfl, hbox, hdiam, hK⟩ := hPt Q hQ
      exact boxRms_comm_le hΨ hD hr hCc hJ hcomm hbox hdiam _ (hK i) i hx
    exact ⟨sum_sq_le_of_wt hr Pt _ fun Q hQ x hx => (hb Q hQ x hx).1,
      sum_sq_le_of_wt hr Pt _ fun Q hQ x hx => (hb Q hQ x hx).2⟩
  refine (norm_pair_le p' _).trans (mul_le_mul_of_nonneg_left ?_ (cn_nonneg p'))
  rw [cn]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ x ∈ Λ, ∑ c, ‖∑ i, commC sol E J ω (psiD r Ψ i) (liftField (ptOf v w i) ω) x c‖ ^ 2
      ≤ ∑ x ∈ Λ, ∑ c, 3 * ∑ i, 2 * (comm sol E J ω (fun y => (psiD r Ψ i y).re) (liftField (ptOf v w i) ω) x c ^ 2 +
          comm sol E J ω (fun y => (psiD r Ψ i y).im) (liftField (ptOf v w i) ω) x c ^ 2) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun c _ => (norm_sum3_sq_le _).trans
          (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => norm_commC_sq_le _ _ x c) (by norm_num))
    _ = 6 * ∑ i, (∑ x ∈ Λ, ∑ c, comm sol E J ω (fun y => (psiD r Ψ i y).re) (liftField (ptOf v w i) ω) x c ^ 2 +
          ∑ x ∈ Λ, ∑ c, comm sol E J ω (fun y => (psiD r Ψ i y).im) (liftField (ptOf v w i) ω) x c ^ 2) := by
        set a : Fin 3 → Site → Option (Fin 3) → ℝ := fun i x c =>
          comm sol E J ω (fun y => (psiD r Ψ i y).re) (liftField (ptOf v w i) ω) x c ^ 2
        set b : Fin 3 → Site → Option (Fin 3) → ℝ := fun i x c =>
          comm sol E J ω (fun y => (psiD r Ψ i y).im) (liftField (ptOf v w i) ω) x c ^ 2
        calc ∑ x ∈ Λ, ∑ c, 3 * ∑ i, 2 * (a i x c + b i x c) = 6 * ∑ x ∈ Λ, ∑ c, ∑ i, (a i x c + b i x c) := by
              simp only [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun c _ => ?_
              refine Finset.sum_congr rfl fun i _ => ?_
              ring
          _ = 6 * ∑ x ∈ Λ, ∑ i, ∑ c, (a i x c + b i x c) := by
              congr 1
              exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
          _ = 6 * ∑ i, ∑ x ∈ Λ, ∑ c, (a i x c + b i x c) := by
              congr 1
              exact Finset.sum_comm
          _ = _ := by
              congr 1
              refine Finset.sum_congr rfl fun i _ => ?_
              simp only [Finset.sum_add_distrib]
              rfl
    _ ≤ 6 * ∑ _i : Fin 3, (β ^ 2 * (1 + 2 * r) ^ 3 + β ^ 2 * (1 + 2 * r) ^ 3) := by
        gcongr with i
        · exact (hcell i).1
        · exact (hcell i).2
    _ = 36 * (β ^ 2 * (1 + 2 * r) ^ 3) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end QD.PHomresp
