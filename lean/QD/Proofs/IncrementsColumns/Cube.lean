module

public import QD.Proofs.IncrementsColumns.Column
public import QD.Proofs.IncrementsColumns.Estimates
public import QD.Defs.M10.Coupling
public import QD.Lib.CutBlock
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Lemma 20.3: cubes, the cut of the resolvent and the annuli

The columns of the infinite resolvent are compared with those of a cube (Proposition 15.1), and the sites
far from `x₀` are summed over the annuli `K < |x - x₀| ≤ 2K`.
-/

@[expose] public section

open MeasureTheory Filter Topology UnboundedSpectral
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace ComplexConjugate ENNReal NNReal

namespace QD.IncrementsColumns

variable {M : ℕ}

/-- `‖B‖²_HS ≤ M ‖B‖²`, averaged over the orbitals. -/
lemma inv_mul_sum_sq_entries_le (B : Matrix (Fin M) (Fin M) ℂ) : (M : ℝ)⁻¹ * ∑ o, ∑ o', ‖B o o'‖ ^ 2 ≤ ‖B‖ ^ 2 := by
  rw [Finset.sum_comm]
  have key : ∀ o' : Fin M, ∑ o, ‖B o o'‖ ^ 2 ≤ ‖B‖ ^ 2 := fun o' => by
    have h := (Matrix.toEuclideanCLM (𝕜 := ℂ) B).le_opNorm (WithLp.toLp 2 (Pi.single o' 1))
    rw [Matrix.toEuclideanCLM_toLp, ← Matrix.cstar_norm_def, PiLp.toLp_single, PiLp.norm_single, norm_one, mul_one] at h
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    refine le_trans (le_of_eq ?_) h2
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun o _ => ?_
    change _ = ‖(B *ᵥ Pi.single o' 1) o‖ ^ 2
    rw [Matrix.mulVec_single_one]
    rfl
  have h1 := QD.Lib.SumPolarization.inv_card_mul_sum_le (sq_nonneg ‖B‖) key
  rwa [Fintype.card_fin] at h1

/-- A column of an operator, compared on the cube `Λ` with a column of a finite matrix. -/
lemma mass_le_of_column {h : Mat M} {A : Hil M →L[ℂ] Hil M} {w : ℂ} {x₀ : Site}
    (hA : ∀ x, siteBlock M A x x₀ = colBlock w x₀ x h) {Λ : Finset Site} (hx₀ : x₀ ∈ Λ)
    (V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {β : ℝ} (hβ : 0 ≤ β)
    (hV : ∀ ψ : Hil M, (∀ p : Site × Fin M, ψ p ≠ 0 → p.1 = x₀) →
      ‖A ψ - extendCubeVec (V *ᵥ restrictToCube Λ ψ)‖ ≤ β * ‖ψ‖) (x : Site) :
    (x ∉ Λ → mass w x₀ x h ≤ β ^ 2) ∧
      (∀ hx : x ∈ Λ, ∀ P : ℝ, ‖block V ⟨x, hx⟩ ⟨x₀, hx₀⟩‖ ≤ P → mass w x₀ x h ≤ 2 * P ^ 2 + 2 * β ^ 2) := by
  have h1 := QD.Lib.CutBlock.cut_block A V hx₀ hβ hV x
  rw [hA] at h1
  have h2 : mass w x₀ x h ≤ ‖colBlock w x₀ x h‖ ^ 2 := inv_mul_sum_sq_entries_le _
  refine ⟨fun hx => ?_, fun hx P hP => ?_⟩
  · rw [dite_eq_right hx, sub_zero] at h1
    exact h2.trans (pow_le_pow_left₀ (norm_nonneg _) h1 2)
  · rw [dite_eq_left hx] at h1
    have h3 : ‖colBlock w x₀ x h‖ ≤ P + β :=
      (norm_le_norm_add_norm_sub' _ (block V ⟨x, hx⟩ ⟨x₀, hx₀⟩)).trans (add_le_add hP h1)
    refine h2.trans ((pow_le_pow_left₀ (norm_nonneg _) h3 2).trans ?_)
    nlinarith only [sq_nonneg (P - β)]

/-- The event of Proposition 15.1 for the cube `Λ`. -/
def CutEvent (C c bn : ℝ) (n : ℕ) (Λ : Finset Site) (H : Mat M) (H1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  (∀ x y : Site, (x ∈ Λ ∨ y ∈ Λ) → matOpNorm (Matrix.of fun o o' => H (x, o) (y, o')) ≤ bn) ∧
    (∀ x y : Λ, matOpNorm (block H1 x y) ≤ bn) ∧
    ∀ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, IsBorelCalculus (hamOp H).closure Φ →
    ∀ (E η R : ℝ), 0 < η → η ≤ 1 → 0 ≤ R →
    ∀ ψ : Hil M, (∀ p : Site × Fin M, ψ p ≠ 0 → p.1 ∈ Λ ∧ ∀ y : Site, y ∉ Λ → R ≤ (supDist p.1 y : ℝ)) →
      let z : ℂ := (E : ℂ) + (η : ℂ) * Complex.I
      let G1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ := (H1 - z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹
      let bound : ℝ := C * (n : ℝ) ^ 4 * bn * η ^ (-2 : ℤ) * Real.exp (-(c * R * η / bn)) * ‖ψ‖
      ‖Φ (fun s => ((s : ℂ) - z)⁻¹) ψ - extendCubeVec (G1 *ᵥ restrictToCube Λ ψ)‖ ≤ bound ∧
      ‖ContinuousLinearMap.adjoint (Φ (fun s => ((s : ℂ) - z)⁻¹)) ψ -
          extendCubeVec (G1ᴴ *ᵥ restrictToCube Λ ψ)‖ ≤ bound

/-- On the event of Proposition 15.1 the columns at `w = E ± iη` are those of the cube up to the
error `β`. -/
lemma cut_column {C c bn : ℝ} (hC : 0 ≤ C) {n : ℕ} {Λ : Finset Site} {H : Mat M}
    {H1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hcut : CutEvent C c bn n Λ H H1) (g : QD.Lib.ResolventLimit.Good H)
    {x₀ : Site} (hx₀ : x₀ ∈ Λ) {E η R : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hR : 0 ≤ R)
    (hfar : ∀ y : Site, y ∉ Λ → R ≤ (supDist x₀ y : ℝ)) {w : ℂ}
    (hw : w = (E : ℂ) + (η : ℂ) * Complex.I ∨ w = conj ((E : ℂ) + (η : ℂ) * Complex.I)) :
    0 ≤ bn ∧
    let β : ℝ := C * (n : ℝ) ^ 4 * bn * η ^ (-2 : ℤ) * Real.exp (-(c * R * η / bn))
    let G1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
      (H1 - ((E : ℂ) + (η : ℂ) * Complex.I) • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹
    ∀ x : Site, (x ∉ Λ → mass w x₀ x H ≤ β ^ 2) ∧
      (∀ hx : x ∈ Λ, ∀ P : ℝ, ‖block G1 ⟨x, hx⟩ ⟨x₀, hx₀⟩‖ ≤ P → ‖block G1 ⟨x₀, hx₀⟩ ⟨x, hx⟩‖ ≤ P →
        mass w x₀ x H ≤ 2 * P ^ 2 + 2 * β ^ 2) := by
  have hbn : 0 ≤ bn := by
    have h := hcut.2.1 ⟨x₀, hx₀⟩ ⟨x₀, hx₀⟩
    exact (norm_nonneg _).trans ((Matrix.cstar_norm_def _).le.trans h)
  refine ⟨hbn, fun x => ?_⟩
  obtain ⟨Φ, hΦ⟩ := g.exists_calculus
  obtain ⟨z, hz⟩ : ∃ t : ℂ, t = (E : ℂ) + (η : ℂ) * Complex.I := ⟨_, rfl⟩
  have hzim : z.im ≠ 0 := by
    rw [hz]
    simpa using hη.ne'
  have hsupp : ∀ ψ : Hil M, (∀ p : Site × Fin M, ψ p ≠ 0 → p.1 = x₀) →
      ∀ p : Site × Fin M, ψ p ≠ 0 → p.1 ∈ Λ ∧ ∀ y : Site, y ∉ Λ → R ≤ (supDist p.1 y : ℝ) := by
    intro ψ hψ p hp
    rw [hψ p hp]
    exact ⟨hx₀, hfar⟩
  have hβ : 0 ≤ C * (n : ℝ) ^ 4 * bn * η ^ (-2 : ℤ) * Real.exp (-(c * R * η / bn)) := by
    have h2 : 0 ≤ η ^ (-2 : ℤ) := zpow_nonneg hη.le _
    positivity
  have hb := fun ψ hψ => hcut.2.2 Φ hΦ E η R hη hη1 hR ψ (hsupp ψ hψ)
  dsimp only at hb ⊢
  rw [← hz] at hw hb ⊢
  rcases hw with hw | hw
  · subst hw
    have hm := mass_le_of_column (h := H) (A := Φ fun s => ((s : ℂ) - w)⁻¹) (w := w)
      (fun y => siteBlock_calculus g hΦ hzim x₀ y) hx₀ (H1 - w • 1)⁻¹ hβ (fun ψ hψ => (hb ψ hψ).1) x
    exact ⟨hm.1, fun hx P h1 _ => hm.2 hx P h1⟩
  · subst hw
    have hm := mass_le_of_column (h := H) (A := ContinuousLinearMap.adjoint (Φ fun s => ((s : ℂ) - z)⁻¹))
      (w := conj z) (fun y => siteBlock_adjoint_calculus g hΦ hzim x₀ y) hx₀ ((H1 - z • 1)⁻¹)ᴴ hβ
      (fun ψ hψ => (hb ψ hψ).2) x
    refine ⟨hm.1, fun hx P _ h2 => hm.2 hx P ?_⟩
    have e : block ((H1 - z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹)ᴴ ⟨x, hx⟩ ⟨x₀, hx₀⟩ =
        (block (H1 - z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹ ⟨x₀, hx₀⟩ ⟨x, hx⟩)ᴴ := rfl
    rw [e, Matrix.l2_opNorm_conjTranspose]
    exact h2

/-! ### Balls of `ℤ³` -/

/-- The ball `{x : |x - x₀|_∞ ≤ K}`. -/
def ballS (x₀ : Site) (K : ℕ) : Finset Site :=
  box (x₀ - fun _ => (K : ℤ)) (x₀ + fun _ => (K : ℤ))

lemma mem_ballS {x₀ x : Site} {K : ℕ} : x ∈ ballS x₀ K ↔ supDist x x₀ ≤ K :=
  QD.Lib.Shells.mem_box_radius x x₀ K

lemma card_ballS (x₀ : Site) (K : ℕ) : (ballS x₀ K).card = (2 * K + 1) ^ 3 :=
  QD.Lib.Shells.card_box_radius x₀ K

lemma ballS_mono (x₀ : Site) {K L : ℕ} (h : K ≤ L) : ballS x₀ K ⊆ ballS x₀ L := fun _ hx =>
  mem_ballS.2 ((mem_ballS.1 hx).trans h)

lemma isCubeOfSide_ballS (x₀ : Site) (K : ℕ) : IsCubeOfSide (ballS x₀ K) (2 * K + 1) := by
  refine ⟨fun i => x₀ i - K - 1, ?_⟩
  unfold ballS cube
  congr 1
  · funext i
    simp only [Pi.sub_apply]
    omega
  · funext i
    simp only [Pi.add_apply]
    push_cast
    omega

lemma le_supDist_of_notMem_ballS {x₀ y : Site} {K : ℕ} (h : y ∉ ballS x₀ K) : K ≤ supDist x₀ y := by
  have h1 : ¬ supDist y x₀ ≤ K := fun c => h (mem_ballS.2 c)
  have h2 : supDist x₀ y = supDist y x₀ := by
    unfold supDist
    exact Finset.sup_congr rfl fun i _ => by omega
  omega

/-- The weight `(1 + |x - x₀|)^{2k}` on the ball of radius `K ≥ 1`. -/
lemma weight_le_of_mem_ballS {x₀ x : Site} {K L : ℕ} (k : ℕ) (hx : x ∈ ballS x₀ L) (hL : 1 + 2 * L ≤ 5 * K) :
    (1 + Site.norm (x - x₀)) ^ (2 * k) ≤ (5 * (K : ℝ)) ^ (2 * k) := by
  have h1 := QD.Lib.SampleSum.siteNorm_sub_le x x₀
  have h2 : (supDist x x₀ : ℝ) ≤ L := Nat.cast_le.2 (mem_ballS.1 hx)
  have h3 : (1 : ℝ) + 2 * L ≤ 5 * K := by exact_mod_cast hL
  have h0 : 0 ≤ Site.norm (x - x₀) := norm_nonneg _
  exact pow_le_pow_left₀ (add_nonneg zero_le_one h0) (by linarith only [h1, h2, h3]) _

/-- A series over `ℤ³` is at most its part on the ball of radius `K₀` plus its parts on the dyadic annuli. -/
lemma tsum_le_ball_add_annuli (f : Site → ℝ≥0∞) (x₀ : Site) {K₀ : ℕ} (hK₀ : 1 ≤ K₀) :
    ∑' x, f x ≤ ∑ x ∈ ballS x₀ K₀, f x +
      ∑' j : ℕ, ∑ x ∈ ballS x₀ (2 ^ (j + 1) * K₀) \ ballS x₀ (2 ^ j * K₀), f x := by
  have hN : ∀ N : ℕ, ∑ x ∈ ballS x₀ (2 ^ N * K₀), f x = ∑ x ∈ ballS x₀ K₀, f x +
      ∑ j ∈ Finset.range N, ∑ x ∈ ballS x₀ (2 ^ (j + 1) * K₀) \ ballS x₀ (2 ^ j * K₀), f x := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ← ih, add_comm (∑ x ∈ ballS x₀ (2 ^ N * K₀), f x)]
      refine (Finset.sum_sdiff (f := f) (ballS_mono x₀ (Nat.mul_le_mul_right _ ?_))).symm
      exact Nat.pow_le_pow_right two_pos (Nat.le_succ N)
  refine ENNReal.summable.tsum_le_of_sum_le fun S => ?_
  set N : ℕ := S.sup fun x => supDist x x₀ with hNdef
  have hsub : S ⊆ ballS x₀ (2 ^ N * K₀) := by
    intro x hx
    refine mem_ballS.2 ((Finset.le_sup (f := fun x => supDist x x₀) hx).trans ?_)
    exact N.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ hK₀)
  refine (Finset.sum_le_sum_of_subset hsub).trans ?_
  rw [hN]
  exact add_le_add le_rfl (ENNReal.sum_le_tsum _)

/-! ### Integration against a bad event -/

lemma lintegral_le_of_event {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (f : Ω → ℝ≥0∞)
    (B : Set Ω) (G U : ℝ≥0∞) (h : ∀ᵐ ω ∂P, (ω ∉ B → f ω ≤ G) ∧ f ω ≤ U) : ∫⁻ ω, f ω ∂P ≤ G + U * P B := by
  classical
  have h1 : ∀ᵐ ω ∂P, f ω ≤ G + B.indicator (fun _ => U) ω := h.mono fun ω hω => by
    by_cases hB : ω ∈ B
    · rw [Set.indicator_of_mem hB]
      exact hω.2.trans le_add_self
    · exact (hω.1 hB).trans le_self_add
  refine (lintegral_mono_ae h1).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  exact add_le_add le_rfl (lintegral_indicator_const_le B U)

/-! ### One annulus -/

/-- The data of a sample space carrying `H` with its calculi and the cubes `H^Λ`. -/
structure Sample (M : ℕ) where
  Ω : Type
  mΩ : MeasurableSpace Ω
  P : Measure Ω
  prob : IsProbabilityMeasure P
  H : Ω → Mat M
  measurable_H : Measurable H
  good : ∀ᵐ ω ∂P, QD.Lib.ResolventLimit.Good (H ω)
  H1 : (Λ : Finset Site) → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ

attribute [instance] Sample.mΩ Sample.prob

/-- **The annulus `K < |x - x₀|_∞ ≤ 2K`** (proof of Lemma 20.3): its expected weighted mass is at most a constant divided by
`K`. -/
lemma annulus_bound {C c CD : ℝ} (hC : 0 < C) (hc : 0 < c) (k : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (M : ℕ), 1 ≤ M → ∀ (S : Sample M) (x₀ : Site) (K : ℕ), 1 ≤ K →
    S.P {ω | ¬ CutEvent C c (cutBound CD (2 * K + 1) M) (2 * K + 1) (ballS x₀ K) (S.H ω) (S.H1 (ballS x₀ K) ω)} ≤
      ENNReal.ofReal (((2 * K + 1 : ℕ) : ℝ) ^ (-((2 * k + 2 : ℕ) : ℝ))) →
    ∀ (E η : ℝ), 0 < η → η ≤ 1 → (η ^ 3)⁻¹ ≤ 8 * (K : ℝ) → ∀ w : ℂ,
      (w = (E : ℂ) + (η : ℂ) * Complex.I ∨ w = conj ((E : ℂ) + (η : ℂ) * Complex.I)) →
    ∫⁻ ω, ∑ x ∈ ballS x₀ (2 * K) \ ballS x₀ K, ENNReal.ofReal ((1 + Site.norm (x - x₀)) ^ (2 * k) *
        mass w x₀ x (S.H ω)) ∂S.P ≤ ENNReal.ofReal (A / K) := by
  obtain ⟨B, hB, hcut⟩ := cut_error_sq_le (CD := CD) hC hc (2 * k + 4)
  refine ⟨125 * 25 ^ k * B + 4 * 25 ^ k, by positivity,
    fun M hM S x₀ K hK hP E η hη hη1 hηK w hw => ?_⟩
  set F := ballS x₀ (2 * K) \ ballS x₀ K with hF
  set wt : Site → ℝ := fun x => (1 + Site.norm (x - x₀)) ^ (2 * k) with hwt
  have hwt0 : ∀ x, 0 ≤ wt x := fun x => pow_nonneg (add_nonneg zero_le_one (norm_nonneg _)) _
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : (0 : ℝ) < K := one_pos.trans_le hKr
  have hwim : |w.im| = η := by
    rcases hw with h | h <;> rw [h] <;> simp [abs_of_pos hη]
  have hw0 : w.im ≠ 0 := abs_pos.1 (hwim ▸ hη)
  have hwtF : ∀ x ∈ F, wt x ≤ (5 * (K : ℝ)) ^ (2 * k) := fun x hx =>
    weight_le_of_mem_ballS k (Finset.mem_sdiff.1 hx).1 (by omega)
  have hsum : ∀ ω, ∑ x ∈ F, ENNReal.ofReal (wt x * mass w x₀ x (S.H ω)) =
      ENNReal.ofReal (∑ x ∈ F, wt x * mass w x₀ x (S.H ω)) := fun ω =>
    (ENNReal.ofReal_sum_of_nonneg fun x _ => mul_nonneg (hwt0 x) (mass_nonneg _ _ _ _)).symm
  have hmass : ∀ ω, QD.Lib.ResolventLimit.Good (S.H ω) →
      ∑ x ∈ F, wt x * mass w x₀ x (S.H ω) ≤ (5 * (K : ℝ)) ^ (2 * k) * η⁻¹ ^ 2 := by
    intro ω g
    refine (Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_right (hwtF x hx) (mass_nonneg _ _ _ _)).trans ?_
    rw [← Finset.mul_sum, ← hwim]
    exact mul_le_mul_of_nonneg_left (sum_mass_le g hw0 _ _) (by positivity)
  have hcard : (F.card : ℝ) ≤ 125 * (K : ℝ) ^ 3 := by
    have h1 : F.card ≤ (5 * K) ^ 3 := by
      refine (Finset.card_le_card Finset.sdiff_subset).trans ?_
      rw [card_ballS]
      exact Nat.pow_le_pow_left (by omega) 3
    refine (Nat.cast_le.2 h1).trans_eq ?_
    push_cast
    ring
  have hgood : ∀ ω, QD.Lib.ResolventLimit.Good (S.H ω) →
      CutEvent C c (cutBound CD (2 * K + 1) M) (2 * K + 1) (ballS x₀ K) (S.H ω) (S.H1 (ballS x₀ K) ω) →
      ∑ x ∈ F, wt x * mass w x₀ x (S.H ω) ≤ 125 * 25 ^ k * B / K := by
    intro ω g hev
    have hx₀ : x₀ ∈ ballS x₀ K := mem_ballS.2 (by simp [supDist])
    have hfar : ∀ y : Site, y ∉ ballS x₀ K → (K : ℝ) ≤ (supDist x₀ y : ℝ) := fun y hy =>
      Nat.cast_le.2 (le_supDist_of_notMem_ballS hy)
    obtain ⟨hbn, hcol⟩ := cut_column hC.le hev g hx₀ hη hη1 (Nat.cast_nonneg K) hfar hw
    have hn1 : (1 : ℝ) ≤ ((2 * K + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_add_left 1 _
    have hnK : ((2 * K + 1 : ℕ) : ℝ) ≤ 8 * K := by
      push_cast
      linarith only [hKr]
    have hble : cutBound CD (2 * K + 1) M ≤ |CD| * (1 + √(Real.log ((2 * K + 1 : ℕ) : ℝ))) := by
      unfold cutBound
      refine mul_le_mul (le_abs_self _) (add_le_add le_rfl (Real.sqrt_le_sqrt ?_)) (by positivity) (abs_nonneg _)
      exact div_le_self (Real.log_nonneg hn1) (by exact_mod_cast hM)
    have hβ := hcut K _ η _ hKr hn1 hnK hη hηK hbn hble
    have hx : ∀ x ∈ F, wt x * mass w x₀ x (S.H ω) ≤ (5 * (K : ℝ)) ^ (2 * k) * (B / (K : ℝ) ^ (2 * k + 4)) := by
      intro x hx
      have h1 := (hcol x).1 (Finset.mem_sdiff.1 hx).2
      exact mul_le_mul (hwtF x hx) (h1.trans hβ) (mass_nonneg _ _ _ _) (by positivity)
    refine (Finset.sum_le_sum hx).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hcard (mul_nonneg (by positivity) (div_nonneg hB (by positivity)))).trans_eq ?_
    have e : (5 * (K : ℝ)) ^ (2 * k) = 25 ^ k * (K : ℝ) ^ (2 * k) := by
      rw [mul_pow, pow_mul]
      norm_num
    have hK' : (K : ℝ) ≠ 0 := hK0.ne'
    rw [e, pow_add]
    field_simp
  have hae : ∀ᵐ ω ∂S.P,
      (ω ∉ {ω | ¬ CutEvent C c (cutBound CD (2 * K + 1) M) (2 * K + 1) (ballS x₀ K) (S.H ω)
          (S.H1 (ballS x₀ K) ω)} →
        ∑ x ∈ F, ENNReal.ofReal (wt x * mass w x₀ x (S.H ω)) ≤ ENNReal.ofReal (125 * 25 ^ k * B / K)) ∧
      ∑ x ∈ F, ENNReal.ofReal (wt x * mass w x₀ x (S.H ω)) ≤
        ENNReal.ofReal ((5 * (K : ℝ)) ^ (2 * k) * η⁻¹ ^ 2) := by
    refine S.good.mono fun ω g => ⟨fun hω => ?_, ?_⟩
    · rw [hsum]
      exact ENNReal.ofReal_le_ofReal (hgood ω g (not_not.1 hω))
    · rw [hsum]
      exact ENNReal.ofReal_le_ofReal (hmass ω g)
  refine (lintegral_le_of_event S.P _ _ _ _ hae).trans ?_
  refine (add_le_add le_rfl (mul_le_mul_right hP _)).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hη2 : η⁻¹ ^ 2 ≤ 4 * (K : ℝ) := by
    have h3 : (η⁻¹ ^ 2) ^ 3 ≤ (4 * (K : ℝ)) ^ 3 := by
      have h : η⁻¹ ^ 3 ≤ 8 * (K : ℝ) := by rwa [inv_pow]
      have h4 := pow_le_pow_left₀ (pow_nonneg (inv_nonneg.2 hη.le) _) h 2
      refine le_trans (le_of_eq (by ring)) (h4.trans ?_)
      have h5 : (K : ℝ) ^ 2 ≤ (K : ℝ) ^ 3 := pow_le_pow_right₀ hKr (by norm_num)
      nlinarith only [h5]
    exact le_of_pow_le_pow_left₀ three_ne_zero (by positivity) h3
  have hn : (((2 * K + 1 : ℕ) : ℝ) ^ (-((2 * k + 2 : ℕ) : ℝ))) ≤ ((K : ℝ) ^ (2 * k + 2))⁻¹ := by
    rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_natCast]
    refine inv_anti₀ (pow_pos hK0 _) (pow_le_pow_left₀ hK0.le ?_ _)
    push_cast
    linarith only [hKr]
  have h2 : (5 * (K : ℝ)) ^ (2 * k) * η⁻¹ ^ 2 * (((2 * K + 1 : ℕ) : ℝ) ^ (-((2 * k + 2 : ℕ) : ℝ))) ≤
      4 * 25 ^ k / K := by
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hη2 (by positivity)) hn
      (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)).trans_eq ?_
    have e : (5 * (K : ℝ)) ^ (2 * k) = 25 ^ k * (K : ℝ) ^ (2 * k) := by
      rw [mul_pow, pow_mul]
      norm_num
    have hK' : (K : ℝ) ≠ 0 := hK0.ne'
    rw [e, pow_add]
    field_simp
  refine (add_le_add le_rfl h2).trans_eq ?_
  ring

/-- All annuli together. -/
lemma tsum_annuli_le {A : ℝ} (hA : 0 ≤ A) {K₀ : ℕ} (hK₀ : 1 ≤ K₀) :
    ∑' j : ℕ, ENNReal.ofReal (A / ((2 ^ j * K₀ : ℕ) : ℝ)) ≤ ENNReal.ofReal (2 * A) := by
  have h : ∀ j : ℕ, ENNReal.ofReal (A / ((2 ^ j * K₀ : ℕ) : ℝ)) ≤ ENNReal.ofReal (A * (1 / 2) ^ j) := by
    intro j
    refine ENNReal.ofReal_le_ofReal ?_
    rw [one_div, inv_pow, ← div_eq_mul_inv]
    refine div_le_div_of_nonneg_left hA (by positivity) ?_
    exact_mod_cast Nat.le_mul_of_pos_right _ hK₀
  refine (ENNReal.tsum_le_tsum h).trans ?_
  have hs : Summable fun j : ℕ => A * (1 / 2 : ℝ) ^ j := (summable_geometric_two).mul_left A
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hs, tsum_mul_left, tsum_geometric_two, mul_comm]

end QD.IncrementsColumns
