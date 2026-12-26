module

public import QD.Proofs.FContinuation.BErrUnionZero
public import QD.Proofs.FContinuation.BUnits
public import QD.Proofs.FContinuation.APieces
public import QD.Lib.DoublingScales
public import QD.Lib.HeightLength
public import QD.Lib.BranchRegularity.Margin

/-!
# Proposition 11.5, part (b): the inputs of `bErr_of_mesh` other than the estimates of Steps 1–2

proof of Proposition 11.5. At one path, a pair `(z₁, z₂)`, times `s_a ≤ s₁ ≤ s₂ ≤ s'` of one doubling interval with
`1 - s' + η ≥ n⁻²` and the small distances at `s₁` and `s₂`, `M7aInversesClaim` supplies everything `bErr_of_mesh` asks for
except the estimates at the mesh point (`hsame`, `hopp`, `hreal`), the cube gap, the trace bound `dv` and, at a real parameter,
the Ward pairs of the data at a real parameter (`WardPairClaim`), which stay hypotheses here (`bErr_of_step2`); the four zero
sums
(`MeshZeroSums`) follow from them (`meshZeroSums_of_ward`). With `K ≥ C₀ n²`, `K ≥ C₀(R_v + 1)` and
`K ≥` the gap constant: `hlow`, `hΔη` (`|Δ| ≥ η ≥ n⁻²`), `|Δ| ≤ 3`, `|v_*| ≤ 1` (`norm_mscF_le`), `hD₂`, `hD'`, `C_s = C₀` from
clause (f) (`|Δ| + τ ≥ n⁻²`), the data at `s₂` from (b), (c) (`‖X‖ ≤ 2n²`), the continuation units from (c) and the four
transfer inverses from (d).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ENNReal NNReal ComplexConjugate

namespace QD.FContinuation

open QD.Lib

variable {Λ : Finset (Fin 3 → ℤ)}

/-- `|msc| ≤ 1` on the closed upper half plane over `[-2, 2]`. -/
lemma norm_mscF_le {z : ℂ} (hre : |z.re| ≤ 2) : ‖mscF z‖ ≤ 1 := by
  unfold mscF
  split_ifs with h
  · obtain ⟨m, hm, hm1⟩ := Semicircle.exists_small_root h
    rw [Semicircle.scStieltjes_eq_small_root h hm hm1]
    exact hm1.le
  · have h4 : z.re ^ 2 ≤ 4 := by
      have := sq_abs z.re
      nlinarith [abs_nonneg z.re]
    rw [BranchRegularity.norm_mscBoundary h4]

/-- `‖(u - w)/(2i)‖ ≤ (‖u‖ + ‖w‖)/2`. -/
lemma norm_div_two_I_le (u w : ℂ) : ‖(u - w) / (2 * Complex.I)‖ ≤ (‖u‖ + ‖w‖) / 2 := by
  rw [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_two]
  gcongr
  exact norm_sub_le u w

/-- A parameter with real part in `[-2, 2]` and imaginary part in `[0, 1]` has modulus at most `3`. -/
lemma norm_le_three {z : ℂ} (hre : |z.re| ≤ 2) (him0 : 0 ≤ z.im) (him1 : z.im ≤ 1) : ‖z‖ ≤ 3 := by
  have := Complex.norm_le_abs_re_add_abs_im z
  rw [abs_of_nonneg him0] at this
  linarith

/-- From `n⁻² ≤ w`: `w > 0` and `w⁻¹ ≤ n²`. -/
lemma inv_le_sq_of_rpow {n : ℕ} {w : ℝ} (hn : 1 ≤ n) (hw : (n : ℝ) ^ (-2 : ℝ) ≤ w) : 0 < w ∧ w⁻¹ ≤ (n : ℝ) ^ 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have e : (n : ℝ) ^ (-2 : ℝ) = ((n : ℝ) ^ 2)⁻¹ := by
    rw [Real.rpow_neg hn0.le, Real.rpow_two]
  rw [e] at hw
  have hw0 : 0 < w := lt_of_lt_of_le (by positivity) hw
  refine ⟨hw0, ?_⟩
  calc w⁻¹ ≤ (((n : ℝ) ^ 2)⁻¹)⁻¹ := inv_anti₀ (by positivity) hw
    _ = (n : ℝ) ^ 2 := inv_inv _

/-- From `n⁻² ≤ x` and `A n² ≤ K`: `A ≤ K x`. -/
lemma le_mul_of_rpow {n : ℕ} {x A K : ℝ} (hn : 1 ≤ n) (hx : (n : ℝ) ^ (-2 : ℝ) ≤ x) (hA : 0 ≤ A)
    (hK : A * (n : ℝ) ^ 2 ≤ K) : A ≤ K * x := by
  obtain ⟨hx0, hxn⟩ := inv_le_sq_of_rpow hn hx
  have h1 : 1 ≤ (n : ℝ) ^ 2 * x := by
    rw [inv_le_iff_one_le_mul₀ hx0] at hxn
    linarith
  calc A ≤ A * ((n : ℝ) ^ 2 * x) := le_mul_of_one_le_right hA h1
    _ = A * (n : ℝ) ^ 2 * x := by ring
    _ ≤ K * x := mul_le_mul_of_nonneg_right hK hx0.le

/-- A matrix at distance `ε/w` from one of norm at most `B`. -/
lemma norm_le_of_near {X Y : Matrix Λ Λ ℂ} {w B ε : ℝ} (hw : 0 < w) (hY : ‖Y‖ ≤ B) (hd : w * ‖X - Y‖ ≤ ε) :
    ‖X‖ ≤ B + ε / w := by
  have h1 : ‖X - Y‖ ≤ ε / w := by
    rw [le_div_iff₀ hw]
    linarith
  calc ‖X‖ = ‖(X - Y) + Y‖ := by rw [sub_add_cancel]
    _ ≤ ‖X - Y‖ + ‖Y‖ := norm_add_le _ _
    _ ≤ B + ε / w := by linarith

/-- The norm of the continuation is at most the norm of the inverse times that of the datum. -/
lemma norm_continuation_le {S : Matrix Λ Λ ℝ} {δ A B : ℝ} {X : Matrix Λ Λ ℂ}
    (hA : ‖(1 - (δ : ℂ) • (X * cplx S))⁻¹‖ ≤ A) (hB : ‖X‖ ≤ B) : ‖continuation S δ X‖ ≤ A * B := by
  rw [continuation]
  exact (norm_mul_le _ _).trans (mul_le_mul hA hB (norm_nonneg _) ((norm_nonneg _).trans hA))

/-- The cube gap with a smaller constant `K_g ≤ K`. -/
lemma gap_mono {S : Matrix Λ Λ ℝ} {Kg K : ℝ} (hKg : 0 < Kg) (hK : Kg ≤ K)
    (hgap : ∀ f : Λ → ℂ, ∑ x, f x = 0 → ∑ x, ‖f x‖ ^ 2 ≤ Kg * (star f ⬝ᵥ ((1 - cplx S) *ᵥ f)).re) :
    ∀ f : Λ → ℂ, ∑ x, f x = 0 → ∑ x, ‖f x‖ ^ 2 ≤ K * (star f ⬝ᵥ ((1 - cplx S) *ᵥ f)).re := by
  intro f hf
  have h := hgap f hf
  have h0 : 0 ≤ (star f ⬝ᵥ ((1 - cplx S) *ᵥ f)).re := by
    have : 0 ≤ ∑ x, ‖f x‖ ^ 2 := Finset.sum_nonneg fun x _ => by positivity
    by_contra hneg
    nlinarith
  exact h.trans (mul_le_mul_of_nonneg_right hK h0)

/-- `Δ` of `bErr` is the gap of the pair also at a real parameter (`z₁ = z₂` real). -/
lemma gap_eq {η : ℝ} {z₁ z₂ : ℂ} (hη0 : 0 ≤ η) (h₁ : z₁.im = η) (hz : η = 0 → z₁ = z₂) :
    (if 0 < η then specGap z₁ (conj z₂) else 0) = specGap z₁ (conj z₂) := by
  split_ifs with h
  · rfl
  · have h0 : η = 0 := le_antisymm (not_lt.1 h) hη0
    obtain rfl := hz h0
    rw [specGap, Complex.sub_conj, h₁, h0]
    simp

/-- `n⁻² ≤ |Δ| + (1 - s')` on the doubling interval. -/
lemma low_gap {n : ℕ} {η s' : ℝ} {z₁ z₂ : ℂ} (h₁ : z₁.im = η) (h₂ : z₂.im = η)
    (hlow : (n : ℝ) ^ (-2 : ℝ) ≤ 1 - s' + η) : (n : ℝ) ^ (-2 : ℝ) ≤ ‖specGap z₁ (conj z₂)‖ + (1 - s') := by
  linarith [le_norm_specGap_conj h₁ h₂]

/-- The scalar multipliers from clause (f) of `M7aInversesClaim`: `1 ≤ K|Δ + τv_*|` and `|Δ| + τ ≤ C₀|Δ + τv_*|`.
-/
lemma mesh_scalar_bounds {n : ℕ} {c C₀ K x D : ℝ} (hn : 1 ≤ n) (hc : 0 < c) (hC₀ : c⁻¹ ≤ C₀) (hK : C₀ * (n : ℝ) ^ 2 ≤ K)
    (hx : (n : ℝ) ^ (-2 : ℝ) ≤ x) (hf : c * x ≤ D) : 1 ≤ K * D ∧ x ≤ C₀ * D := by
  have h1 := le_mul_of_rpow hn hx zero_le_one (K := (n : ℝ) ^ 2) (by rw [one_mul])
  have hx0 : 0 ≤ x := le_trans (by positivity) hx
  have hcC : 1 ≤ C₀ * c := by
    have := mul_le_mul_of_nonneg_right hC₀ hc.le
    rwa [inv_mul_cancel₀ hc.ne'] at this
  have hC0 : 0 ≤ C₀ := le_trans (inv_nonneg.2 hc.le) hC₀
  have hD : x ≤ C₀ * D := by
    calc x ≤ (C₀ * c) * x := le_mul_of_one_le_left hx0 hcC
      _ = C₀ * (c * x) := by ring
      _ ≤ C₀ * D := mul_le_mul_of_nonneg_left hf hC0
  refine ⟨?_, hD⟩
  have hn2 : 0 ≤ (n : ℝ) ^ 2 := by positivity
  calc (1 : ℝ) ≤ (C₀ * c) * ((n : ℝ) ^ 2 * x) := one_le_mul_of_one_le_of_one_le hcC h1
    _ = (C₀ * (n : ℝ) ^ 2) * (c * x) := by ring
    _ ≤ K * D := mul_le_mul hK hf (mul_nonneg hc.le hx0) (le_trans (mul_nonneg hC0 hn2) hK)

/-- A datum within `ε ≤ 1` of `Y` in the weighted norm `w‖·‖`, `w⁻¹ ≤ N`, has norm at most `‖Y‖ + N`. -/
lemma norm_le_of_near' {X Y : Matrix Λ Λ ℂ} {w B N ε : ℝ} (hw : 0 < w) (hwN : w⁻¹ ≤ N) (hε : ε ≤ 1)
    (hY : matOpNorm Y ≤ B) (hd : w * matOpNorm (X - Y) ≤ ε) : ‖X‖ ≤ B + N := by
  have h := norm_le_of_near (X := X) (Y := Y) hw hY hd
  have : ε / w ≤ N := by
    rw [div_eq_mul_inv]
    nlinarith [inv_pos.2 hw]
  linarith

/-- `continuation S 0 X = X`. -/
lemma continuation_zero' (S : Matrix Λ Λ ℝ) (X : Matrix Λ Λ ℂ) : continuation S 0 X = X := by
  simp [continuation]

/-- **The inputs of `bErr_of_mesh` from `M7aInversesClaim`** (proof of Proposition 11.5): at one path, the pair `(z₁, z₂)` and
times
`s_a ≤ s₁ ≤ s₂ ≤ s'` of a doubling interval with the small distances at `s₁` and `s₂`, the error bounds `bErr` at `s₂` with the
error `(1 + ρ)e' + ρ + C₀² dv`, from the estimates `hsame`, `hopp`, `hreal` at the mesh point `s'`, the cube gap (constant
`K_g`), the trace bound `dv` and, at a real parameter, the Ward pairs of the data at `s₁` and `s₂`. -/
theorem bErr_of_step2 (hinv : QD.M7aInversesClaim.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) {a b : ℝ}
    (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) :
    ∃ C₀ ε₂₀ : ℝ, 1 ≤ C₀ ∧ 0 < ε₂₀ ∧ ∀ ε₂ : ℝ, 0 < ε₂ → ε₂ ≤ ε₂₀ →
    ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n → 1 ≤ n →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) → ∀ 𝒢 : Finpartition Λ,
    ∀ (η : ℝ) (z₁ z₂ : ℂ), 0 ≤ η → η ≤ 1 → (0 < η → (n : ℝ) ^ (-2 : ℝ) ≤ η) → (η = 0 → z₁ = z₂) →
      z₁.im = η → z₂.im = η → z₁.re ∈ Set.Icc a b → z₂.re ∈ Set.Icc a b →
    ∀ (M : ℕ) (G : ℂ → ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : ℂ → ℝ≥0 → Λ → ℂ) (sa s₁ s₂ s' : ℝ≥0)
      (Δ vs : ℂ) (Xo₁ Xo₂ Xs₁ Xs₂ : Matrix Λ Λ ℂ) (v₁ v₂ : Λ → ℂ) (K Kg Rv ρ e' dv : ℝ),
    Δ = (if 0 < η then specGap z₁ (conj z₂) else 0) → vs = vStarPair (mscF z₁) (mscLowF z₂) →
    Xo₁ = twoRes (G z₁ s₁) (G z₂ s₁)ᴴ → Xo₂ = twoRes (G z₁ s₂) (G z₂ s₂)ᴴ →
    Xs₁ = twoRes (G z₁ s₁) (G z₂ s₁) → Xs₂ = twoRes (G z₁ s₂) (G z₂ s₂) →
    v₁ = traceGap (g z₁ s₁) (fun x => conj (g z₂ s₁ x)) → v₂ = traceGap (g z₁ s₂) (fun x => conj (g z₂ s₂ x)) →
    -- the times
    sa ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ s' → (s' : ℝ) ≤ 1 → (n : ℝ) ^ (-2 : ℝ) ≤ 1 - (s' : ℝ) + η →
    heightLength (1 - (s' : ℝ)) η ≤ 2 * heightLength (1 - (sa : ℝ)) η →
    -- the small distances at `s₁` and `s₂`, and the traces
    (1 - (s₁ : ℝ) + η) * matOpNorm (Xo₁ - walkKernel (walkMatrix c Λ) s₁ (mscF z₁) (conj (mscF z₂))) ≤ ε₂ →
    (1 - (s₂ : ℝ) + η) * matOpNorm (Xo₂ - walkKernel (walkMatrix c Λ) s₂ (mscF z₁) (conj (mscF z₂))) ≤ ε₂ →
    distSame (1 - (s₁ : ℝ)) η Xs₁ (walkKernel (walkMatrix c Λ) s₁ (mscF z₁) (mscF z₂)) ≤ ε₂ →
    distSame (1 - (s₂ : ℝ)) η Xs₂ (walkKernel (walkMatrix c Λ) s₂ (mscF z₁) (mscF z₂)) ≤ ε₂ →
    0 ≤ Rv → (∀ x, ‖v₁ x‖ ≤ Rv) → (∀ x, ‖v₂ x‖ ≤ Rv) →
    -- the constants, the cube gap and the mesh
    0 < Kg → Kg ≤ K → C₀ * (n : ℝ) ^ 2 ≤ K → C₀ * (Rv + 1) ≤ K →
    (∀ f : Λ → ℂ, ∑ x, f x = 0 → ∑ x, ‖f x‖ ^ 2 ≤ Kg * (star f ⬝ᵥ ((1 - cplx (walkMatrix c Λ)) *ᵥ f)).re) →
    0 ≤ e' → 0 ≤ dv → 3000 * ((s' : ℝ) - s₂) * K ^ 13 ≤ ρ → ρ ≤ 1 →
    (∀ x, ‖(cellAverage 𝒢 *ᵥ fun y => v₂ y - v₁ y) x‖ ≤ dv) →
    (η = 0 → WardPair (walkMatrix c Λ) (1 - (s₁ : ℝ)) 0 v₁ Xo₁ ∧ WardPair (walkMatrix c Λ) (1 - (s₂ : ℝ)) 0 v₂ Xo₂) →
    -- the estimates of Steps 1–2 at the mesh point `s'`
    distSame (1 - (s' : ℝ)) η (continuation (walkMatrix c Λ) ((s' : ℝ) - s₂) Xs₂)
      (continuation (walkMatrix c Λ) ((s' : ℝ) - s₁) Xs₁) ≤ e' →
    distOppCirc (walkMatrix c Λ) (cellAverage 𝒢) (1 - (s' : ℝ)) Δ vs v₂
      (continuation (walkMatrix c Λ) ((s' : ℝ) - s₂) Xo₂) v₁ (continuation (walkMatrix c Λ) ((s' : ℝ) - s₁) Xo₁) ≤
        ENNReal.ofReal e' →
    (η = 0 → M7.realDataDiff (walkMatrix c Λ) (cellAverage 𝒢) (1 - (s' : ℝ)) vs v₂
      (continuation (walkMatrix c Λ) ((s' : ℝ) - s₂) Xo₂) v₁ (continuation (walkMatrix c Λ) ((s' : ℝ) - s₁) Xo₁) ≤
        ENNReal.ofReal e') →
    bErr (walkMatrix c Λ) (cellAverage 𝒢) η z₁ z₂ G g s₁ s₂ ((1 + ρ) * e' + ρ + C₀ ^ 2 * dv) := by
  obtain ⟨cf, C, ε₂₀, _, hcf, hC, hε₂₀, -, hI⟩ := hinv cstar hc0 hc1 a b ha hab hb
  have hCC : 0 ≤ C * (C + 1) := mul_nonneg hC.le (by linarith)
  have hcf' : 0 ≤ cf⁻¹ := inv_nonneg.2 hcf.le
  refine ⟨cf⁻¹ + C * (C + 1) + 2 * C + 4, min ε₂₀ 1, by linarith, lt_min hε₂₀ one_pos, ?_⟩
  intro ε₂ hε0 hε n Λ hΛ hn c hc hdeg 𝒢 η z₁ z₂ hη0 hη1 hηn hz h₁ h₂ hr₁ hr₂ M G g sa s₁ s₂ s' Δ vs Xo₁ Xo₂ Xs₁
    Xs₂ v₁ v₂ K Kg Rv ρ e' dv hΔdef hvsdef hXo₁ hXo₂ hXs₁ hXs₂ hv₁ hv₂ g1 g2 g3 g4 hlowF hhF ho₁ ho₂ hs₁ hs₂ hRv hvn₁
    hvn₂ hKg hKgK hKn hKR hgap he' hdv hρ hρ1 hq hZ hsame hopp hreal
  set C₀ := cf⁻¹ + C * (C + 1) + 2 * C + 4 with hC₀def
  set S := walkMatrix c Λ with hS
  have hε1 : ε₂ ≤ 1 := hε.trans (min_le_right _ _)
  obtain ⟨hf, hJ⟩ := hI ε₂ hε0 (hε.trans (min_le_left _ _)) n Λ hΛ c hc hdeg η z₁ z₂ hη0 hη1 h₁ h₂ hr₁ hr₂
  -- the times
  have t12 : (s₁ : ℝ) ≤ s₂ := NNReal.coe_le_coe.2 g2
  have t2' : (s₂ : ℝ) ≤ s' := NNReal.coe_le_coe.2 g3
  have ta1 : (sa : ℝ) ≤ s₁ := NNReal.coe_le_coe.2 g1
  obtain ⟨hw', hw'n⟩ := inv_le_sq_of_rpow hn hlowF
  have hpos₂ : 0 < 1 - (s₂ : ℝ) + η := by linarith
  have hh₂ : heightLength (1 - (s₂ : ℝ)) η ≤ 2 * heightLength (1 - (sa : ℝ)) η :=
    (DoublingScales.heightLength_le t2' hw').trans hhF
  have hs₂1 : (s₂ : ℝ) ≤ 1 := t2'.trans g4
  have J12 := hJ sa s₁ s₂ sa.2 ta1 t12 hs₂1 hpos₂ hh₂
  have J22 := hJ sa s₂ s₂ sa.2 (ta1.trans t12) le_rfl hs₂1 hpos₂ hh₂
  have J2' := hJ sa s₂ s' sa.2 (ta1.trans t12) t2' g4 hw' hhF
  have J1' := hJ sa s₁ s' sa.2 ta1 (t12.trans t2') g4 hw' hhF
  -- the constants
  have hC₀1 : 1 ≤ C₀ := by rw [hC₀def]; linarith
  have hcfC : cf⁻¹ ≤ C₀ := by rw [hC₀def]; linarith
  have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hn)
  have hKn' : C₀ ≤ K := le_trans (le_mul_of_one_le_right (by linarith) hn2) hKn
  have hK1 : 1 ≤ K := hC₀1.trans hKn'
  have hKC : C ≤ K := le_trans (by rw [hC₀def]; linarith) hKn'
  have hKsq : ∀ A : ℝ, A ≤ C₀ → A * (n : ℝ) ^ 2 ≤ K := fun A hA =>
    le_trans (mul_le_mul_of_nonneg_right hA (by positivity)) hKn
  -- the real parameter: `Δ`, `v_*` and the conjugate
  have hΔeq : Δ = specGap z₁ (conj z₂) := hΔdef.trans (gap_eq hη0 h₁ hz)
  have hlow₂ : mscLowF z₂ = conj (mscF z₂) := by
    have e : (⟨z₂.re, η⟩ : ℂ) = z₂ := Complex.ext rfl h₂.symm
    have := mscLowF_eq (E := z₂.re) hη0
    rwa [e] at this
  have hre : ∀ z : ℂ, z.re ∈ Set.Icc a b → |z.re| ≤ 2 := fun z hz =>
    abs_le.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hvs1 : ‖vs‖ ≤ 1 := by
    rw [hvsdef, vStarPair, hlow₂]
    refine (norm_div_two_I_le _ _).trans ?_
    rw [Complex.norm_conj]
    linarith [norm_mscF_le (hre z₁ hr₁), norm_mscF_le (hre z₂ hr₂)]
  have hΔ3 : ‖Δ‖ ≤ 3 := by
    rw [hΔeq, specGap]
    refine (norm_div_two_I_le _ _).trans ?_
    rw [Complex.norm_conj]
    linarith [norm_le_three (hre z₁ hr₁) (h₁ ▸ hη0) (h₁ ▸ hη1), norm_le_three (hre z₂ hr₂) (h₂ ▸ hη0) (h₂ ▸ hη1)]
  have hvsf : vs = vStarPair (mscF z₁) (conj (mscF z₂)) := by rw [hvsdef, hlow₂]
  have hfΔ : ∀ τ : ℝ, 0 ≤ τ → cf * (‖Δ‖ + τ) ≤ ‖Δ + (τ : ℂ) * vs‖ := fun τ hτ => by
    rw [hΔeq, hvsf]
    exact hf τ hτ
  have hlg := low_gap h₁ h₂ hlowF
  rw [← hΔeq] at hlg
  have hτ'0 : (0 : ℝ) ≤ 1 - s' := by linarith
  have sc' := mesh_scalar_bounds hn hcf hcfC hKn hlg (hfΔ _ hτ'0)
  have sc₂ := mesh_scalar_bounds hn hcf hcfC hKn (hlg.trans (by linarith)) (hfΔ (1 - s₂) (by linarith))
  -- the data at `s₁` and `s₂`
  have hpos₁ : 0 < 1 - (s₁ : ℝ) + η := by linarith
  have hN₁ : (1 - (s₁ : ℝ) + η)⁻¹ ≤ (n : ℝ) ^ 2 := (inv_anti₀ hw' (by linarith)).trans hw'n
  have hN₂ : (1 - (s₂ : ℝ) + η)⁻¹ ≤ (n : ℝ) ^ 2 := (inv_anti₀ hw' (by linarith)).trans hw'n
  have hsq₁ := QD.Lib.FContinuationShared.heightLength_sq_inv (τ := 1 - (s₁ : ℝ)) hpos₁
  have hsq₂ := QD.Lib.FContinuationShared.heightLength_sq_inv (τ := 1 - (s₂ : ℝ)) hpos₂
  have hh₁ := HeightLength.heightLength_sq (τ := 1 - (s₁ : ℝ)) hpos₁
  have hh₂' := HeightLength.heightLength_sq (τ := 1 - (s₂ : ℝ)) hpos₂
  have hoS₁ : (heightLength (1 - (s₁ : ℝ)) η ^ 2)⁻¹ *
      matOpNorm (Xo₁ - walkKernel S s₁ (mscF z₁) (conj (mscF z₂))) ≤ ε₂ := by rw [hsq₁]; exact ho₁
  have hoS₂ : (heightLength (1 - (s₂ : ℝ)) η ^ 2)⁻¹ *
      matOpNorm (Xo₂ - walkKernel S s₂ (mscF z₁) (conj (mscF z₂))) ≤ ε₂ := by rw [hsq₂]; exact ho₂
  have hsS₁ : (heightLength (1 - (s₁ : ℝ)) η ^ 2)⁻¹ *
      matOpNorm (Xs₁ - walkKernel S s₁ (mscF z₁) (mscF z₂)) ≤ ε₂ := by rw [hsq₁]; exact hs₁
  have hsS₂ : (heightLength (1 - (s₂ : ℝ)) η ^ 2)⁻¹ *
      matOpNorm (Xs₂ - walkKernel S s₂ (mscF z₁) (mscF z₂)) ≤ ε₂ := by rw [hsq₂]; exact hs₂
  obtain ⟨-, -, nKp₁, -, nKpp₁, hC12, -, hD12⟩ := J12
  obtain ⟨-, -, nKp₂, -, nKpp₂, -, -, hD22⟩ := J22
  obtain ⟨huo, -, hio, -⟩ := hC12 Xo₁ (Or.inl hoS₁)
  obtain ⟨hus, -, his, -⟩ := hC12 Xs₁ (Or.inr hsS₁)
  have kp₁ : matOpNorm (walkKernel S s₁ (mscF z₁) (conj (mscF z₂))) ≤ (1 - (s₁ : ℝ) + η)⁻¹ := by
    rw [← hh₁]; exact nKp₁
  have kp₂ : matOpNorm (walkKernel S s₂ (mscF z₁) (conj (mscF z₂))) ≤ (1 - (s₂ : ℝ) + η)⁻¹ := by
    rw [← hh₂']; exact nKp₂
  have kpp₁ : matOpNorm (walkKernel S s₁ (mscF z₁) (mscF z₂)) ≤ C := nKpp₁
  have kpp₂ : matOpNorm (walkKernel S s₂ (mscF z₁) (mscF z₂)) ≤ C := nKpp₂
  have nXo₁ := norm_le_of_near' (X := Xo₁) hpos₁ hN₁ hε1 kp₁ ho₁
  have nXo₂ := norm_le_of_near' (X := Xo₂) hpos₂ hN₂ hε1 kp₂ ho₂
  have nXs₁ := norm_le_of_near' (X := Xs₁) hpos₁ hN₁ hε1 kpp₁ hs₁
  have nXs₂ := norm_le_of_near' (X := Xs₂) hpos₂ hN₂ hε1 kpp₂ hs₂
  have hYo₂ : ‖Xo₂‖ ≤ K := nXo₂.trans (by linarith [hKsq 2 (by rw [hC₀def]; linarith)])
  have hYs₂ : ‖Xs₂‖ ≤ K := nXs₂.trans (by
    linarith [hKsq (C + 1) (by rw [hC₀def]; linarith), mul_le_mul_of_nonneg_left hn2 hC.le])
  have hn0 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
  have hYo₁ : ‖continuation S ((s₂ : ℝ) - s₁) Xo₁‖ ≤ K := by
    refine (norm_continuation_le (S := S) (δ := (s₂ : ℝ) - s₁) (X := Xo₁) hio nXo₁).trans ?_
    have := hKsq (2 * C) (by rw [hC₀def]; linarith)
    have : C * ((1 - (s₁ : ℝ) + η)⁻¹ + (n : ℝ) ^ 2) ≤ C * (2 * (n : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hC.le
    linarith
  have hYs₁ : ‖continuation S ((s₂ : ℝ) - s₁) Xs₁‖ ≤ K := by
    refine (norm_continuation_le (S := S) (δ := (s₂ : ℝ) - s₁) (X := Xs₁) his nXs₁).trans ?_
    have := hKsq (C * (C + 1)) (by rw [hC₀def]; linarith)
    have : C * (C + (n : ℝ) ^ 2) ≤ C * ((C + 1) * (n : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left hn2 hC.le]) hC.le
    linarith
  -- at a real parameter: the four transfer inverses from (d)
  have hRH : η = 0 → MeshRealHyp S (cellAverage 𝒢) (1 - (s₂ : ℝ)) (1 - (s' : ℝ)) vs v₂ v₁ Xo₂
      (continuation S ((s₂ : ℝ) - s₁) Xo₁) (continuation S ((s' : ℝ) - s₂) Xo₂)
      (continuation S ((s' : ℝ) - s₁) Xo₁) K := by
    intro h0
    have e := hz h0
    have d22 := hD22 h0 e Xo₂ hoS₂
    have d12 := hD12 h0 e Xo₁ hoS₁
    have d2' := J2'.2.2.2.2.2.2.2 h0 e Xo₂ hoS₂
    have d1' := J1'.2.2.2.2.2.2.2 h0 e Xo₁ hoS₁
    have u22 : IsUnit (1 + ((1 - (s₂ : ℝ) : ℝ) : ℂ) • (Xo₂ * (1 - cplx S))) := by
      have := d22.2.2.1
      rwa [sub_self, continuation_zero'] at this
    have n22 : matOpNorm (1 + ((1 - (s₂ : ℝ) : ℝ) : ℂ) • (Xo₂ * (1 - cplx S)))⁻¹ ≤ C := by
      have := d22.2.2.2.2.1
      rwa [sub_self, continuation_zero'] at this
    have hΔ0 : Δ = 0 := by rw [hΔdef, h0]; simp
    have hne : ∀ τ : ℝ, 1 ≤ K * ‖Δ + (τ : ℂ) * vs‖ → (τ : ℂ) * vs ≠ 0 := fun τ h hz0 => by
      rw [hΔ0, zero_add, hz0, norm_zero, mul_zero] at h
      linarith
    obtain ⟨w₁, w₂⟩ := hZ h0
    have hS' := (walk_cplx_facts (Λ := Λ) (fun x j => hc0.le.trans (hc x j)) hdeg).1
    have c2' := (J2'.2.2.2.2.2.1 Xo₂ (Or.inl hoS₂)).1
    have c1' := (J1'.2.2.2.2.2.1 Xo₁ (Or.inl hoS₁)).1
    obtain ⟨z1, z2, z3, z4⟩ := meshZeroSums_of_ward (fun x j => hc0.le.trans (hc x j)) hdeg 𝒢 (hne _ sc₂.1)
      (hne _ sc'.1) w₂ (WardContinuation.wardPair_continuation S hS' s₁ s₂ 0 v₁ Xo₁ w₁ huo)
      (WardContinuation.wardPair_continuation S hS' s₂ s' 0 v₂ Xo₂ w₂ c2')
      (WardContinuation.wardPair_continuation S hS' s₁ s' 0 v₁ Xo₁ w₁ c1') u22 d12.2.2.1 d2'.2.2.1 d1'.2.2.1
    exact ⟨z1, z2, z3, z4, ⟨u22, n22.trans hKC⟩, ⟨d12.2.2.1, d12.2.2.2.2.1.trans hKC⟩,
      ⟨d2'.2.2.1, d2'.2.2.2.2.1.trans hKC⟩, ⟨d1'.2.2.1, d1'.2.2.2.2.1.trans hKC⟩⟩
  -- the scalar multipliers and the traces
  have hlow : 1 ≤ K * (1 - (s' : ℝ) + η) := le_mul_of_rpow hn hlowF zero_le_one (hKsq 1 (by linarith))
  have hΔη : 0 < η → 1 ≤ K * ‖Δ‖ := fun h => by
    have : (n : ℝ) ^ (-2 : ℝ) ≤ ‖Δ‖ := by rw [hΔeq]; exact (hηn h).trans (le_norm_specGap_conj h₁ h₂)
    exact le_mul_of_rpow hn this zero_le_one (hKsq 1 (by linarith))
  have hΔK : ‖Δ‖ ≤ K := hΔ3.trans (le_trans (by rw [hC₀def]; linarith) hKn')
  have hvb : ∀ v : Λ → ℂ, (∀ x, ‖v x‖ ≤ Rv) → ∀ x, ‖v x - vs‖ ≤ K := fun v hv x =>
    (norm_sub_le _ _).trans (le_trans (by linarith [hv x]) (le_trans (le_mul_of_one_le_left (by linarith) hC₀1) hKR))
  refine bErr_of_mesh (K := K) (Cs := C₀) (ρ := ρ) (e' := e') (dv := dv) (s' := s') hΔdef hvsdef hXo₁ hXo₂ hXs₁ hXs₂
    hv₁ hv₂ ?_ hdeg ?_ g3 g4 hη0 hK1 he' hdv hρ hρ1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hq ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun x j => hc0.le.trans (hc x j)
  · exact gap_mono hKg hKgK hgap
  · exact hlow
  · exact hΔη
  · exact hΔK
  · exact hvs1.trans hK1
  · exact sc₂.1
  · exact sc'.1
  · exact sc₂.2
  · exact hvb v₁ hvn₁
  · exact hvb v₂ hvn₂
  · exact hYo₂
  · exact hYo₁
  · exact hYs₂
  · exact hYs₁
  · exact huo
  · exact hus
  · exact hRH
  · exact hsame
  · exact hopp
  · exact hreal

end QD.FContinuation
