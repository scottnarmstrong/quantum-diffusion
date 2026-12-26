module

public import QD.Lib.M9FullCore.Full0
public import QD.Lib.M9FullCore.KernFar
public import QD.Lib.M9FullCore.Geometry
public import QD.Lib.M9FullCore.Disp
public import QD.Lib.M9FullCore.SiteInst
public import QD.Lib.M9FullCore.TailsT
public import QD.Lib.M9FullCore.FullSite
public import QD.Lib.M9FullCore.FullEv
public import QD.Lib.PersistShared
public import QD.Lib.Walk

/-!
# Lemma 14.20: weighted errors of the full cube at the common parameter, with any subcube errors

proof of Lemma 14.20 (Step 2: "Tile at side comparable to `J^8` … Thus the normalized conjugate error in operator
norm and the displacement errors are `o_M(1)`, and the normalized repeated error is at most `C((J₋/J)² + J₋^{-0.1} +
J^{-0.4})`"). `FullOmega.asm_omega` records these only up to the constants that Lemma 14.19 needs; the conclusions of
Lemma 14.20 need them as they come: the repeated error quantitatively (for (G1)) and the displacement errors `o_M(1)`.
`loc_site`: the data of one site for `Full0.norm_wt_full_le` (the inward subcube `Λₓ`, its matrix and kernel, the
agreement rows within `L`, the far kernel entries from (14.32), the kernel locality by the series in `S`); `z0_wt`: the
weighted error of the cube for one sign and one weight, from those of all subcubes.
-/

@[expose] public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.M9Full

open QD.Lib.M9FullCore

variable {M : ℕ}

/-- **The data of one site** for `norm_wt_full_le`. -/
lemma loc_site {a₀ : Fin 3 → ℤ} {n m : ℕ} (hm : m ≤ n) (c : Cond) (hc : ∀ x j, 0 ≤ c x j)
    (hdeg : ∀ x, c.degree x ≤ 1 / 2) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) {m₁ m₂ : ℂ} (hl : 1 ≤ ‖walkLambda m₁ m₂‖)
    (ω : (Fin 3 → ℤ) → ℂ) (σ : Bool) (G₁ : Matrix (cube a₀ n × Fin M) (cube a₀ n × Fin M) ℂ) (x : cube a₀ n)
    {L r e₀ η tl Ck c' J Gb : ℝ} (Lk : ℕ) (hρ : L + Lk + 2 ≤ (((m + 1) / 2 : ℕ) : ℝ))
    (G₂ : Matrix (inwardSubcube a₀ n x.1 m × Fin M) (inwardSubcube a₀ n x.1 m × Fin M) ℂ)
    (he : ‖wt ω (twoRes G₂ (sg σ G₂) - walkKernel (walkMatrix c (inwardSubcube a₀ n x.1 m)) s m₁ m₂)‖ ≤ e₀)
    (ht : BlockTailsAtMost r tl G₂) (hCk : 0 ≤ Ck) (hc' : 0 ≤ c') (hJ : 0 < J)
    (hwalk : ∀ y w : inwardSubcube a₀ n x.1 m, ‖walkKernel (walkMatrix c (inwardSubcube a₀ n x.1 m)) s m₁ m₂ y w‖ ≤
      Ck * (1 + (supDist y.1 w.1 : ℝ))⁻¹ * Real.exp (-c' * supDist y.1 w.1 / J))
    (hG : ‖G₂‖ ≤ Gb)
    (hagr : ∀ y : inwardSubcube a₀ n x.1 m, (supDist y.1 x.1 : ℝ) ≤ L →
      ‖siteProj M (⟨y.1, inwardSubcube_subset x.1 hm y.2⟩ : cube a₀ n) * (G₁ - extendByZero G₂)‖ ≤ η ∧
      ‖(G₁ - extendByZero G₂) * siteProj M (⟨y.1, inwardSubcube_subset x.1 hm y.2⟩ : cube a₀ n)‖ ≤ η) :
    ∃ (Λ₂ : Finset (Fin 3 → ℤ)) (h : Λ₂ ⊆ cube a₀ n) (G₂ : Matrix (Λ₂ × Fin M) (Λ₂ × Fin M) ℂ)
      (K₂ : Matrix Λ₂ Λ₂ ℂ), ‖wt ω (twoRes G₂ (sg σ G₂) - K₂)‖ ≤ e₀ ∧ BlockTailsAtMost r tl G₂ ∧
      (∀ y w : Λ₂, r < (supDist y.1 w.1 : ℝ) → ‖K₂ y w‖ ≤ Ck * Real.exp (-c' * r / J)) ∧ ‖G₂‖ ≤ Gb ∧
      ∀ y : cube a₀ n, (supDist y.1 x.1 : ℝ) ≤ L →
        ‖siteProj M y * (G₁ - extendByZero G₂)‖ ≤ η ∧ ‖(G₁ - extendByZero G₂) * siteProj M y‖ ≤ η ∧
        ∀ w : cube a₀ n, (supDist y.1 w.1 : ℝ) ≤ r →
          ‖walkKernel (walkMatrix c (cube a₀ n)) s m₁ m₂ y w - ext h K₂ y w‖ ≤ 2 * (s ^ Lk / (1 - s)) := by
  have hL0 : (0 : ℝ) ≤ Lk := Nat.cast_nonneg _
  have hsn : ‖(s : ℂ)‖ = s := by rw [Complex.norm_real, Real.norm_of_nonneg hs0]
  have hin : ∀ v ∈ cube a₀ n, (supDist v x.1 : ℝ) ≤ (L + Lk) + 1 → v ∈ inwardSubcube a₀ n x.1 m := by
    intro v hv hvx
    refine mem_inwardSubcube_of_near hv ?_
    have : ((supDist v x.1 + 1 : ℕ) : ℝ) ≤ (((m + 1) / 2 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  refine ⟨_, inwardSubcube_subset x.1 hm, G₂, _, he, ht, fun y w hyw => far_entry_le
    (d := fun y w : inwardSubcube a₀ n x.1 m => supDist y.1 w.1) hCk hc' hJ hwalk y w hyw, hG, fun y hy => ?_⟩
  have hy' : y.1 ∈ inwardSubcube a₀ n x.1 m := hin y.1 y.2 (by linarith)
  obtain ⟨h1, h2⟩ := hagr ⟨y.1, hy'⟩ hy
  refine ⟨h1, h2, fun w _ => ?_⟩
  have hs : ‖(s : ℂ)‖ < ‖walkLambda m₁ m₂‖ := by rw [hsn]; linarith
  refine (norm_walkKernel_entry_sub_le (inwardSubcube_subset x.1 hm) c hc hdeg x.1 hin hs Lk le_rfl y w
    (mem_ball.2 hy)).trans ?_
  rw [hsn]
  exact loc_err_le hs0 hs1 hl Lk

/-- **The weighted error of the cube** for one sign `σ` and one weight `ω`, from the subcubes `Λₓ`. -/
theorem z0_wt (hM : 1 ≤ M) {a₀ : Fin 3 → ℤ} {n m : ℕ} (hm : m ≤ n) (c : Cond) (hc : ∀ x j, 0 ≤ c x j)
    (hdeg : ∀ x, c.degree x ≤ 1 / 2) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) {m₁ m₂ : ℂ} (hl : 1 ≤ ‖walkLambda m₁ m₂‖)
    (ω : (Fin 3 → ℤ) → ℂ) {Wt : ℝ} (hWt0 : 0 ≤ Wt) (hWt : ∀ y w : Fin 3 → ℤ, ‖ω (y - w)‖ ≤ Wt) (σ : Bool)
    (G₁ : Matrix (cube a₀ n × Fin M) (cube a₀ n × Fin M) ℂ) {L : ℕ} (hL : 0 < L) {r e₀ η tl tl₁ Ck c' J Gb : ℝ}
    (hrL : r ≤ L) (Lk : ℕ) (hρ : (L : ℝ) + Lk + 2 ≤ (((m + 1) / 2 : ℕ) : ℝ)) (he₀ : 0 ≤ e₀) (hη : 0 ≤ η)
    (htl : 0 ≤ tl) (htl₁0 : 0 ≤ tl₁) (hGb : 0 ≤ Gb) (hCk : 0 ≤ Ck) (hc' : 0 ≤ c') (hJ : 0 < J)
    (htl₁ : BlockTailsAtMost r tl₁ G₁)
    (hwalk₁ : ∀ y w : cube a₀ n, ‖walkKernel (walkMatrix c (cube a₀ n)) s m₁ m₂ y w‖ ≤
      Ck * (1 + (supDist y.1 w.1 : ℝ))⁻¹ * Real.exp (-c' * supDist y.1 w.1 / J))
    (G₂ : ∀ x : cube a₀ n, Matrix (inwardSubcube a₀ n x.1 m × Fin M) (inwardSubcube a₀ n x.1 m × Fin M) ℂ)
    (he : ∀ x, ‖wt ω (twoRes (G₂ x) (sg σ (G₂ x)) -
      walkKernel (walkMatrix c (inwardSubcube a₀ n x.1 m)) s m₁ m₂)‖ ≤ e₀)
    (ht : ∀ x, BlockTailsAtMost r tl (G₂ x))
    (hwalk : ∀ x : cube a₀ n, ∀ y w : inwardSubcube a₀ n x.1 m,
      ‖walkKernel (walkMatrix c (inwardSubcube a₀ n x.1 m)) s m₁ m₂ y w‖ ≤
        Ck * (1 + (supDist y.1 w.1 : ℝ))⁻¹ * Real.exp (-c' * supDist y.1 w.1 / J))
    (hG : ∀ x, ‖G₂ x‖ ≤ Gb)
    (hagr : ∀ x : cube a₀ n, ∀ y : inwardSubcube a₀ n x.1 m, (supDist y.1 x.1 : ℝ) ≤ L →
      ‖siteProj M (⟨y.1, inwardSubcube_subset x.1 hm y.2⟩ : cube a₀ n) * (G₁ - extendByZero (G₂ x))‖ ≤ η ∧
      ‖(G₁ - extendByZero (G₂ x)) * siteProj M (⟨y.1, inwardSubcube_subset x.1 hm y.2⟩ : cube a₀ n)‖ ≤ η) :
    ‖wt ω (twoRes G₁ (sg σ G₁) - walkKernel (walkMatrix c (cube a₀ n)) s m₁ m₂)‖ ≤
      √27 * ((e₀ + Wt * (Gb * tl + (cube a₀ n).card * (Ck * Real.exp (-c' * r / J)))) +
        (cube a₀ n).card * (Wt * (η * (2 * ‖G₁‖ + η) + 2 * (s ^ Lk / (1 - s))))) +
      Wt * (‖G₁‖ * tl₁ + (cube a₀ n).card * (Ck * Real.exp (-c' * r / J))) := by
  have hkf : 0 ≤ Ck * Real.exp (-c' * r / J) := mul_nonneg hCk (Real.exp_pos _).le
  have hηK : 0 ≤ 2 * (s ^ Lk / (1 - s)) := by
    have : 0 < 1 - s := by linarith
    positivity
  exact norm_wt_full_le hM a₀ hL hrL ω hWt0 hWt σ G₁ _ he₀ hη hηK htl₁0 htl hkf hGb htl₁
    (fun y w hyw => far_entry_le (d := fun y w : cube a₀ n => supDist y.1 w.1) hCk hc' hJ hwalk₁ y w hyw)
    fun x => loc_site hm c hc hdeg hs0 hs1 hl ω σ G₁ x Lk hρ (G₂ x) (he x) (ht x) hCk hc' hJ (hwalk x) (hG x)
      (hagr x)

/-- The bound of `z0_wt` with the weight bounded by `W` and `‖G₁‖ ≤ G_b`. -/
lemma z0_total {e₀ Wt W Gb tl card kf η G1 ηK tl₁ : ℝ} (hWt : 0 ≤ Wt) (hW : Wt ≤ W) (hGb : 0 ≤ Gb)
    (htl : 0 ≤ tl) (hcard : 0 ≤ card) (hkf : 0 ≤ kf) (hη : 0 ≤ η) (hG1 : 0 ≤ G1) (hG1b : G1 ≤ Gb) (hηK : 0 ≤ ηK)
    (htl₁ : 0 ≤ tl₁) :
    √27 * ((e₀ + Wt * (Gb * tl + card * kf)) + card * (Wt * (η * (2 * G1 + η) + ηK))) + Wt * (G1 * tl₁ + card * kf) ≤
      √27 * (e₀ + W * ((Gb * tl + card * kf) + card * (η * (2 * Gb + η) + ηK) + (Gb * tl₁ + card * kf))) := by
  have h27 : 1 ≤ √27 := Real.one_le_sqrt.2 (by norm_num)
  have hW0 : 0 ≤ W := hWt.trans hW
  have a1 : Wt * (Gb * tl + card * kf) ≤ W * (Gb * tl + card * kf) := mul_le_mul_of_nonneg_right hW (by positivity)
  have a2 : card * (Wt * (η * (2 * G1 + η) + ηK)) ≤ W * (card * (η * (2 * Gb + η) + ηK)) := by
    have : η * (2 * G1 + η) + ηK ≤ η * (2 * Gb + η) + ηK := by nlinarith
    calc card * (Wt * (η * (2 * G1 + η) + ηK)) ≤ card * (W * (η * (2 * Gb + η) + ηK)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hW this (by positivity) hW0) hcard
      _ = W * (card * (η * (2 * Gb + η) + ηK)) := by ring
  have a3 : Wt * (G1 * tl₁ + card * kf) ≤ W * (Gb * tl₁ + card * kf) :=
    mul_le_mul hW (by nlinarith) (by positivity) hW0
  have a4 : 0 ≤ W * (Gb * tl₁ + card * kf) := by positivity
  have a5 : W * (Gb * tl₁ + card * kf) ≤ √27 * (W * (Gb * tl₁ + card * kf)) := le_mul_of_one_le_left a4 h27
  have e : √27 * (e₀ + W * ((Gb * tl + card * kf) + card * (η * (2 * Gb + η) + ηK) + (Gb * tl₁ + card * kf))) =
      √27 * ((e₀ + W * (Gb * tl + card * kf)) + W * (card * (η * (2 * Gb + η) + ηK))) +
        √27 * (W * (Gb * tl₁ + card * kf)) := by ring
  rw [e]
  have h270 : 0 ≤ √27 := Real.sqrt_nonneg _
  have := mul_le_mul_of_nonneg_left (add_le_add (add_le_add_left a1 e₀) a2) h270
  linarith

/-- **The repeated error and the displacement errors of the cube at `z₀`**, from those of the subcubes. -/
theorem z0_quant (hM : 1 ≤ M) {a₀ : Fin 3 → ℤ} {n m L : ℕ} (hm : m ≤ n) {c : Cond} (hc : ∀ x j, 0 ≤ c x j)
    (hdeg : ∀ x, c.degree x ≤ 1 / 2) {J A E γ₄ Ck c' CN N' Nb e e₀ d₂ : ℝ} (hJ2 : 2 ≤ J) (hEA : |E| ≤ A) (hA : A < 2)
    (hκ : J ^ (-10 : ℝ) / (2 * √((4 - A ^ 2) / 64)) ≤ 1 / 2) (hL : 0 < L) (hrL : J ^ (1 + γ₄ / 5) ≤ (L : ℝ))
    (hρ : (L : ℝ) + L + 2 ≤ (((m + 1) / 2 : ℕ) : ℝ)) (hCk : 0 ≤ Ck) (hc'0 : 0 < c') (hCN : 0 ≤ CN)
    (hn1 : J ^ (90 : ℝ) ≤ n) (he₀ : 0 ≤ e₀) (hd₂ : 0 ≤ d₂)
    (hsmall : (n : ℝ) ^ (200 : ℕ) * ((J ^ (10 : ℝ) * (n : ℝ) ^ (-Nb) +
        (n : ℝ) ^ 3 * (Ck * Real.exp (-(c' * J ^ (γ₄ / 5))))) +
      (n : ℝ) ^ 3 * (CN * (n : ℝ) ^ (-N') * (2 * J ^ (10 : ℝ) + CN * (n : ℝ) ^ (-N')) +
        2 * ((1 - J ^ (-2 : ℝ)) ^ L / J ^ (-2 : ℝ))) +
      (J ^ (10 : ℝ) * ((n : ℝ) ^ (-Nb) + (n : ℝ) ^ 3 * (CN * (n : ℝ) ^ (-N'))) +
        (n : ℝ) ^ 3 * (Ck * Real.exp (-(c' * J ^ (γ₄ / 5)))))) ≤ e)
    (G₁ : Matrix (cube a₀ n × Fin M) (cube a₀ n × Fin M) ℂ)
    (G₂ : ∀ x : cube a₀ n, Matrix (inwardSubcube a₀ n x.1 m × Fin M) (inwardSubcube a₀ n x.1 m × Fin M) ℂ)
    (hG₁ : ‖G₁‖ ≤ J ^ (10 : ℝ)) (hG₂ : ∀ x, ‖G₂ x‖ ≤ J ^ (10 : ℝ))
    (ht : ∀ x, BlockTailsAtMost (J ^ (1 + γ₄ / 5)) ((n : ℝ) ^ (-Nb)) (G₂ x))
    (hpp : ∀ x, ‖twoRes (G₂ x) (G₂ x) - walkKernel (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J)
      (scStieltjes ⟨E, J ^ (-10 : ℝ)⟩) (scStieltjes ⟨E, J ^ (-10 : ℝ)⟩)‖ ≤ e₀)
    (hd : ∀ x k, displacementError (tauOf J) (J ^ (-10 : ℝ)) k (twoRes (G₂ x) (G₂ x)ᴴ)
      (walkKernel (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J) (scStieltjes ⟨E, J ^ (-10 : ℝ)⟩)
        (conj (scStieltjes ⟨E, J ^ (-10 : ℝ)⟩))) ≤ d₂)
    (hwalk : ∀ x : cube a₀ n, ∀ σ : Bool, ∀ y w : inwardSubcube a₀ n x.1 m,
      ‖(if σ then walkKernel (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J) (scStieltjes ⟨E, J ^ (-10 : ℝ)⟩)
          (scStieltjes ⟨E, J ^ (-10 : ℝ)⟩)
        else walkKernel (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J) (scStieltjes ⟨E, J ^ (-10 : ℝ)⟩)
          (conj (scStieltjes ⟨E, J ^ (-10 : ℝ)⟩))) y w‖ ≤
        Ck * (1 + (supDist y.1 w.1 : ℝ))⁻¹ * Real.exp (-c' * supDist y.1 w.1 / J))
    (hwalk₁ : ∀ σ : Bool, ∀ y w : cube a₀ n,
      ‖(if σ then walkKernel (walkMatrix c (cube a₀ n)) (timeOf J) (scStieltjes ⟨E, J ^ (-10 : ℝ)⟩)
          (scStieltjes ⟨E, J ^ (-10 : ℝ)⟩)
        else walkKernel (walkMatrix c (cube a₀ n)) (timeOf J) (scStieltjes ⟨E, J ^ (-10 : ℝ)⟩)
          (conj (scStieltjes ⟨E, J ^ (-10 : ℝ)⟩))) y w‖ ≤
        Ck * (1 + (supDist y.1 w.1 : ℝ))⁻¹ * Real.exp (-c' * supDist y.1 w.1 / J))
    (hagr : ∀ x : cube a₀ n, ∀ y : inwardSubcube a₀ n x.1 m, (supDist y.1 x.1 : ℝ) ≤ L →
      ‖siteProj M (⟨y.1, inwardSubcube_subset x.1 hm y.2⟩ : cube a₀ n) * (G₁ - extendByZero (G₂ x))‖ ≤
        CN * (n : ℝ) ^ (-N') ∧
      ‖(G₁ - extendByZero (G₂ x)) * siteProj M (⟨y.1, inwardSubcube_subset x.1 hm y.2⟩ : cube a₀ n)‖ ≤
        CN * (n : ℝ) ^ (-N')) :
    ‖twoRes G₁ G₁ - walkKernel (walkMatrix c (cube a₀ n)) (timeOf J) (scStieltjes ⟨E, J ^ (-10 : ℝ)⟩)
      (scStieltjes ⟨E, J ^ (-10 : ℝ)⟩)‖ ≤ √27 * (e₀ + e) ∧
    ∀ k, displacementError (tauOf J) (J ^ (-10 : ℝ)) k (twoRes G₁ G₁ᴴ)
      (walkKernel (walkMatrix c (cube a₀ n)) (timeOf J) (scStieltjes ⟨E, J ^ (-10 : ℝ)⟩)
        (conj (scStieltjes ⟨E, J ^ (-10 : ℝ)⟩))) ≤ √27 * (d₂ + e) := by
  have hJ0 : 0 < J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  have hτ0 : 0 < tauOf J := Real.rpow_pos_of_pos hJ0 _
  have hτ1 : tauOf J ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num)
  have hst : timeOf J = 1 - tauOf J := rfl
  have hs0 : 0 ≤ timeOf J := by rw [hst]; linarith
  have hs1 : timeOf J < 1 := by rw [hst]; linarith
  have hη0 : 0 < J ^ (-10 : ℝ) := Real.rpow_pos_of_pos hJ0 _
  have hη1 : J ^ (-10 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num)
  obtain ⟨hl1, hl2⟩ := one_le_norm_walkLambda_upper hEA hA hη0 hη1 hκ
  have hJ90 : (1 : ℝ) ≤ J ^ (90 : ℝ) := Real.one_le_rpow hJ1 (by norm_num)
  have hn1' : (1 : ℝ) ≤ n := hJ90.trans hn1
  have hn0 : (0 : ℝ) < n := by linarith
  set η := CN * (n : ℝ) ^ (-N') with hηdef
  have hη : 0 ≤ η := mul_nonneg hCN (Real.rpow_nonneg hn0.le _)
  have hNb : 0 ≤ (n : ℝ) ^ (-Nb) := Real.rpow_nonneg hn0.le _
  have hcard : ((cube a₀ n).card : ℝ) = (n : ℝ) ^ 3 := by
    rw [QD.Lib.PersistShared.card_cube ⟨a₀, rfl⟩]; push_cast; ring
  have hkf : Real.exp (-c' * J ^ (1 + γ₄ / 5) / J) = Real.exp (-(c' * J ^ (γ₄ / 5))) := by
    congr 1; rw [Real.rpow_add hJ0, Real.rpow_one]; field_simp
  have hsL : timeOf J ^ L / (1 - timeOf J) = (1 - J ^ (-2 : ℝ)) ^ L / J ^ (-2 : ℝ) := by
    rw [hst, sub_sub_cancel]; rfl
  have hJ10 : (0 : ℝ) ≤ J ^ (10 : ℝ) := by positivity
  have hrL' : J ^ (1 + γ₄ / 5) ≤ ((L : ℕ) : ℝ) := hrL
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hρ' : ((L : ℕ) : ℝ) + (L : ℕ) + 2 ≤ (((m + 1) / 2 : ℕ) : ℝ) := hρ
  -- the tails of the cube
  have htl₁ : BlockTailsAtMost (J ^ (1 + γ₄ / 5)) ((n : ℝ) ^ (-Nb) + (cube a₀ n).card * η) G₁ :=
    blockTails_of_sub hNb hη G₁ fun y => ⟨_, inwardSubcube_subset y.1 hm, G₂ y, ht y, by
      have hy : y.1 ∈ inwardSubcube a₀ n y.1 m := mem_inwardSubcube_of_near y.2 (by
        have : ((supDist y.1 y.1 + 1 : ℕ) : ℝ) ≤ (((m + 1) / 2 : ℕ) : ℝ) := by
          rw [QD.Lib.Walk.supDist_self]; push_cast; linarith
        exact_mod_cast this)
      have h := hagr y ⟨y.1, hy⟩ (by rw [QD.Lib.Walk.supDist_self, Nat.cast_zero]; positivity)
      exact ⟨h.1, h.2⟩⟩
  have htl₁0 : 0 ≤ (n : ℝ) ^ (-Nb) + (cube a₀ n).card * η := add_nonneg hNb (mul_nonneg (Nat.cast_nonneg _) hη)
  have hkf0 : 0 ≤ Ck * Real.exp (-(c' * J ^ (γ₄ / 5))) := mul_nonneg hCk (Real.exp_pos _).le
  have hηK : 0 ≤ 2 * ((1 - J ^ (-2 : ℝ)) ^ L / J ^ (-2 : ℝ)) := by
    have h2 : J ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num)
    have : (0 : ℝ) ≤ 1 - J ^ (-2 : ℝ) := by linarith
    positivity
  -- the repeated error
  have hpp1 := z0_wt hM hm c hc hdeg hs0 hs1 hl1 (fun _ => 1) zero_le_one (fun _ _ => by rw [norm_one]) true G₁ hL
    hrL' L hρ' he₀ hη hNb htl₁0 hJ10 hCk hc'0.le hJ0 htl₁ (fun y w => by simpa using hwalk₁ true y w) G₂
    (fun x => by simpa only [wt_one, sg, ite_true] using hpp x) ht (fun x y w => by simpa using hwalk x true y w)
    hG₂ hagr
  rw [wt_one] at hpp1
  simp only [sg, ite_true] at hpp1
  rw [hkf, hsL, hcard] at hpp1
  rw [hcard] at htl₁0
  have hW200 : (1 : ℝ) ≤ (n : ℝ) ^ (200 : ℕ) := one_le_pow₀ hn1'
  refine ⟨hpp1.trans ((z0_total zero_le_one hW200 hJ10 hNb (by positivity) hkf0 hη (norm_nonneg _) hG₁ hηK
    htl₁0).trans ?_), fun k => ?_⟩
  · exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hsmall) (Real.sqrt_nonneg _)
  -- the displacement errors
  have hh := height_facts hJ2
  have hh0 : 0 < heightLength (tauOf J) (J ^ (-10 : ℝ)) := by linarith [hh.1]
  have hRc : ∀ y w : cube a₀ n, |y.1 k - w.1 k| ≤ (n : ℤ) := by
    intro y w
    have hy := (mem_cube_iff.1 y.2) k
    have hw := (mem_cube_iff.1 w.2) k
    rw [abs_le]; constructor <;> linarith [hy.1, hy.2, hw.1, hw.2]
  set h := heightLength (tauOf J) (J ^ (-10 : ℝ)) with hhdef
  have hWt0 : 0 ≤ ((n : ℝ) / h) ^ Numbers.displacementPower := by positivity
  have hWt : ((n : ℝ) / h) ^ Numbers.displacementPower ≤ (n : ℝ) ^ (200 : ℕ) :=
    pow_le_pow_left₀ (div_nonneg hn0.le hh0.le) (div_le_self hn0.le hh.1) _
  have hsub : ∀ x : cube a₀ n, ‖wt (dispW h k n) (twoRes (G₂ x) (sg false (G₂ x)) -
      walkKernel (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J) (scStieltjes ⟨E, J ^ (-10 : ℝ)⟩)
        (conj (scStieltjes ⟨E, J ^ (-10 : ℝ)⟩)))‖ ≤ h ^ (2 : ℝ) * d₂ := fun x => by
    have e1 := displacementError_eq (τ := tauOf J) (η := J ^ (-10 : ℝ)) k (coord_sub_le_inward hm x.1 k)
      (twoRes (G₂ x) (G₂ x)ᴴ) (walkKernel (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J)
        (scStieltjes ⟨E, J ^ (-10 : ℝ)⟩) (conj (scStieltjes ⟨E, J ^ (-10 : ℝ)⟩)))
    have h2 := hd x k
    rw [e1] at h2
    have hh2 : 0 < h ^ (2 : ℝ) := Real.rpow_pos_of_pos hh0 _
    have hinv : h ^ (2 : ℝ) * h ^ (-2 : ℝ) = 1 := by
      rw [← Real.rpow_add hh0]; norm_num
    simp only [sg, Bool.false_eq_true, ite_false]
    calc _ = h ^ (2 : ℝ) * (h ^ (-2 : ℝ) * ‖wt (dispW h k n) (twoRes (G₂ x) (G₂ x)ᴴ -
          walkKernel (walkMatrix c (inwardSubcube a₀ n x.1 m)) (timeOf J) (scStieltjes ⟨E, J ^ (-10 : ℝ)⟩)
            (conj (scStieltjes ⟨E, J ^ (-10 : ℝ)⟩)))‖) := by rw [← mul_assoc, hinv, one_mul]
      _ ≤ h ^ (2 : ℝ) * d₂ := mul_le_mul_of_nonneg_left h2 hh2.le
  have hdisp := z0_wt hM hm c hc hdeg hs0 hs1 hl2 (dispW h k n) hWt0 (fun y w => by
      have := norm_dispW_le hh0 k n (y - w); push_cast at this; exact this) false G₁ hL hrL' L hρ'
    (by positivity) hη hNb htl₁0 hJ10 hCk hc'0.le hJ0 (by rw [hcard] at htl₁; exact htl₁)
    (fun y w => by simpa using hwalk₁ false y w) G₂ hsub ht (fun x y w => by simpa using hwalk x false y w) hG₂ hagr
  simp only [sg, Bool.false_eq_true, ite_false] at hdisp
  rw [hkf, hsL, hcard] at hdisp
  rw [displacementError_eq k hRc]
  have hT := (hdisp.trans (z0_total hWt0 hWt hJ10 hNb (by positivity) hkf0 hη (norm_nonneg _) hG₁
    hηK htl₁0)).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hsmall) (Real.sqrt_nonneg _))
  have hhm : h ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hh.1 (by norm_num)
  have hhm0 : 0 ≤ h ^ (-2 : ℝ) := Real.rpow_nonneg hh0.le _
  have hinv : h ^ (-2 : ℝ) * h ^ (2 : ℝ) = 1 := by
    rw [← Real.rpow_add hh0]; norm_num
  have he : 0 ≤ e := le_trans (by positivity) hsmall
  calc h ^ (-2 : ℝ) * _ ≤ h ^ (-2 : ℝ) * (√27 * (h ^ (2 : ℝ) * d₂ + e)) := mul_le_mul_of_nonneg_left hT hhm0
    _ = √27 * (d₂ + h ^ (-2 : ℝ) * e) := by
        have : h ^ (-2 : ℝ) * (√27 * (h ^ (2 : ℝ) * d₂ + e)) =
            √27 * ((h ^ (-2 : ℝ) * h ^ (2 : ℝ)) * d₂ + h ^ (-2 : ℝ) * e) := by ring
        rw [this, hinv, one_mul]
    _ ≤ √27 * (d₂ + e) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_of_le_one_left he hhm)) (Real.sqrt_nonneg _)

end QD.M9Full
