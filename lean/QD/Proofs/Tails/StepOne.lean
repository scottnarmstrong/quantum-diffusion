module

public import QD.Proofs.Tails.StepOneDet

/-!
# Proposition 20.1, Step 1: the spatial tails

Outside an event of probability `C r^{-D}`, simultaneously for the profiles of the list,
admissible `E, δ` with `r^{-2} ≤ δ ≤ 1`, sites `|x₀| ≤ C₀ r` and times `|t| ≤ T`:
`∑_{|x-x₀|>r^{1+ε}} (1 + |x-x₀|/r)^m ‖(e^{-ir²tH}F(H))_{xx₀}‖²_HS ≤ δ r^{-N}`.
On each annulus `R_j < |x - x₀| ≤ 2R_j`, `R_j = 2^j r^{1+ε}`, the sum is at most `c δ r^{-N}(r/R_j)^{m+1}`: at the points of a
mesh of spacing `(rR_j)^{-b}` by Markov's inequality and (20.6) at radius `R_j/4`, everywhere by interpolation;
the union bound runs over the annuli, the sites, the mesh and the list. The proof works at every real `r` (no passage through
integers is needed: the event depends on `r` only).
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff ENNReal

namespace QD.Tails

variable {M : ℕ}

/-- The union bound over two finite sets and the annuli. -/
lemma measure_union_three {Ω α β : Type*} [MeasurableSpace Ω] (P : Measure Ω) (s₁ : Finset α) (s₂ : Finset β)
    (Bs : α → β → ℕ → Set Ω) {g : ℕ → ℝ} (hg0 : ∀ j, 0 ≤ g j) (hgs : Summable g)
    (hB : ∀ a ∈ s₁, ∀ b ∈ s₂, ∀ j, P (Bs a b j) ≤ ENNReal.ofReal (g j)) :
    P (⋃ a ∈ s₁, ⋃ b ∈ s₂, ⋃ j, Bs a b j) ≤ ENNReal.ofReal (s₁.card * (s₂.card * ∑' j, g j)) := by
  have hG0 : 0 ≤ ∑' j, g j := tsum_nonneg hg0
  have h1 : ∀ a ∈ s₁, ∀ b ∈ s₂, P (⋃ j, Bs a b j) ≤ ENNReal.ofReal (∑' j, g j) := by
    intro a ha b hb
    refine (measure_iUnion_le _).trans ?_
    rw [ENNReal.ofReal_tsum_of_nonneg hg0 hgs]
    exact ENNReal.tsum_le_tsum fun j => hB a ha b hb j
  have h2 : ∀ a ∈ s₁, P (⋃ b ∈ s₂, ⋃ j, Bs a b j) ≤ ENNReal.ofReal (s₂.card * ∑' j, g j) := by
    intro a ha
    refine (measure_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_sum fun b hb => h1 a ha b hb).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  refine (measure_biUnion_finset_le _ _).trans ?_
  refine (Finset.sum_le_sum fun a ha => h2 a ha).trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg s₁.card), ENNReal.ofReal_natCast]

/-- **Step 1** (proof of Proposition 20.1). -/
theorem step_one (hAlg : UnboundedSpectral.BorelCalculusAlgebra.Stmt) (hM : 0 < M) {L : List (ℝ → ℝ)} {Lb : ℝ}
    (hLb : 0 ≤ Lb) (hL : ∀ χ ∈ L, ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ Set.Icc (-Lb) Lb) {K₀ K₁ : ℝ}
    (hK₀ : ∀ χ ∈ L, ∀ θ, |χ θ| ≤ K₀) (hK₁ : ∀ χ ∈ L, ∀ θ, |iteratedDeriv 1 χ θ| ≤ K₁)
    (hK₁0 : 0 ≤ K₁) {margin T C₀ ε m N D : ℝ} (hm : 0 < margin) (hT : 0 ≤ T) (hC₀ : 0 ≤ C₀) (hε : 0 < ε)
    (hm0 : 0 ≤ m) {k b : ℕ} (hb : 1 ≤ b) (hb1 : m + 1 ≤ 2 * b) (hb2 : N + 7 ≤ 4 * b)
    (hκ : 1 ≤ (2 * k : ℝ) - m - 1 - 3 * b) (hkD : 6 * b + N + 4 + D ≤ ε * ((2 * k : ℝ) - m - 1 - 3 * b))
    {Ct : ℝ} (hCt : 0 ≤ Ct) :
    ∃ C₁ r₁ : ℝ, ∀ r, r₁ ≤ r → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Φf : Ω → (ℝ → ℂ) → Hil M →L[ℂ] Hil M), TailHyp P Φf L margin k Ct →
      ∃ B : Set Ω, P B ≤ ENNReal.ofReal (C₁ * r ^ (-D)) ∧ ∀ w ∉ B, ∀ A : Hil M →ₗ.[ℂ] Hil M,
        UnboundedSpectral.IsBorelCalculus A (Φf w) → ∀ χ ∈ L, ∀ E δ : ℝ, IsAdmissibleCenter margin χ E δ →
        r ^ (-2 : ℝ) ≤ δ → δ ≤ 1 → ∀ x₀ : Site, Site.norm x₀ ≤ C₀ * r → ∀ t : ℝ, |t| ≤ T →
          Summable (fun x => if r ^ (1 + ε) < Site.norm (x - x₀) then
              (1 + Site.norm (x - x₀) / r) ^ m *
                hsNorm (siteBlock M (evol (Φf w) (r ^ 2 * t) ∘L Φf w (filterFn χ E δ)) x x₀) ^ 2 else 0) ∧
          ∑' x, (if r ^ (1 + ε) < Site.norm (x - x₀) then
              (1 + Site.norm (x - x₀) / r) ^ m *
                hsNorm (siteBlock M (evol (Φf w) (r ^ 2 * t) ∘L Φf w (filterFn χ E δ)) x x₀) ^ 2 else 0) ≤
            δ * r ^ (-N) := by
  classical
  set c : ℝ := 1 / (2 * 3 ^ m) with hc
  have hc0 : 0 < c := by positivity
  set T₁ : ℝ := max T 1 with hT₁
  set Llip : ℝ := K₁ * (Lb + 1) + 2 * K₀ with hLlip
  set Kpt : ℝ := M * Ct / (c / 8) * (√T₁ * (4 * √T₁) ^ (2 * k)) with hKpt
  have hKpt0 : 0 ≤ Kpt := by positivity
  set B₁ : ℝ := 3 + Lb + T with hB₁
  set κ : ℝ := (2 * k : ℝ) - m - 1 - 3 * b with hκdef
  set G : ℝ := (2 * B₁ + 2) ^ 3 * Kpt with hG
  have hG0 : 0 ≤ G := by positivity
  refine ⟨L.length * (2 * C₀ + 3) ^ 3 * (2 * G), max 4 (4 * M * Llip ^ 2 / c), ?_⟩
  intro r hr Ω _ P _ Φf hTH
  have hr4 : 4 ≤ r := (le_max_left _ _).trans hr
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have hrc : 4 * M * Llip ^ 2 / c ≤ r := (le_max_right _ _).trans hr
  set R₀ : ℝ := r ^ (1 + ε) with hR₀
  have hR₀r : r ≤ R₀ := by
    calc r = r ^ (1 : ℝ) := (Real.rpow_one r).symm
      _ ≤ R₀ := Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)
  -- the threshold on the annulus `j` and the bound at one point
  set X : ℕ → ℝ := fun j => r ^ (-N) * yj r ε j ^ (m + 1) with hX
  have hX0 : ∀ j, 0 < X j := fun j => by have := yj_pos hr0 ε j; positivity
  set ptb : ℕ → ℝ := fun j => Kpt * (r ^ (N + 1) * yj r ε j ^ ((2 * k : ℝ) - m - 1)) with hptb
  have key : ∀ (χ : ℝ → ℝ) (x₀ : Site) (j : ℕ), ∃ (rep : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (Bs : Set Ω),
      P Bs ≤ ((meshBox 3 (hj r ε b j) B₁).card : ℝ≥0∞) * ENNReal.ofReal (ptb j) ∧
      (χ ∈ L → ∀ p ∈ admSet margin χ Lb T r, rep p ∈ admSet margin χ Lb T r ∧
        meshIdx (hj r ε b j) (coords (rep p)) = meshIdx (hj r ε b j) (coords p) ∧
        {w | c / 8 * (rep p).2.1 * X j < shellSum (Φf w) χ r ε x₀ j (rep p)} ⊆ Bs) := by
    intro χ x₀ j
    by_cases hχ : χ ∈ L
    · have hh0 := hj_pos hr0 ε b j
      have hbad : ∀ p ∈ admSet margin χ Lb T r,
          P {w | c / 8 * p.2.1 * X j < shellSum (Φf w) χ r ε x₀ j p} ≤ ENNReal.ofReal (ptb j) := by
        intro p hp
        obtain ⟨hadm, hδ, hδ1, ht, -⟩ := hp
        have hδ0 : 0 < p.2.1 := lt_of_lt_of_le (by positivity) hδ
        set R : ℝ := 2 ^ j * R₀ / 4 with hR
        have hR4 : 4 * R = 2 ^ j * R₀ := by rw [hR]; ring
        have hR1 : 1 ≤ R := by
          have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
          rw [hR, le_div_iff₀ (by norm_num)]
          linarith [mul_le_mul this (hr4.trans hR₀r) (by norm_num) (by positivity)]
        obtain ⟨hint, hbd⟩ := hTH χ hχ p.1 p.2.1 hadm hδ0 hδ1 (r ^ 2 * p.2.2) x₀ R hR1
        have ha : 0 < c / 8 * p.2.1 * X j := by have := hX0 j; positivity
        refine (shell_markov hM (fun w => colOp (Φf w) χ p.1 p.2.1 r p.2.2) x₀ R₀ j hR4 hint hbd ha).trans ?_
        refine ENNReal.ofReal_le_ofReal ?_
        have hy0 := yj_pos hr0 ε j
        have hRy : 4 * R * yj r ε j = r := by
          rw [hR4, yj, hR₀]
          field_simp
        have hu : |r ^ 2 * p.2.2| ≤ r ^ 2 * T := by
          rw [abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left ht (by positivity)
        have := pt_numeric (Mr := M) (k := k) (m := m) (N := N) (Nat.cast_nonneg M) hCt hδ0 (by positivity : 0 < c / 8)
          hr1 hu hδ hy0 hRy
        exact this
      obtain ⟨rep, Bs, hPB, hrep⟩ := mesh_union P (admSet margin χ Lb T r)
        (fun p => meshIdx (hj r ε b j) (coords p)) (meshBox 3 (hj r ε b j) B₁)
        (fun p hp => meshIdx_mem hh0 (coords_bound (by linarith [hp.2.2.2.2]) (by
          rw [abs_of_nonneg (le_trans (by positivity) hp.2.1)]; linarith [hp.2.2.1])
          (by linarith [hp.2.2.2.1]))) _ hbad
      exact ⟨rep, Bs, hPB, fun _ => hrep⟩
    · exact ⟨id, ∅, by simp, fun h => absurd h hχ⟩
  choose rep Bs hBs using key
  refine ⟨⋃ χ ∈ L.toFinset, ⋃ x₀ ∈ siteBox (C₀ * r), ⋃ j, Bs χ x₀ j, ?_, ?_⟩
  · -- the probability of the union
    set g : ℕ → ℝ := fun j => G * r ^ (6 * b + N + 1 - ε * κ) * (1 / 2) ^ j with hg
    have hg0 : ∀ j, 0 ≤ g j := fun j => by positivity
    have hgs : Summable g := summable_geometric_two.mul_left _
    have hgsum : ∑' j, g j = 2 * G * r ^ (6 * b + N + 1 - ε * κ) := by
      rw [hg, tsum_mul_left, tsum_geometric_two]
      ring
    have hPj : ∀ χ ∈ L.toFinset, ∀ x₀ ∈ siteBox (C₀ * r), ∀ j, P (Bs χ x₀ j) ≤ ENNReal.ofReal (g j) := by
      intro χ _ x₀ _ j
      refine (hBs χ x₀ j).1.trans ?_
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hcard := card_mesh_le (B := B₁) j hr1 hε.le hb (by positivity)
      have hterm := shell_term_le (ε := ε) (m := m) (N := N) (b := b) (k := k) j hr1 hKpt0 hκ
      calc ((meshBox 3 (hj r ε b j) B₁).card : ℝ) * ptb j
          ≤ (2 * B₁ + 2) ^ 3 * (r ^ 2 / yj r ε j) ^ (3 * b) * ptb j :=
            mul_le_mul_of_nonneg_right hcard (by have := yj_pos hr0 ε j; positivity)
        _ = (2 * B₁ + 2) ^ 3 * ((r ^ 2 / yj r ε j) ^ (3 * b) * ptb j) := by ring
        _ ≤ (2 * B₁ + 2) ^ 3 * (Kpt * r ^ (6 * b + N + 1 - ε * κ) * (1 / 2) ^ j) :=
            mul_le_mul_of_nonneg_left hterm (by positivity)
        _ = g j := by rw [hg, hG]; ring
    refine (measure_union_three P _ _ Bs hg0 hgs hPj).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hgsum]
    have hcardL : ((L.toFinset.card : ℕ) : ℝ) ≤ L.length := by exact_mod_cast List.toFinset_card_le L
    have hcardS := card_siteBox_le (by positivity : 0 ≤ C₀ * r)
    have hS3 : (2 * (C₀ * r) + 3) ^ 3 ≤ (2 * C₀ + 3) ^ 3 * r ^ 3 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) 3
    have hpow : r ^ (3 : ℝ) * r ^ (6 * b + N + 1 - ε * κ) ≤ r ^ (-D) := by
      rw [← Real.rpow_add hr0]
      exact Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)
    have hr3 : r ^ 3 = r ^ (3 : ℝ) := by norm_cast
    have hE0 : 0 ≤ 2 * G * r ^ (6 * b + N + 1 - ε * κ) := by positivity
    calc (L.toFinset.card : ℝ) * ((siteBox (C₀ * r)).card * (2 * G * r ^ (6 * b + N + 1 - ε * κ)))
        ≤ L.length * ((2 * C₀ + 3) ^ 3 * r ^ 3 * (2 * G * r ^ (6 * b + N + 1 - ε * κ))) := by
          gcongr
          exact hcardS.trans hS3
      _ = L.length * (2 * C₀ + 3) ^ 3 * (2 * G) * (r ^ (3 : ℝ) * r ^ (6 * b + N + 1 - ε * κ)) := by
          rw [hr3]; ring
      _ ≤ L.length * (2 * C₀ + 3) ^ 3 * (2 * G) * r ^ (-D) := by gcongr
  · -- the estimate outside the union
    intro w hw A hΦ χ hχ E δ hadm hδ hδ1 x₀ hx₀ t ht
    have hδ0 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
    obtain ⟨hχs, hsupp⟩ := hL χ hχ
    by_cases hz : ∀ θ, χ θ = 0
    · have h0 : evol (Φf w) (r ^ 2 * t) ∘L Φf w (filterFn χ E δ) = 0 := colOp_zero hAlg hΦ hz E δ r t
      have ha : (fun x => if r ^ (1 + ε) < Site.norm (x - x₀) then (1 + Site.norm (x - x₀) / r) ^ m *
          hsNorm (siteBlock M (evol (Φf w) (r ^ 2 * t) ∘L Φf w (filterFn χ E δ)) x x₀) ^ 2 else 0) = fun _ => 0 := by
        funext x
        rw [h0]
        have := colSq_zero (M := M) x₀ x
        unfold colSq at this
        rw [this, mul_zero, ite_self]
      rw [ha, tsum_zero]
      exact ⟨summable_zero, by positivity⟩
    push Not at hz
    obtain ⟨θ, hθ⟩ := hz
    have hE := abs_le_of_adm hsupp hθ hadm hm.le hδ0.le hδ1
    set p : ℝ × ℝ × ℝ := (E, δ, t) with hp
    have hpS : p ∈ admSet margin χ Lb T r := ⟨hadm, hδ, hδ1, ht, hE⟩
    have hx₀S : x₀ ∈ siteBox (C₀ * r) := mem_siteBox hx₀
    have hχS : χ ∈ L.toFinset := List.mem_toFinset.2 hχ
    have hshell : ∀ j, shellSum (Φf w) χ r ε x₀ j p ≤ c * δ * X j := by
      intro j
      obtain ⟨hrepS, hrepI, hrepB⟩ := (hBs χ x₀ j).2 hχ p hpS
      have hwj : w ∉ Bs χ x₀ j := fun h => hw (Set.mem_biUnion hχS (Set.mem_biUnion hx₀S (Set.mem_iUnion.2 ⟨j, h⟩)))
      have hs' : shellSum (Φf w) χ r ε x₀ j (rep χ x₀ j p) ≤ c / 8 * (rep χ x₀ j p).2.1 * X j := by
        by_contra hcon
        push Not at hcon
        exact hwj (hrepB hcon)
      have hh0 := hj_pos hr0 ε b j
      have hclose := coords_close hh0 hrepI.symm
      have hnum := interp_numeric (Llip := Llip) (Mr := M) (m := m) (N := N) j hr1 hε.le hc0 hb1 hb2 hrc hδ
      exact shellSum_interp hAlg hΦ hχs (hK₀ χ hχ) (hK₁ χ hχ) hsupp hK₁0 hLb hm.le hr0 hc0.le (hX0 j).le
        (hj_le hr1 hε.le hb j) x₀ j hpS hrepS hclose hs' hnum
    have htail := tail_of_shells (colSq (colOp (Φf w) χ E δ r t) x₀) (distTo x₀) (colSq_nonneg _ x₀)
      (colSq_summable _ x₀) (by positivity : 0 < R₀) hr0 hR₀r hm0 (by positivity : 0 ≤ c * δ * r ^ (-N))
      (fun j => by
        have := hshell j
        unfold shellSum at this
        refine this.trans (le_of_eq ?_)
        rw [hX]
        dsimp only
        rw [yj]
        ring)
    have e : 2 * 3 ^ m * (c * δ * r ^ (-N)) = δ * r ^ (-N) := by
      rw [hc]
      field_simp
    rw [e] at htail
    exact htail

end QD.Tails
