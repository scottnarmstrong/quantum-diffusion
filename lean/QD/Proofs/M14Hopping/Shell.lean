module

public import QD.Proofs.M14Hopping.Column
public import QD.Proofs.M14Hopping.Net
public import QD.Proofs.M14Hopping.Numeric

/-!
# Lemma 19.7: one shell and one form

For the hopping block `H_{ab}` from the shell `σ` to the next one and a form `C H` independent of it, the lower bound
`⟨H_{ab}u, C H_{ab}u⟩ ≥ J^{-2ν₅}` holds for all unit inputs outside a set of small probability (`shell_lemma`), given the norm
bounds on `H_{ab}` and `C` and frames of `C` on the neighbours of every set of sites of the shell.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexOrder ENNReal
open QD.Lib.ComplexQuadForm

namespace QD.M14Hopping

variable {ι σ T Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] [Fintype T] [DecidableEq T]
  [MeasurableSpace Ω] {M : ℕ}

/-- **One shell.** -/
lemma shell_lemma (hGB : QD.GaussBallClaim.Stmt) {P : Measure Ω} (H : Ω → Matrix ι ι ℂ) (hHm : AEMeasurable H P)
    (sd : ι → ι → ℝ) (hlaw : P.map H = gaussMatLaw sd) {a : T → ι} {b : σ × Fin M → ι} (ha : Function.Injective a)
    (hb : Function.Injective b) (hab : ∀ r c, a r ≠ b c) {S : Finset (ι × ι)} (hS : ∀ p q, (p, q) ∈ S → (q, p) ∈ S)
    (hSab : ∀ r c, (a r, b c) ∈ S) {C : Matrix ι ι ℂ → Matrix T T ℂ} (hCm : Measurable C)
    (hCS : ∀ H' H, C (QD.Lib.Resample.mixSet S H' H) = C H) {J νe ν₀ ν₅ D' cstar : ℝ} {K : ℕ} (hJ : 1 ≤ J)
    (hνe : 0 < νe) (hν₀ : 200 * νe ≤ ν₀) (hν₅ : ν₀ * (100 * (K + 1)) ^ (K + 1) = ν₅ / 4) (hM : 1 ≤ M)
    (hD : D' ≤ M * ν₀) (hc : 0 < cstar) (hX : 8 * Real.exp 1 / cstar + 9 + 8 * (K + 2) ≤ J ^ νe)
    (hσ : Fintype.card σ ≤ K) (Kset : Finset σ → Finset T)
    (hadj : ∀ A, ∀ r ∈ Kset A, ∃ x ∈ A, ∀ o, cstar / (2 * M) ≤ sd (a r) (b (x, o)) ^ 2) (Q : Ω → Prop)
    (hQ : ∀ ω, Q ω → (C (H ω)).PosSemidef ∧ ∀ A : Finset σ, A.Nonempty →
      HasFrame (C (H ω)) (Kset A) (A.card * M + (3 * M + 3) / 4) (J ^ (-νe))) :
    ∃ Bad : Set Ω, P Bad ≤ ENNReal.ofReal ((K + 1) * 2 ^ K * J ^ (-D')) ∧
      ∀ ω ∉ Bad, Q ω → matOpNorm (C (H ω)) ≤ J ^ (3 * νe) →
        (∀ y, ∑ r, ‖((H ω).submatrix a b *ᵥ y) r‖ ^ 2 ≤ (J ^ νe) ^ 2 * ∑ p, ‖y p‖ ^ 2) →
        ∀ u : σ × Fin M → ℂ, ∑ p, ‖u p‖ ^ 2 = 1 → J ^ (-(2 * ν₅)) ≤ qf (C (H ω)) ((H ω).submatrix a b *ᵥ u) := by
  classical
  have hJ0 : 0 < J := by linarith
  set R : ℝ := 100 * (K + 1) with hR
  have hR1 : 1 ≤ R := by
    have : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    linarith
  have hν₀0 : 0 < ν₀ := by linarith
  set ν : ℕ → ℝ := fun i => ν₀ * R ^ i with hν
  have hν0 : ∀ i, ν₀ ≤ ν i := fun i => le_mul_of_one_le_right hν₀0.le (one_le_pow₀ hR1)
  have hνsucc : ∀ i, ν (i + 1) = R * ν i := fun i => by
    simp only [hν, pow_succ]
    ring
  set θ : ℕ → ℝ := fun i => J ^ (-ν i) with hθ
  have hθ0 : ∀ i, 0 < θ i := fun i => Real.rpow_pos_of_pos hJ0 _
  have hanti : Antitone θ := fun i j hij => by
    refine Real.rpow_le_rpow_of_exponent_le hJ (neg_le_neg ?_)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR1 hij) hν₀0.le
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hce : 0 ≤ 8 * Real.exp 1 / cstar := by positivity
  have hXpos : 0 < J ^ νe := Real.rpow_pos_of_pos hJ0 _
  have hinv : ∀ t : ℝ, νe ≤ t → J ^ (-t) ≤ (J ^ νe)⁻¹ := fun t ht => by
    rw [← Real.rpow_neg hJ0.le]
    exact Real.rpow_le_rpow_of_exponent_le hJ (neg_le_neg ht)
  have h34 : ∀ i, (K : ℝ) * θ (i + 1) ^ 2 ≤ 3 / 4 := by
    intro i
    have h1 : θ (i + 1) ≤ (J ^ νe)⁻¹ := hinv _ (le_trans (by linarith) (hν0 _))
    have h2 : (J ^ νe)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have h3 : θ (i + 1) ^ 2 ≤ (J ^ νe)⁻¹ := by
      rw [sq]
      exact (mul_le_mul h1 (h1.trans h2) (hθ0 _).le (inv_nonneg.2 hXpos.le)).trans_eq (mul_one _)
    have h4 : (K : ℝ) * (J ^ νe)⁻¹ ≤ 3 / 4 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hXpos]
      linarith
    exact (mul_le_mul_of_nonneg_left h3 hK0).trans h4
  have hhalf : ∀ i, θ (i + 1) ≤ θ i / 2 := by
    intro i
    have h1 : θ (i + 1) = θ i * J ^ (-(ν (i + 1) - ν i)) := by
      simp only [hθ]
      rw [← Real.rpow_add hJ0]
      congr 1
      ring
    have h2 : νe ≤ ν (i + 1) - ν i := by
      have h3 : 2 ≤ R := by linarith
      have h4 := mul_le_mul_of_nonneg_right h3 (hν₀0.le.trans (hν0 i))
      rw [← hνsucc i] at h4
      linarith [hν0 i]
    have h5 : J ^ (-(ν (i + 1) - ν i)) ≤ 1 / 2 := by
      rw [one_div]
      exact (hinv _ h2).trans (inv_anti₀ two_pos (by linarith))
    rw [h1, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left h5 (hθ0 _).le
  have hnet := fun (A : Finset σ) (i : ℕ) => exists_support_net A M (hθ0 (i + 1))
  choose N hNcard hN1 hNv using hnet
  set L : ℝ := J ^ (-(2 * ν₅)) with hL
  set ε : ℕ → ℝ := fun i => J ^ (-(2 * ν (i + 1)) + 7 * νe) with hε
  set site : Finset σ → ℕ → (σ × Fin M → ℂ) → Prop := fun A i w => ∀ x ∈ A, θ i / 2 ≤ siteNorm w x with hsite
  set E : Finset σ → ℕ → (σ × Fin M → ℂ) → Set (Matrix ι ι ℂ) := fun A i w =>
    {G | (C G).PosSemidef ∧ HasFrame (C G) (Kset A) (A.card * M + (3 * M + 3) / 4) (J ^ (-νe)) ∧
      qf (C G) (G.submatrix a b *ᵥ w) ≤ ε i} with hE
  set idx : Finset (ℕ × Finset σ) :=
    Finset.range (K + 1) ×ˢ Finset.univ.filter (fun A : Finset σ => A.Nonempty) with hidx
  set Bad : Set Ω := ⋃ p ∈ idx, ⋃ w ∈ (N p.2 p.1).filter (site p.2 p.1), H ⁻¹' E p.2 p.1 w with hBad
  refine ⟨Bad, ?_, ?_⟩
  · have hterm : ∀ p ∈ idx, ∀ w ∈ (N p.2 p.1).filter (site p.2 p.1),
        P (H ⁻¹' E p.2 p.1 w) ≤ ENNReal.ofReal ((Real.exp 1 * ε p.1 /
          ((p.2.card * M + (3 * M + 3) / 4 : ℕ) * (cstar * J ^ (-(2 * ν p.1)) / (8 * M) * J ^ (-νe)))) ^
            (p.2.card * M + (3 * M + 3) / 4)) := by
      rintro ⟨i, A⟩ hp w hw
      obtain ⟨-, hwsite⟩ := Finset.mem_filter.1 hw
      have hA : A.Nonempty := (Finset.mem_filter.1 (Finset.mem_product.1 hp).2).2
      have hMR : (0 : ℝ) < M := by exact_mod_cast hM
      have hs : 0 < cstar * J ^ (-(2 * ν i)) / (8 * M) :=
        div_pos (mul_pos hc (Real.rpow_pos_of_pos hJ0 _)) (by positivity)
      have hsd : ∀ r ∈ Kset A, cstar * J ^ (-(2 * ν i)) / (8 * M) ≤ ∑ c, sd (a r) (b c) ^ 2 * ‖w c‖ ^ 2 := by
        intro r hr
        obtain ⟨x, hx, hxo⟩ := hadj A r hr
        have h1 : cstar / (2 * M) * siteNorm w x ^ 2 ≤ ∑ c, sd (a r) (b c) ^ 2 * ‖w c‖ ^ 2 := by
          rw [siteNorm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Finset.mul_sum,
            Fintype.sum_prod_type]
          refine le_trans (Finset.sum_le_sum fun o _ => mul_le_mul_of_nonneg_right (hxo o) (sq_nonneg _)) ?_
          exact Finset.single_le_sum (f := fun y => ∑ o, sd (a r) (b (y, o)) ^ 2 * ‖w (y, o)‖ ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ x)
        refine le_trans ?_ h1
        have h2 : (θ i / 2) ^ 2 ≤ siteNorm w x ^ 2 :=
          pow_le_pow_left₀ (div_nonneg (hθ0 i).le two_pos.le) (hwsite x hx) 2
        have h3 : J ^ (-(2 * ν i)) = θ i ^ 2 := by
          simp only [hθ]
          rw [← Real.rpow_two, ← Real.rpow_mul hJ0.le]
          congr 1
          ring
        have e : cstar * J ^ (-(2 * ν i)) / (8 * M) = cstar / (2 * M) * (θ i / 2) ^ 2 := by
          rw [h3]
          field_simp
          ring
        rw [e]
        exact mul_le_mul_of_nonneg_left h2 (div_nonneg hc.le (by positivity))
      refine (Measure.le_map_apply hHm _).trans ?_
      rw [hlaw]
      have hn : 1 ≤ A.card * M + (3 * M + 3) / 4 := by omega
      exact measure_cond_le hGB sd ha hb hab hS hSab hCm hCS hn (Real.rpow_pos_of_pos hJ0 _) w hs hsd
        (Real.rpow_nonneg hJ0.le _)
    have hpair : ∀ p ∈ idx, P (⋃ w ∈ (N p.2 p.1).filter (site p.2 p.1), H ⁻¹' E p.2 p.1 w) ≤
        ENNReal.ofReal (J ^ (-D')) := by
      intro p hp
      have hp' := Finset.mem_product.1 hp
      have hA : p.2.Nonempty := (Finset.mem_filter.1 hp'.2).2
      refine (measure_biUnion_finset_le _ _).trans ?_
      refine (Finset.sum_le_sum (hterm p hp)).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h4 : (3 * M + 3) / 4 * 4 ≤ 3 * M + 3 := Nat.div_mul_le_self _ _
      have h5 : 3 * M ≤ 4 * ((3 * M + 3) / 4) := by omega
      refine net_term_le (ν := ν p.1) (ν' := ν (p.1 + 1)) (a := p.2.card) (K := K) hJ hνe
        (le_trans hν₀ (hν0 _)) (hνsucc _) hA.card_pos ((Finset.card_le_univ _).trans hσ) hM
        (hD.trans (mul_le_mul_of_nonneg_left (hν0 _) (Nat.cast_nonneg _))) hc (by linarith) (by omega) ?_
      exact (Nat.cast_le.2 (Finset.card_filter_le _ _)).trans (hNcard p.2 p.1)
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hpair).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hJ0.le _))
    have h1 : idx.card ≤ (K + 1) * 2 ^ K := by
      rw [hidx, Finset.card_product, Finset.card_range]
      refine Nat.mul_le_mul_left _ ((Finset.card_le_univ _).trans ?_)
      rw [Fintype.card_finset]
      exact Nat.pow_le_pow_right two_pos hσ
    exact_mod_cast h1
  · intro ω hω hQω hCn hW u hu
    obtain ⟨hpos, hfr⟩ := hQ ω hQω
    refine form_lower hσ hθ0 hanti h34 hhalf (fun A i => N A i) (fun A i => hNv A i) hpos hCn _ hW
      (ε := ε) ?_ ?_ u hu
    · intro i hi
      have hiK : i + 1 ≤ K + 1 := Finset.mem_range.1 hi
      have h1 : ν (i + 1) ≤ ν₅ / 4 := by
        rw [← hν₅]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR1 hiK) hν₀0.le
      have h2 : θ (i + 1) ^ 2 = J ^ (-(2 * ν (i + 1))) := by
        simp only [hθ]
        rw [← Real.rpow_two, ← Real.rpow_mul hJ0.le]
        congr 1
        ring
      have h3 : L ≤ θ (i + 1) ^ 2 := by
        rw [h2]
        refine Real.rpow_le_rpow_of_exponent_le hJ ?_
        linarith [hν0 (i + 1)]
      have h4 : J ^ (3 * νe) = (J ^ νe) ^ 3 := by
        rw [← Real.rpow_natCast (J ^ νe), ← Real.rpow_mul hJ0.le, mul_comm νe]
        norm_num
      have h5 : ε i = θ (i + 1) ^ 2 * (J ^ νe) ^ 7 := by
        rw [h2, ← Real.rpow_natCast (J ^ νe), ← Real.rpow_mul hJ0.le, ← Real.rpow_add hJ0]
        simp only [hε]
        congr 1
        push_cast
        ring
      rw [h4, h5]
      set X := J ^ νe with hXdef
      set t := θ (i + 1) ^ 2 with ht
      have ht0 : 0 ≤ t := sq_nonneg _
      have hX1 : 1 ≤ X := by linarith
      have h6 : 8 * (K + 2) ≤ X ^ 2 := by
        have : X ≤ X ^ 2 := le_self_pow₀ hX1 two_ne_zero
        linarith
      have h7 : 1 ≤ X ^ 5 := one_le_pow₀ hX1
      have h8 : t ≤ X ^ 5 * t := le_mul_of_one_le_left ht0 h7
      calc 8 * L + 8 * (X ^ 3 * (X ^ 2 * ((K + 1) * t)))
          = 8 * L + 8 * (K + 1) * (X ^ 5 * t) := by ring
        _ ≤ 8 * (X ^ 5 * t) + 8 * (K + 1) * (X ^ 5 * t) := by linarith
        _ = 8 * (K + 2) * (X ^ 5 * t) := by ring
        _ ≤ X ^ 2 * (X ^ 5 * t) := mul_le_mul_of_nonneg_right h6 (by positivity)
        _ = t * X ^ 7 := by ring
    · intro i hi A hA w hw hws
      by_contra hcon
      push Not at hcon
      refine hω ?_
      rw [hBad]
      have hp : (i, A) ∈ idx :=
        Finset.mem_product.2 ⟨hi, Finset.mem_filter.2 ⟨Finset.mem_univ _, hA⟩⟩
      refine Set.mem_biUnion hp (Set.mem_biUnion (x := w) (Finset.mem_filter.2 ⟨hw, hws⟩) ?_)
      exact ⟨hpos, hfr A hA, hcon⟩

end QD.M14Hopping
