module

public import QD.Proofs.PHomresp.CommBound
public import QD.Proofs.PHomresp.CubeSesq

/-!
# Proposition 16.3: the form part of the residual

`r^{-1}B^Λ(p', p^a) = r^{-3}∑_x conj(v'(x)) (LΨ)(x/r) + error` (`bc_residual`): `r p^a ≈ q` (16.38), `B^Λ ≈ B_J` against
the far field `q` (`QD.M11Interior.Stmt`), and the split of `⟨p', B_J q⟩` (`sesq_statFormB_split`) into the `A`-part (summed by
parts and Taylor expanded), the `Σ`-part (`sigpart_eq`), the `Y`-part and the commutators. The error is the explicit sum of the
six contributions; each is bounded in its own module.
-/

@[expose] public section

open scoped ComplexConjugate

namespace QD.PHomresp

open QD.Lib.ResponseWeight


variable {M : ℕ} {sol : UpperSolMap M} {E J : ℝ} {ω : Input M} {Λ : Finset Site}

/-- The trial pair `(vᵃ, wᵃ)` on `Λ`. -/
noncomputable def trialPair (Λ : Finset Site) (r : ℝ) (Ψ : EuclideanSpace ℝ (Fin 3) → ℂ) (Vc Wc : Fin 3 → Site → ℝ) : (Λ → ℂ) × (Λ → ℂ) :=
  (restr Λ (trialV r Ψ Vc), restr Λ (trialW r Ψ Wc))

lemma norm_sum_A_le {P r a : ℝ} {Ψ : EuclideanSpace ℝ (Fin 3) → ℂ} (hΨ : ContDiff ℝ 3 Ψ) (hD : DecayBound 3 P Ψ) (hr : 1 ≤ r)
    (A : Matrix (Fin 3) (Fin 3) ℝ) (ha : ∀ i j, |A i j| ≤ a) (v' : Λ → ℂ) :
    ‖∑ x : Λ, conj (v' x) * divG A r Ψ x.1 - (r⁻¹ : ℂ) * ∑ x : Λ, conj (v' x) * opL A Ψ (samplePt r x.1)‖ ≤
      9 * a * (2 ^ 10 * P / r ^ 2) * ∑ x : Λ, ‖v' x‖ * wt r x.1 := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  have e : conj (v' x) * divG A r Ψ x.1 - (r⁻¹ : ℂ) * (conj (v' x) * opL A Ψ (samplePt r x.1)) =
      conj (v' x) * (divG A r Ψ x.1 - (r⁻¹ : ℂ) * opL A Ψ (samplePt r x.1)) := by ring
  rw [e, norm_mul, Complex.norm_conj]
  calc ‖v' x‖ * ‖divG A r Ψ x.1 - (r⁻¹ : ℂ) * opL A Ψ (samplePt r x.1)‖
      ≤ ‖v' x‖ * (9 * a * (2 ^ 10 * P * wt r x.1 / r ^ 2)) :=
        mul_le_mul_of_nonneg_left (norm_divG_le hΨ hD hr A ha x.1) (norm_nonneg _)
    _ = 9 * a * (2 ^ 10 * P / r ^ 2) * (‖v' x‖ * wt r x.1) := by ring

/-- **The form part of the residual.** -/
theorem bc_residual {Qc : EdgeScalarField Site → ℝ} {Bc : LinearMap.BilinForm ℝ (EdgeScalarField Site)} {R : ℕ}
    {P r a εI : ℝ} {Ψ : EuclideanSpace ℝ (Fin 3) → ℂ} (hΨ : ContDiff ℝ 3 Ψ) (hD : DecayBound 3 P Ψ) (hr : 1 ≤ r)
    (hQc : ∀ p, Qc p = Bc p p) (hpos : ∀ p, 0 ≤ Qc p) (hN : ∀ p, Qc p ≤ 2 * cubeNorm Λ p ^ 2) (hεI : 0 ≤ εI)
    (far : Site → Prop)
    (hint : ∀ P P' : EdgeScalarField Site, (∀ x c, P x c ≠ 0 → far x) → (∀ x c, P' x c ≠ 0 → x ∈ Λ) →
      |polarize Qc P' P - statFormB sol E J ω P' P| ≤ εI * cubeNorm Λ P' * fnorm P)
    (hfar : ∀ x i, psiD r Ψ i x ≠ 0 → far x)
    (hs : ∀ x a y b, statKernel sol E J ω x a y b = statKernel sol E J ω y b x a)
    (hrange : ∀ x a y b, (R : ℝ) < (supDist x y : ℝ) → statKernel sol E J ω x a y b = 0)
    (hcov : ∀ z x a y b, statKernel sol E J (inputShift z ω) x a y b = statKernel sol E J ω (x + z) a (y + z) b)
    (v w : Fin 3 → Input M → ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) (ha : ∀ i j, |A i j| ≤ a)
    (Sig : Fin 3 → Input M → Fin 3 → Fin 3 → ℝ) (hSig : ∀ i ω' k l, Sig i ω' k l = -Sig i ω' l k)
    (Y : Fin 3 → Input M → Option (Fin 3) → ℝ)
    (hres : ∀ i ω' c, statApply sol E J (ptOf v w i) ω' c = mainRes A Sig i ω' c + Y i ω' c)
    (hvan : ∀ x i, psiD r Ψ i x ≠ 0 → IsInner Λ x) (v' w' : Λ → ℂ) :
    ‖(r⁻¹ : ℂ) * sesq (polarize Qc) (pOf Λ v' w')
        (pOf Λ (trialPair Λ r Ψ (fun i => atS (v i) ω) (fun i => atS (w i) ω)).1
          (trialPair Λ r Ψ (fun i => atS (v i) ω) (fun i => atS (w i) ω)).2) -
      ((r ^ (-3 : ℤ) : ℝ) : ℂ) * ∑ x : Λ, conj (v' x) * opL A Ψ (samplePt r x.1)‖ ≤
      (r ^ 2)⁻¹ * (4 * 2 * cn Λ (pOf Λ v' w') *
          cn Λ ((r : ℂ) • pOf Λ (restr Λ (trialV r Ψ fun i => atS (v i) ω)) (restr Λ (trialW r Ψ fun i => atS (w i) ω)) -
            qField r Ψ (fun i => atS (v i) ω) (fun i => atS (w i) ω)) +
        4 * εI * cn Λ (pOf Λ v' w') * cn Λ (qField r Ψ (fun i => atS (v i) ω) (fun i => atS (w i) ω)) +
        9 * a * (2 ^ 10 * P / r ^ 2) * ∑ x : Λ, ‖v' x‖ * wt r x.1 +
        ‖sigRem Λ r Ψ (sigLat Sig ω) (pOf Λ v' w')‖ + ‖yTerm Λ r Ψ Y ω (pOf Λ v' w')‖ +
        ‖commTerm Λ sol E J ω r Ψ v w (pOf Λ v' w')‖) := by
  have hr0 : 0 < r := by linarith
  set p' := pOf Λ v' w' with hp'
  set q := qField r Ψ (fun i => atS (v i) ω) (fun i => atS (w i) ω) with hq
  set pa := pOf Λ (restr Λ (trialV r Ψ fun i => atS (v i) ω)) (restr Λ (trialW r Ψ fun i => atS (w i) ω)) with hpa
  have hp'supp := pOf_supp v' w'
  have hqsupp := qField_supp (Λ := Λ) (fun i => atS (v i) ω) (fun i => atS (w i) ω) hvan
  -- the four exact identities
  have e1 : (r⁻¹ : ℂ) * sesq (polarize Qc) p' pa =
      ((r ^ 2)⁻¹ : ℂ) * (sesq (polarize Qc) p' q + sesq (polarize Qc) p' ((r : ℂ) • pa - q)) := by
    rw [sesq_sub_right hQc, sesq_smul_right hQc]
    have : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
    field_simp
    ring
  have e3 := sesq_statFormB_split hs hrange hcov r Ψ v w A Sig Y hres hvan p' hp'supp
  have e4 := apart_sbp (Λ := Λ) A r Ψ v' w' fun x i' hg => by
    have : ∃ i, psiD r Ψ i x ≠ 0 := by
      by_contra h
      push Not at h
      exact hg (Finset.sum_eq_zero fun i _ => by rw [h i, mul_zero])
    obtain ⟨i, hi⟩ := this
    have hin := hvan x i hi
    exact ⟨hin.1, (hin.2 i' i').1⟩
  have e5 := sigpart_eq r Ψ (sigLat Sig ω) (fun i x k l => hSig i _ k l) p' hp'supp
    (fun x hx k l => second_diff_symm v' w' hx k l) hvan
  -- the bounds
  have b1 : ‖sesq (polarize Qc) p' ((r : ℂ) • pa - q)‖ ≤ 4 * 2 * cn Λ p' * cn Λ ((r : ℂ) • pa - q) :=
    norm_sesq_polarize_le hQc hpos (by norm_num) hN _ _
  have b2 : ‖sesq (polarize Qc) p' q - sesq (statFormB sol E J ω) p' q‖ ≤ 4 * εI * cn Λ p' * cn Λ q :=
    norm_sesq_sub_le _ _ hεI far (· ∈ Λ) (fun P P' hP hP' => hint P P' hP hP') p' q
      (fun x c hx => by
        by_contra hfx
        apply hx
        refine Finset.sum_eq_zero fun i _ => ?_
        have : psiD r Ψ i x = 0 := by
          by_contra h
          exact hfx (hfar x i h)
        rw [this, zero_mul])
      (fun x c hx => by
        by_contra h
        exact hx (hp'supp x h c))
      hqsupp
  have b4 := norm_sum_A_le hΨ hD hr A ha v'
  -- assemble
  set D := ∑ x : Λ, conj (v' x) * divG A r Ψ x.1 - (r⁻¹ : ℂ) * ∑ x : Λ, conj (v' x) * opL A Ψ (samplePt r x.1) with hDdef
  have key : (r⁻¹ : ℂ) * sesq (polarize Qc) p' pa - ((r ^ (-3 : ℤ) : ℝ) : ℂ) * ∑ x : Λ, conj (v' x) * opL A Ψ (samplePt r x.1) =
      ((r ^ 2)⁻¹ : ℂ) * ((sesq (polarize Qc) p' q - sesq (statFormB sol E J ω) p' q) +
        sesq (polarize Qc) p' ((r : ℂ) • pa - q) + D + sigRem Λ r Ψ (sigLat Sig ω) p' + yTerm Λ r Ψ Y ω p' +
        commTerm Λ sol E J ω r Ψ v w p') := by
    rw [e1, e3, e4, e5, hDdef]
    have : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
    have hz : (((r ^ (-3 : ℤ) : ℝ)) : ℂ) = ((r ^ 2)⁻¹ : ℂ) * (r⁻¹ : ℂ) := by
      push_cast
      rw [zpow_neg, zpow_ofNat]
      field_simp
    rw [hz]
    ring
  change ‖(r⁻¹ : ℂ) * sesq (polarize Qc) p' pa -
    ((r ^ (-3 : ℤ) : ℝ) : ℂ) * ∑ x : Λ, conj (v' x) * opL A Ψ (samplePt r x.1)‖ ≤ _
  rw [key, norm_mul]
  have hr2 : ‖((r ^ 2)⁻¹ : ℂ)‖ = (r ^ 2)⁻¹ := by
    rw [norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
  rw [hr2]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (norm_add_le _ _).trans ?_
  refine add_le_add ?_ le_rfl
  refine (norm_add_le _ _).trans ?_
  refine add_le_add ?_ le_rfl
  refine (norm_add_le _ _).trans ?_
  refine add_le_add ?_ le_rfl
  refine (norm_add_le _ _).trans ?_
  refine add_le_add ?_ b4
  refine (norm_add_le _ _).trans ?_
  linarith [b1, b2]

end QD.PHomresp
