module

public import QD.Proofs.M9Corrected.Conclude
public import QD.Proofs.M9Corrected.Run
public import QD.Proofs.M9Corrected.Empirical
public import QD.Lib.SiteFacts

/-!
# The conclusions of Lemma 14.16 on the good events

Deterministic part: from the selected estimate at `s_{J_-}` for the corrected matrix and the
conclusions of Proposition 11.1 and Proposition 11.6 up to `s_J`, the conclusions of the lemma at `s_J`. The (G2)
quantities change by the block change `J_-^{-1/4}`; the first line comes from the old grid and Lemma 5.15;
  the antisymmetric part from the comparison with the deterministic continuation.
-/

@[expose] public section

open scoped Matrix ComplexConjugate ENNReal Matrix.Norms.L2Operator

namespace QD.M9Corrected

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The conclusions at `s_J`.** -/
lemma final (hMG : QD.M1Grid.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc12 : cstar ≤ 1 / 12) {A : ℝ} (hA : A < 2) :
    ∃ c₀ Cg : ℝ, 0 < c₀ ∧ 0 < Cg ∧
    ∀ (Λ : Finset (Fin 3 → ℤ)), IsBox Λ → ∀ (c : Cond), (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ (M : ℕ) (𝒢₀ 𝒢 : Finpartition Λ) (E Jm J Cpr q q₁ Cemp Cdist C μ R ρ a κ ε Ccor eprev aprev γ₂ : ℝ)
      (Disp : ℝ → Prop) (H₀ H₁ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g₀ g₁ : Λ → ℂ),
      let S := walkMatrix c Λ
      let G₀ := shiftedResolvent H₀ S (timeOf Jm) (E : ℂ) g₀
      let Gt := shiftedResolvent H₁ S (timeOf J) (E : ℂ) g₁
      let Xp := twoRes Gt Gtᴴ
      let Xpp := twoRes Gt Gt
      let m := mscBoundary E
      let δ := Jm ^ (-(1 / 4 : ℝ))
      let a₁ := a + (δ + 2 * δ / (R⁻¹) ^ 2)
      let u := ρ + C * Jm ^ (-0.1 : ℝ)
      |E| ≤ A → 1 ≤ J → IsGridOfLevel (ellOf Jm) Λ 𝒢₀ → IsGridOfLevel (ellOf J) Λ 𝒢 → 0 < ellOf Jm →
      ellOf Jm ≤ ellOf J → (3 * ellOf J : ℝ) ≤ 6 * J → H₁.IsHermitian →
      IsPositiveBranch H₀ S (timeOf Jm) E g₀ → IsPositiveBranch H₁ S (timeOf J) E g₁ →
      0 < R → CrudeBoundsCore Cpr q Jm R H₀ G₀ →
      relError S (tauOf Jm) (realT (cellAverage 𝒢₀) (timeOf Jm) E g₀) (twoRes G₀ G₀ᴴ) ≤ ENNReal.ofReal ρ → 0 ≤ ρ →
      RegularG2 S Cemp Jm E a H₀ g₀ → 0 ≤ a →
      matOpNorm (continuedTransfer S Jm J (twoRes G₀ G₀ᴴ) - (continuedTransfer S Jm J (twoRes G₀ G₀ᴴ))ᵀ) ≤ κ →
      Out S (cellAverage 𝒢₀) Cpr q₁ Jm J E Cdist C μ Disp H₀ H₁ g₀ g₁ → Disp ε →
      0 < M → 0 ≤ C → 0 < Jm → δ ≤ R⁻¹ / 2 → a₁ ≤ aprev + Ccor * Jm ^ (-0.1 : ℝ) →
      a₁ / (√(4 - A ^ 2) / 2) ≤ c₀ → a₁ / (√(4 - A ^ 2) / 2) ≤ 1 / 2 →
      u + Cg * (3 * ellOf J / J) * (2 * (a₁ / (√(4 - A ^ 2) / 2))) * (1 + u) ≤
        eprev + Ccor * (Jm ^ (-0.1 : ℝ) + J ^ (-0.4 : ℝ)) →
      2 * (C * Jm ^ (-0.1 : ℝ)) + κ ≤ Ccor * (J ^ (-γ₂) + Jm ^ (-0.1 : ℝ)) →
      Cdist * μ + C * Jm ^ (-0.1 : ℝ) ≤ ε →
      Cdist * (Jm / J) ^ 2 * μ + C * Jm ^ (-0.1 : ℝ) ≤ Ccor * ((Jm / J) ^ 2 + Jm ^ (-0.1 : ℝ)) →
      IsPositiveBranch H₁ S (timeOf J) E g₁ ∧
      IsUnit (1 + ((tauOf J : ℝ) : ℂ) • (Xp * (1 - cplx S))) ∧
      relNorm (realU S (cellAverage 𝒢) (timeOf J) E g₁)
          (realC S (cellAverage 𝒢) (timeOf J) E g₁ Gt - realU S (cellAverage 𝒢) (timeOf J) E g₁) ≤
        ENNReal.ofReal (eprev + Ccor * (Jm ^ (-0.1 : ℝ) + J ^ (-0.4 : ℝ))) ∧
      matOpNorm (transfer S (tauOf J) Xp - (transfer S (tauOf J) Xp)ᵀ) ≤ Ccor * (J ^ (-γ₂) + Jm ^ (-0.1 : ℝ)) ∧
      tauOf J * matOpNorm (Xp - walkKernel S (timeOf J) m (conj m)) ≤ ε ∧
      tauOf J * matOpNorm (Xpp - walkKernel S (timeOf J) m m) ≤ Ccor * ((Jm / J) ^ 2 + Jm ^ (-0.1 : ℝ)) ∧
      (∀ k : Fin 3, displacementError (tauOf J) 0 k Xp (walkKernel S (timeOf J) m (conj m)) ≤ ε) ∧
      (∀ x y : Λ, matOpNorm (block Gt x y) ≤ Jm ^ (25 : ℝ) * profile Cpr q₁ J x.1 y.1) ∧
      ∀ Q ⊆ Λ, IsBoxWithSidesAtLeast (ellOf Jm) Q →
        rmsDeviation Q g₁ m ≤ aprev + Ccor * Jm ^ (-0.1 : ℝ) ∧
        ExcessesAtMost Cemp (aprev + Ccor * Jm ^ (-0.1 : ℝ)) Q Gt g₁ := by
  obtain ⟨c₀, Cg, hc₀, hCg, hrn⟩ := rel_new hMG hc0 hc12 hA
  refine ⟨c₀, Cg, hc₀, hCg, fun Λ hbox c hc hdeg M 𝒢₀ 𝒢 E Jm J Cpr q q₁ Cemp Cdist C μ R ρ a κ ε Ccor eprev aprev γ₂
    Disp H₀ H₁ g₀ g₁ => ?_⟩
  intro S G₀ Gt Xp Xpp m δ a₁ u hE hJ1 h𝒢₀ h𝒢 hell0 hellle hellJ hH₁ hbr₀ hbr₁ hR hcr hrel₀ hρ hG2 ha hκ hout hD hM hC hJm
    hδR ha₁ hc₀' hhalf hn4 hn5 hn6 hn7
  obtain ⟨hblk, hopp, hsame, hunit, hrel, hdisp, hcont⟩ := hout
  have hδ0 : 0 ≤ δ := Real.rpow_nonneg hJm.le _
  have hRi : 0 < R⁻¹ := inv_pos.2 hR
  have him₀ : ∀ x, R⁻¹ ≤ (g₀ x).im := fun x =>
    (QD.Lib.SiteFacts.im_g_bounds (Nat.one_le_iff_ne_zero.2 hM.ne') hbr₀.2.1.2 hcr.2.1 x).1
  have hdiag : ∀ x, matOpNorm (block (Gt - G₀) x x) ≤ δ := fun x => (hblk x x).1
  have hg2 : ∀ Q ⊆ Λ, IsBoxWithSidesAtLeast (ellOf Jm) Q →
      rmsDeviation Q g₁ m ≤ a₁ ∧ ExcessesAtMost Cemp a₁ Q Gt g₁ := fun Q hQ hQb =>
    g2_step hM hbr₀.2.1.2 hbr₁.2.1.2 hδ0 hRi hδR hdiag him₀ Q m (hG2 Q hQ hQb)
  have hpos₁ : ∀ x, 0 < (g₁ x).im := fun x =>
    lt_of_lt_of_le (by positivity) (im_half hM hbr₀.2.1.2 hbr₁.2.1.2 hδR hdiag him₀ x)
  have ha₁0 : 0 ≤ a₁ := by
    have : 0 ≤ 2 * δ / (R⁻¹) ^ 2 := by positivity
    change 0 ≤ a + (δ + 2 * δ / (R⁻¹) ^ 2)
    linarith
  have hC0 : 0 ≤ C * Jm ^ (-0.1 : ℝ) := mul_nonneg hC (Real.rpow_nonneg hJm.le _)
  have hu0 : 0 ≤ u := add_nonneg hρ hC0
  have hrel₁ : relError S (tauOf J) (realT (cellAverage 𝒢₀) (timeOf J) E g₁) Xp ≤ ENNReal.ofReal u := by
    refine hrel.trans ?_
    rw [ENNReal.ofReal_add hρ hC0]
    gcongr
  refine ⟨hbr₁, hunit, ?_, ?_, ?_, ?_, fun k => hdisp ε hD k, fun x y => (hblk x y).2, fun Q hQ hQb => ?_⟩
  · refine (hrn Λ hbox c hc hdeg M 𝒢₀ 𝒢 E Jm J a₁ u H₁ g₁ hE hJ1 h𝒢₀ h𝒢 hell0 hellle hellJ hH₁ hbr₁ hpos₁ hunit
      (fun Q hQ hQb => (hg2 Q hQ hQb).1) ha₁0 hc₀' hhalf hrel₁ hu0).trans ?_
    exact ENNReal.ofReal_le_ofReal hn4
  · exact (antisym_bound hcont hκ).trans hn5
  · exact hopp.trans hn6
  · exact hsame.trans hn7
  · obtain ⟨h1, h2⟩ := hg2 Q hQ hQb
    exact ⟨h1.trans ha₁, h2.1.trans ha₁, h2.2.trans ha₁⟩

end QD.M9Corrected
