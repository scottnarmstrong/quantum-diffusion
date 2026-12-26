module

public import QD.Proofs.Propagation.ClauseRealStep
public import QD.Lib.RealDataDiff
public import QD.Lib.M8TailShared

/-!
# Proposition 11.1, Step 1: the chains at a real parameter

  at a real parameter (`η = 0`, `U = [E]`). Over each step `a ≤ b` inside a doubling interval
(`QD.Propagation.real_step`, `QD.Propagation.real_E`):
* Corollary 5.12 with one step gives `ε_b ≤ ε_a + C_chain δ_b` ("To retain the coefficient one in (11.6), apply
  Corollary 5.12 at `s_J` and the marked times");
* the transform does not depend on `τ`, so `‖T_b - 1‖ ≤ ‖T_a - 1‖ + δ_b` ("the change of the transform costs at most ... since the
  continued trace difference `v` stays fixed");
* Lemma 5.14 at `b`, with the continuation of the data at `a` (real and nonnegative, proof of Proposition 5.9), continued to `s`,
  and
  (5.21) ("At a real parameter we use (5.52) for each difference, with the composition rule (5.21)").
Each `δ_b ≤ h_0^{-0.2}` by Proposition 11.5 (b), and the sums along the doubling intervals are at most `K h_x^{-0.2}` with
`K = 2^{0.2}/(1 - 2^{-0.2})` (`QD.Propagation.chain_add`).
-/

@[expose] public section

open scoped Matrix ComplexConjugate NNReal ENNReal

open QD.Lib.RealDataDiff

open QD.Lib.M8TailShared

namespace QD.Propagation

variable {B : Base} {c : Cond} {Λ : Finset (Fin 3 → ℤ)} {n M : ℕ} {J ν₀ η : ℝ} {U : List ℂ} {𝒢 : Finpartition Λ}
  {sJ sF T : ℝ≥0} {R' ε₂ εd μ : ℝ} {qStar : ℕ} {Cd : ℝ} {further : List (ℕ × ℝ)} {δ M₁ : ℝ → ℝ}
  {H : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}

/-- **Corollary 5.12 over one step.** -/
theorem relErr_step (hy : Hyps) (hward : QD.WardPairClaim.Stmt) (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF)
    (hM : 0 < M) (hTF : T ≤ sF) (hT : Tracked c U η n J (J ^ ν₀) R' ε₂ εd μ 𝒢 qStar Cd further δ M₁ sJ T sF H)
    (h0 : η = 0) {E : ℝ} (hU : U = [(E : ℂ)]) (hεd0 : 0 ≤ εd) (hεd : εd ≤ εDist hy B qStar Cd) {k : ℕ} {a b : ℝ}
    (hJa : (sJ : ℝ) ≤ a) (hka : dTime η (heightLength (1 - (sJ : ℝ)) η) k ≤ a) (hab : a ≤ b)
    (hbk : b ≤ dTime η (heightLength (1 - (sJ : ℝ)) η) (k + 1)) (hbT : b ≤ T) :
    relError (walkMatrix c Λ) (1 - b) (transformT (cellAverage 𝒢) (1 - b) 0 ((vStarReal E : ℝ) : ℂ)
        (fun x => (vReal c H E b x : ℂ))) (cplx (xReal c H E b)) ≤
      relError (walkMatrix c Λ) (1 - a) (transformT (cellAverage 𝒢) (1 - a) 0 ((vStarReal E : ℝ) : ℂ)
        (fun x => (vReal c H E a x : ℂ))) (cplx (xReal c H E a)) +
        ENNReal.ofReal (chainC hy B * ((2 : ℝ) ^ k * heightLength (1 - (sJ : ℝ)) η) ^ (-(0.2 : ℝ))) := by
  obtain ⟨hva, hXa, hwa, hua, hra, hta⟩ := real_at hy hward hst hM hTF hT h0 hU hεd0 hJa (hab.trans hbT)
  obtain ⟨hvb, hXb, hwb, hub, hrb, htb⟩ := real_at hy hward hst hM hTF hT h0 hU hεd0 (hJa.trans hab) hbT
  have hεd1 : εd ≤ 1 := hεd.trans ((εDist_le_small hy B qStar Cd).trans (by norm_num))
  obtain ⟨-, hUY, hrY⟩ := real_E hy hward hst hM hTF hT h0 hU hεd0 hεd1 hJa hab hbT
  obtain ⟨-, hd⟩ := real_step hst hTF hT h0 hU hJa hka hab hbk hbT
  obtain ⟨hE1, hE2, hvS, -⟩ := real_energy hst hU
  have hb1 : b < 1 := (hbT.trans (NNReal.coe_le_coe.2 hTF)).trans_lt (hst.sF_lt_one h0)
  have ha0 : 0 ≤ a := (NNReal.coe_nonneg sJ).trans hJa
  have hτ := QD.Lib.transformT_time (cellAverage 𝒢) (show (1 : ℝ) - b ≠ 0 by linarith) (show (1 : ℝ) - a ≠ 0 by linarith)
    ((vStarReal E : ℝ) : ℂ) (fun x => (vReal c H E a x : ℂ))
  have hc0 := cSmall_le_chainC0 hy B
  have hch := (hy.realChain B.cstar B.hc0 B.hc1).choose_spec.choose_spec.2.2 Λ hst.isBox c hst.hc hst.hdeg 𝒢 E hE1 hE2 1
    (fun j => if j = 0 then a else b) (fun j => if j = 0 then vReal c H E a else vReal c H E b)
    (fun j => if j = 0 then xReal c H E a else xReal c H E b) ha0
    (fun j hj => by obtain rfl : j = 0 := by omega
                    exact hab) hb1
  have key := hch (fun j hj => by
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · exact ⟨hva, hXa, hwa⟩
      · exact ⟨hvb, hXb, hwb⟩)
    ⟨hua, good_of_small hεd0 hεd hvS hc0 hra hta⟩
    (fun j hj1 hj2 => by
      obtain rfl : j = 1 := by omega
      exact ⟨⟨hub, good_of_small hεd0 hεd hvS hc0 hrb htb⟩,
        ⟨hUY, good_of_small hεd0 hεd hvS hc0 hrY
          ((congrArg (fun A => matOpNorm (A - 1)) hτ).trans_le hta)⟩⟩)
  refine key.trans (add_le_add le_rfl ?_)
  rw [Finset.Icc_self, Finset.sum_singleton, ENNReal.ofReal_mul (chainC_pos hy B).le]
  refine mul_le_mul' le_rfl ?_
  unfold M7.realDataDiff at hd
  exact le_self_add.trans hd

/-- **The transform over one step**: `‖T_b - 1‖ ≤ ‖T_a - 1‖ + δ_b`. -/
theorem T_step (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) (hTF : T ≤ sF)
    (hT : Tracked c U η n J (J ^ ν₀) R' ε₂ εd μ 𝒢 qStar Cd further δ M₁ sJ T sF H)
    (h0 : η = 0) {E : ℝ} (hU : U = [(E : ℂ)]) {k : ℕ} {a b : ℝ}
    (hJa : (sJ : ℝ) ≤ a) (hka : dTime η (heightLength (1 - (sJ : ℝ)) η) k ≤ a) (hab : a ≤ b)
    (hbk : b ≤ dTime η (heightLength (1 - (sJ : ℝ)) η) (k + 1)) (hbT : b ≤ T) :
    ENNReal.ofReal (matOpNorm (transformT (cellAverage 𝒢) (1 - b) 0 ((vStarReal E : ℝ) : ℂ)
        (fun x => (vReal c H E b x : ℂ)) - 1)) ≤
      ENNReal.ofReal (matOpNorm (transformT (cellAverage 𝒢) (1 - a) 0 ((vStarReal E : ℝ) : ℂ)
        (fun x => (vReal c H E a x : ℂ)) - 1)) +
        ENNReal.ofReal (((2 : ℝ) ^ k * heightLength (1 - (sJ : ℝ)) η) ^ (-(0.2 : ℝ))) := by
  obtain ⟨-, hd⟩ := real_step hst hTF hT h0 hU hJa hka hab hbk hbT
  have hb1 : b < 1 := (hbT.trans (NNReal.coe_le_coe.2 hTF)).trans_lt (hst.sF_lt_one h0)
  have hτ := QD.Lib.transformT_time (cellAverage 𝒢) (show (1 : ℝ) - b ≠ 0 by linarith) (show (1 : ℝ) - a ≠ 0 by linarith)
    ((vStarReal E : ℝ) : ℂ) (fun x => (vReal c H E a x : ℂ))
  unfold M7.realDataDiff at hd
  rw [hτ] at hd
  set Tb := transformT (cellAverage 𝒢) (1 - b) 0 ((vStarReal E : ℝ) : ℂ) (fun x => (vReal c H E b x : ℂ))
  set Ta := transformT (cellAverage 𝒢) (1 - a) 0 ((vStarReal E : ℝ) : ℂ) (fun x => (vReal c H E a x : ℂ))
  have h1 : ENNReal.ofReal (matOpNorm (Tb - Ta)) ≤
      ENNReal.ofReal (((2 : ℝ) ^ k * heightLength (1 - (sJ : ℝ)) η) ^ (-(0.2 : ℝ))) :=
    le_add_self.trans (le_self_add.trans hd)
  calc ENNReal.ofReal (matOpNorm (Tb - 1)) ≤ ENNReal.ofReal (matOpNorm (Tb - Ta) + matOpNorm (Ta - 1)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [show Tb - 1 = (Tb - Ta) + (Ta - 1) by abel]
        exact matOpNorm_add_le' _ _
    _ ≤ ENNReal.ofReal (matOpNorm (Tb - Ta)) + ENNReal.ofReal (matOpNorm (Ta - 1)) := ENNReal.ofReal_add_le
    _ ≤ _ := (add_le_add h1 le_rfl).trans_eq (add_comm _ _)

lemma ennreal_combine {a b c d δ' : ℝ≥0∞} {t h : ℝ} (ht : 0 ≤ t) (hh : 0 ≤ h) (h1 : a + c + d ≤ ENNReal.ofReal t * δ')
    (h2 : b ≤ δ') (h3 : δ' ≤ ENNReal.ofReal h) : a + b + c ≤ ENNReal.ofReal ((t + 1) * h) := by
  calc a + b + c = (a + c) + b := by ring
    _ ≤ (a + c + d) + δ' := add_le_add le_self_add h2
    _ ≤ ENNReal.ofReal t * δ' + δ' := add_le_add h1 le_rfl
    _ ≤ ENNReal.ofReal t * ENNReal.ofReal h + ENNReal.ofReal h := by gcongr
    _ = ENNReal.ofReal ((t + 1) * h) := by
        rw [← ENNReal.ofReal_mul ht, ← ENNReal.ofReal_add (mul_nonneg ht hh) hh]
        congr 1
        ring

/-- **Lemma 5.14 over one step**, continued to `s`, with (5.21). -/
theorem two_step (hy : Hyps) (hward : QD.WardPairClaim.Stmt) (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF)
    (hM : 0 < M) (hTF : T ≤ sF) (hT : Tracked c U η n J (J ^ ν₀) R' ε₂ εd μ 𝒢 qStar Cd further δ M₁ sJ T sF H)
    (h0 : η = 0) {E : ℝ} (hU : U = [(E : ℂ)]) (hεd0 : 0 ≤ εd) (hεd : εd ≤ εDist hy B qStar Cd) {k : ℕ} {a b s : ℝ}
    (hJa : (sJ : ℝ) ≤ a) (hka : dTime η (heightLength (1 - (sJ : ℝ)) η) k ≤ a) (hab : a ≤ b)
    (hbk : b ≤ dTime η (heightLength (1 - (sJ : ℝ)) η) (k + 1)) (hbs : b ≤ s) (hsT : s ≤ T) :
    M7.realDataDiff (walkMatrix c Λ) (cellAverage 𝒢) (1 - s) ((vStarReal E : ℝ) : ℂ) (fun x => (vReal c H E b x : ℂ))
        (continuation (walkMatrix c Λ) (s - b) (cplx (xReal c H E b))) (fun x => (vReal c H E a x : ℂ))
        (continuation (walkMatrix c Λ) (s - a) (cplx (xReal c H E a))) ≤
      ENNReal.ofReal ((twoC hy B + 1) * ((2 : ℝ) ^ k * heightLength (1 - (sJ : ℝ)) η) ^ (-(0.2 : ℝ))) := by
  have hbT := hbs.trans hsT
  obtain ⟨hva, hXa, hwa, -, -, hta⟩ := real_at hy hward hst hM hTF hT h0 hU hεd0 hJa (hab.trans hbT)
  obtain ⟨hvb, hXb, hwb, hub, hrb, htb⟩ := real_at hy hward hst hM hTF hT h0 hU hεd0 (hJa.trans hab) hbT
  have hεd1 : εd ≤ 1 := hεd.trans ((εDist_le_small hy B qStar Cd).trans (by norm_num))
  obtain ⟨hUab, hUY, hrY⟩ := real_E hy hward hst hM hTF hT h0 hU hεd0 hεd1 hJa hab hbT
  obtain ⟨hUas, -, -⟩ := real_E hy hward hst hM hTF hT h0 hU hεd0 hεd1 hJa (hab.trans hbs) hsT
  obtain ⟨-, hd⟩ := real_step hst hTF hT h0 hU hJa hka hab hbk hbT
  obtain ⟨hE1, hE2, hvS, -⟩ := real_energy hst hU
  have hs1 : s < 1 := (hsT.trans (NNReal.coe_le_coe.2 hTF)).trans_lt (hst.sF_lt_one h0)
  have ha0 : 0 ≤ a := (NNReal.coe_nonneg sJ).trans hJa
  have hb0 : 0 ≤ b := ha0.trans hab
  have hS0 : ∀ x y, 0 ≤ walkMatrix c Λ x y :=
    QD.Lib.Walk.walkMatrix_nonneg (fun x j => B.hc0.le.trans (hst.hc x j)) hst.hdeg
  obtain ⟨Yr, hY0, hYr⟩ := continuation_real_nonneg hS0 (τ := 1 - a) (by linarith) (by linarith : (0 : ℝ) ≤ b - a)
    (by linarith : b - a < 1 - a) hva hXa hwa hUab
  have hcl := hy.contClaim B.cstar B.hc0 B.hc1 Λ hst.isBox c hst.hc hst.hdeg
  have hwY : WardPair (walkMatrix c Λ) (1 - b) 0 (fun x => (vReal c H E a x : ℂ)) (cplx Yr) := by
    rw [hYr]
    exact hcl.2.2.1 a b 0 _ _ hwa hUab
  have hcomp : continuation (walkMatrix c Λ) (s - b) (continuation (walkMatrix c Λ) (b - a) (cplx (xReal c H E a))) =
      continuation (walkMatrix c Λ) (s - a) (cplx (xReal c H E a)) := (hcl.2.2.2 a b s _ hUab).2.2 hUas
  have hc0 := cSmall_le_twoC0 hy B
  have hτb := QD.Lib.transformT_time (cellAverage 𝒢) (show (1 : ℝ) - b ≠ 0 by linarith) (show (1 : ℝ) - a ≠ 0 by linarith)
    ((vStarReal E : ℝ) : ℂ) (fun x => (vReal c H E a x : ℂ))
  have hsb := QD.Lib.transformT_time (cellAverage 𝒢) (show (1 : ℝ) - s ≠ 0 by linarith) (show (1 : ℝ) - b ≠ 0 by linarith)
    ((vStarReal E : ℝ) : ℂ) (fun x => (vReal c H E b x : ℂ))
  have hsa := QD.Lib.transformT_time (cellAverage 𝒢) (show (1 : ℝ) - s ≠ 0 by linarith) (show (1 : ℝ) - b ≠ 0 by linarith)
    ((vStarReal E : ℝ) : ℂ) (fun x => (vReal c H E a x : ℂ))
  obtain ⟨-, -, -, -, hbd⟩ := (hy.two B.cstar B.hc0 B.hc1).choose_spec.choose_spec.2.2 Λ hst.isBox c hst.hc hst.hdeg 𝒢
    E hE1 hE2 b s hb0 hbs hs1 (vReal c H E b) (vReal c H E a) (xReal c H E b) Yr
    ⟨hvb, hXb, hwb, hub, good_of_small hεd0 hεd hvS hc0 hrb htb⟩
    ⟨hva, hY0, hwY, by simpa only [hYr] using hUY,
      good_of_small hεd0 hεd hvS hc0 (by simpa only [hYr] using hrY)
        ((congrArg (fun A => matOpNorm (A - 1)) hτb).trans_le hta)⟩
  dsimp only at hbd
  rw [hYr, hcomp] at hbd
  unfold M7.realDataDiff
  unfold M7.realDataDiff at hd
  have hJpos : 0 < 1 - (sJ : ℝ) + η := hst.pos_of_le (hJa.trans (hab.trans (hbT.trans (NNReal.coe_le_coe.2 hTF))))
  have hJ0 := heightLength_pos' hJpos
  refine ennreal_combine (twoC_pos hy B).le (Real.rpow_nonneg (by positivity) _) hbd ?_ (le_self_add.trans hd)
  rw [hsb, hsa]
  exact le_add_self

lemma continuation_zero (S : Matrix Λ Λ ℝ) (X : Matrix Λ Λ ℂ) : continuation S 0 X = X := by
  simp [continuation]

/-- **The relative error along the path**: `ε_y ≤ ε_x + C_chain K h(x)^{-0.2}`. -/
theorem relErr_chain (hy : Hyps) (hward : QD.WardPairClaim.Stmt) (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF)
    (hM : 0 < M) (hTF : T ≤ sF) (hT : Tracked c U η n J (J ^ ν₀) R' ε₂ εd μ 𝒢 qStar Cd further δ M₁ sJ T sF H)
    (h0 : η = 0) {E : ℝ} (hU : U = [(E : ℂ)]) (hεd0 : 0 ≤ εd) (hεd : εd ≤ εDist hy B qStar Cd) {x y : ℝ}
    (hx : (sJ : ℝ) ≤ x) (hxy : x ≤ y) (hyT : y ≤ T) :
    relError (walkMatrix c Λ) (1 - y) (transformT (cellAverage 𝒢) (1 - y) 0 ((vStarReal E : ℝ) : ℂ)
        (fun x => (vReal c H E y x : ℂ))) (cplx (xReal c H E y)) ≤
      relError (walkMatrix c Λ) (1 - x) (transformT (cellAverage 𝒢) (1 - x) 0 ((vStarReal E : ℝ) : ℂ)
        (fun x' => (vReal c H E x x' : ℂ))) (cplx (xReal c H E x)) +
        ENNReal.ofReal (chainC hy B * (geomK * heightLength (1 - x) η ^ (-(0.2 : ℝ)))) := by
  have hJpos : 0 < 1 - (sJ : ℝ) + η := hst.pos_of_le (hx.trans (hxy.trans (hyT.trans (NNReal.coe_le_coe.2 hTF))))
  have hy1 : y < 1 + η := by
    have := (hyT.trans (NNReal.coe_le_coe.2 hTF)).trans_lt (hst.sF_lt_one h0)
    linarith [hst.eta_nonneg]
  have h := chain_add (fun t => relError (walkMatrix c Λ) (1 - t) (transformT (cellAverage 𝒢) (1 - t) 0
      ((vStarReal E : ℝ) : ℂ) (fun x => (vReal c H E t x : ℂ))) (cplx (xReal c H E t))) hJpos (chainC_pos hy B).le
    (by norm_num : (0 : ℝ) < 0.2) hx hxy hy1
    (fun k a b hxa hka hab hbk hby => relErr_step hy hward hst hM hTF hT h0 hU hεd0 hεd (hx.trans hxa) hka hab hbk
      (hby.trans hyT))
  refine h.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (le_of_eq ?_)))
  unfold geomK
  ring

/-- **The transform along the path**: `‖T_y - 1‖ ≤ ‖T_x - 1‖ + K h(x)^{-0.2}`. -/
theorem T_chain (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) (hTF : T ≤ sF)
    (hT : Tracked c U η n J (J ^ ν₀) R' ε₂ εd μ 𝒢 qStar Cd further δ M₁ sJ T sF H)
    (h0 : η = 0) {E : ℝ} (hU : U = [(E : ℂ)]) {x y : ℝ} (hx : (sJ : ℝ) ≤ x) (hxy : x ≤ y) (hyT : y ≤ T) :
    ENNReal.ofReal (matOpNorm (transformT (cellAverage 𝒢) (1 - y) 0 ((vStarReal E : ℝ) : ℂ)
        (fun x => (vReal c H E y x : ℂ)) - 1)) ≤
      ENNReal.ofReal (matOpNorm (transformT (cellAverage 𝒢) (1 - x) 0 ((vStarReal E : ℝ) : ℂ)
        (fun x' => (vReal c H E x x' : ℂ)) - 1)) +
        ENNReal.ofReal (geomK * heightLength (1 - x) η ^ (-(0.2 : ℝ))) := by
  have hJpos : 0 < 1 - (sJ : ℝ) + η := hst.pos_of_le (hx.trans (hxy.trans (hyT.trans (NNReal.coe_le_coe.2 hTF))))
  have hy1 : y < 1 + η := by
    have := (hyT.trans (NNReal.coe_le_coe.2 hTF)).trans_lt (hst.sF_lt_one h0)
    linarith [hst.eta_nonneg]
  have h := chain_add (fun t => ENNReal.ofReal (matOpNorm (transformT (cellAverage 𝒢) (1 - t) 0
      ((vStarReal E : ℝ) : ℂ) (fun x => (vReal c H E t x : ℂ)) - 1))) hJpos zero_le_one
    (by norm_num : (0 : ℝ) < 0.2) hx hxy hy1
    (fun k a b hxa hka hab hbk hby => by
      rw [one_mul]
      exact T_step hst hTF hT h0 hU (hx.trans hxa) hka hab hbk (hby.trans hyT))
  rwa [geom_eq] at h

/-- **The differences of the further data along the path** ((5.52) with (5.21)). -/
theorem two_chain (hy : Hyps) (hward : QD.WardPairClaim.Stmt) (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF)
    (hM : 0 < M) (hTF : T ≤ sF) (hT : Tracked c U η n J (J ^ ν₀) R' ε₂ εd μ 𝒢 qStar Cd further δ M₁ sJ T sF H)
    (h0 : η = 0) {E : ℝ} (hU : U = [(E : ℂ)]) (hεd0 : 0 ≤ εd) (hεd : εd ≤ εDist hy B qStar Cd) {sa s : ℝ}
    (hsa : (sJ : ℝ) ≤ sa) (hss : sa ≤ s) (hsT : s ≤ T) :
    M7.realDataDiff (walkMatrix c Λ) (cellAverage 𝒢) (1 - s) ((vStarReal E : ℝ) : ℂ) (fun x => (vReal c H E s x : ℂ))
        (cplx (xReal c H E s)) (fun x => (vReal c H E sa x : ℂ))
        (continuation (walkMatrix c Λ) (s - sa) (cplx (xReal c H E sa))) ≤
      ENNReal.ofReal ((twoC hy B + 1) * (geomK * heightLength (1 - sa) η ^ (-(0.2 : ℝ)))) := by
  have hJpos : 0 < 1 - (sJ : ℝ) + η := hst.pos_of_le (hsa.trans (hss.trans (hsT.trans (NNReal.coe_le_coe.2 hTF))))
  have hy1 : s < 1 + η := by
    have := (hsT.trans (NNReal.coe_le_coe.2 hTF)).trans_lt (hst.sF_lt_one h0)
    linarith [hst.eta_nonneg]
  set D := M7.realDataDiff (walkMatrix c Λ) (cellAverage 𝒢) (1 - s) ((vStarReal E : ℝ) : ℂ)
  have h := chain_add (fun t => D (fun x => (vReal c H E t x : ℂ))
      (continuation (walkMatrix c Λ) (s - t) (cplx (xReal c H E t))) (fun x => (vReal c H E sa x : ℂ))
      (continuation (walkMatrix c Λ) (s - sa) (cplx (xReal c H E sa)))) hJpos (by linarith [twoC_pos hy B])
    (by norm_num : (0 : ℝ) < 0.2) hsa hss hy1
    (fun k a b hxa hka hab hbk hby => ((realDataDiff_triangle _ _ _ _ _ _ _ _ _ _).trans
      (add_le_add (two_step hy hward hst hM hTF hT h0 hU hεd0 hεd (hsa.trans hxa) hka hab hbk hby hsT)
        le_rfl)).trans_eq (add_comm _ _))
  simp only [D, realDataDiff_self, zero_add, sub_self, continuation_zero] at h
  refine h.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  unfold geomK
  ring

end QD.Propagation
