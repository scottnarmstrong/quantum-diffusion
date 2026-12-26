module

public import QD.Statements.M2.M2Continuation
public import QD.Statements.M2.M2Ito
public import QD.Statements.M3.M3Drift
public import QD.Statements.M3.M3Noise
public import QD.Statements.M3.M3Products
public import QD.Statements.M3.M3Trace
public import QD.Statements.M3.M3Ward
public import QD.Statements.Exist.ExistResidualDrift
public import QD.Statements.M3.M3Residual
public import QD.Lib.ResidualBox.Inputs

/-!
# Proof of `QD.M3Residual.Stmt` (Lemma 7.8), §7.4

The decomposition of `X_res` into the single drifts and the cross terms, their row sums and box tests
(`QD.Proofs.M3Residual.Core`), with the bounds of Lemma 7.2, (7.17) at order zero, (7.10) and
Lemma 7.6; the box estimate of Lemma 7.7 is its input. `C_V = max(C_res, C_noise)`.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M3Residual

open QD.Lib.ResidualBox

theorem proof : QD.M2Continuation.Stmt → QD.M2Ito.Stmt → QD.M3Drift.Stmt → QD.M3Noise.Stmt → QD.M3Products.Stmt →
    QD.M3Trace.Stmt → QD.M3Ward.Stmt → QD.ExistResidualDrift.Stmt → QD.M3Residual.Stmt := by
  intro _ _ hD hN hP hT hW hE a b ha hab hb cstar hc0 hc1
  obtain ⟨CW, LW, εW, -, hLW, hεW, hW'⟩ := hW cstar hc0 hc1 a b ha hab hb
  obtain ⟨CD, LD, εD, hCD, -, hεD, hD'⟩ := hD cstar hc0 hc1 a b ha hab hb
  obtain ⟨_, -, hD''⟩ := hD' 1 one_pos
  obtain ⟨CT, LT, εT, hCT, -, hεT, hT'⟩ := hT cstar hc0 hc1 a b ha hab hb
  obtain ⟨CN, LN, hCN, -, hN'⟩ := hN cstar hc0 hc1 a b ha hab hb
  refine ⟨max (2 * (2 * CD + 16 * CT + CT ^ 2)) CN, 3 * (2 * CD + 2 * CT + CT ^ 2), max (max LW LD) (max LT LN),
    min εW (min εD εT), lt_max_of_lt_right hCN, by positivity, hLW.trans (le_max_of_le_left (le_max_left _ _)),
    lt_min hεW (lt_min hεD hεT), ?_⟩
  intro ν₀ hν0 hν1 L hL ε₂ hε0 hε1 n Λ hcube c hc hdeg M hM1 H' hH' s hs0 hs1 E₁ E₂ η hE₁ hE₂ hη0 hη1 up₁ up₂ hup gf υ
    hυ0 hυ1 S w₁ w₂ hbr Gf Xp mf G₁ G₂ h R hdata
  have hLW' : LW ≤ L := (le_max_of_le_left (le_max_left _ _)).trans hL
  have hLD' : LD ≤ L := (le_max_of_le_left (le_max_right _ _)).trans hL
  have hLT' : LT ≤ L := (le_max_of_le_right (le_max_left _ _)).trans hL
  have hLN' : LN ≤ L := (le_max_of_le_right (le_max_right _ _)).trans hL
  have hεW' : ε₂ ≤ εW := hε1.trans (min_le_left _ _)
  have hεD' : ε₂ ≤ εD := hε1.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεT' : ε₂ ≤ εT := hε1.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hM : 0 < M := hM1
  have hL2 : 2 ≤ L := hLW.trans hLW'
  have hR : 1 ≤ R := Real.one_le_rpow (by linarith) hν0.le
  have hc' : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  have hS : ∀ x y, 0 ≤ S x y := Lib.Walk.walkMatrix_nonneg hc' hdeg
  have hsymm : ∀ x y, S x y = S y x := Lib.Walk.walkMatrix_symm
  have hrow : ∀ x, ∑ y, S x y = 1 := Lib.Walk.walkMatrix_row_sum
  have hall : ∀ (𝒮 : Finset (Root Λ)) x y, ∑ r ∈ 𝒮, rootMatrix S r x y ≤ S x y := sum_root_le_walk c hc' hdeg
  have h1 : ∀ (A B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (𝒮 : Finset (Root Λ)),
      M3.residualDrift S s A B 𝒮 = ∑ b ∈ 𝒮, pairRootDrift S s A B b := fun A B =>
    (hE cstar hc0 hc1 n Λ hcube c hc hdeg M hM1 s A B).1
  have hh1 : 1 ≤ h := by
    have := (hdata w₁ (Set.mem_insert _ _)).2.2.1
    linarith
  have hh : 0 ≤ h := zero_le_one.trans hh1
  have hτh : (1 - s) * h ^ 2 ≤ 1 := tau_mul_height_sq_le _ _ (by linarith) hη0
  -- the bounds at one parameter
  have key : ∀ w ∈ ({w₁, w₂} : Set ℂ),
      IsUnit (1 - ((1 - s : ℝ) : ℂ) • (twoRes (Gf w) (Gf w) * cplx S)) ∧ matOpNorm (traceSolve S s (Gf w)) ≤ 2 ∧
      ∀ G' ∈ ({Gf w, (Gf w)ᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)),
        ‖G'‖ ≤ R ^ 2 * h ^ 2 ∧ (∀ x, ‖siteProj M x * G'‖ ≤ R ^ 2 * h) ∧ (∀ x, ‖G' * siteProj M x‖ ≤ R ^ 2 * h) ∧
        (∀ 𝒮 : Finset (Root Λ), ‖M3.upsilonOn S s G' 𝒮‖ ≤ CD * R ^ 150 * υ) ∧
        (∀ (𝒮 : Finset (Root Λ)) x, ‖siteProj M x * M3.resolventDriftOn S s G' 𝒮‖ +
          ‖M3.resolventDriftOn S s G' 𝒮 * siteProj M x‖ ≤ CD * R ^ 200 * υ * h ^ 3) ∧
        ∀ 𝒮 : Finset (Root Λ), ∀ r ∈ 𝒮, ∀ x : Λ,
          √(∑ r' ∈ 𝒮, ∑ ι ∈ rootDirs r', ‖(cplx S *ᵥ traceCoeff S s G' (direction S ι)) x‖ ^ 2) +
          √(∑ x' : Λ, ∑ ι ∈ rootDirs r, ‖(cplx S *ᵥ traceCoeff S s G' (direction S ι)) x'‖ ^ 2) ≤
            CT * R ^ 30 * υ * h := by
    have key0 : ∀ E ∈ Set.Icc a b, (⟨E, η⟩ : ℂ) ∈ ({w₁, w₂} : Set ℂ) →
        IsUnit (1 - ((1 - s : ℝ) : ℂ) • (twoRes (Gf ⟨E, η⟩) (Gf ⟨E, η⟩) * cplx S)) ∧
        matOpNorm (traceSolve S s (Gf ⟨E, η⟩)) ≤ 2 ∧
        ∀ G' ∈ ({Gf ⟨E, η⟩, (Gf ⟨E, η⟩)ᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)),
          ‖G'‖ ≤ R ^ 2 * h ^ 2 ∧ (∀ x, ‖siteProj M x * G'‖ ≤ R ^ 2 * h) ∧ (∀ x, ‖G' * siteProj M x‖ ≤ R ^ 2 * h) ∧
          (∀ 𝒮 : Finset (Root Λ), ‖M3.upsilonOn S s G' 𝒮‖ ≤ CD * R ^ 150 * υ) ∧
          (∀ (𝒮 : Finset (Root Λ)) x, ‖siteProj M x * M3.resolventDriftOn S s G' 𝒮‖ +
            ‖M3.resolventDriftOn S s G' 𝒮 * siteProj M x‖ ≤ CD * R ^ 200 * υ * h ^ 3) ∧
          ∀ 𝒮 : Finset (Root Λ), ∀ r ∈ 𝒮, ∀ x : Λ,
            √(∑ r' ∈ 𝒮, ∑ ι ∈ rootDirs r', ‖(cplx S *ᵥ traceCoeff S s G' (direction S ι)) x‖ ^ 2) +
            √(∑ x' : Λ, ∑ ι ∈ rootDirs r, ‖(cplx S *ᵥ traceCoeff S s G' (direction S ι)) x'‖ ^ 2) ≤
              CT * R ^ 30 * υ * h := by
      intro E hE hw
      obtain ⟨hF, hDB⟩ := hdata _ hw
      have hbr' := hbr _ hw
      have hWa := hW' ν₀ hν0 hν1 L hLW' ε₂ hε0 hεW' n Λ hcube c hc hdeg M hM1 H' hH' s hs0 hs1 E η hE hη0 hη1
        (gf ⟨E, η⟩) hbr'
      have hDa := hD'' ν₀ hν0 hν1 L hLD' ε₂ hε0 hεD' n Λ hcube c hc hdeg M hM1 H' hH' s hs0 hs1 E η hE hη0 hη1
        (gf ⟨E, η⟩) hbr' υ hυ0 hυ1 hF hDB
      have hTa := hT' ν₀ hν0 hν1 L hLT' ε₂ hε0 hεT' n Λ hcube c hc hdeg M hM1 H' hH' s hs0 hs1 E η hE hη0 hη1
        (gf ⟨E, η⟩) hbr' υ hυ0 hυ1 hF hDB
      have hsolve := hWa.2.1 hDB (Gf ⟨E, η⟩) (Set.mem_insert _ _)
      refine ⟨hsolve.1, hsolve.2.1, fun G' hG' => ?_⟩
      have hW1 := hWa.1 R hR hDB.2.2.1 hDB.2.2.2.1
      have hW2 := hW1.2 G' hG'
      have hD2 := (hDa.1 G' hG').2
      have hT2 := (hTa G' hG').2
      refine ⟨?_, fun x => ?_, fun x => ?_, fun 𝒮 => ?_, fun 𝒮 x => ?_, fun 𝒮 r hr x => (hT2 𝒮 r hr).2.1 x⟩
      · rw [← matOpNorm_eq]
        exact hW2.1
      · rw [← matOpNorm_eq]
        exact (hW2.2.1 x).1
      · rw [← matOpNorm_eq]
        exact (hW2.2.1 x).2
      · rw [← matOpNorm_eq]
        exact (hD2 𝒮).1
      · rw [← matOpNorm_eq, ← matOpNorm_eq]
        exact (hD2 𝒮).2.2.2.1 x
    intro w hw
    rcases hw with rfl | rfl
    · exact key0 E₁ hE₁ (Or.inl rfl)
    · exact key0 E₂ hE₂ (Or.inr rfl)
  have hk₁ := key w₁ (Set.mem_insert _ _)
  have hk₂ := key w₂ (Set.mem_insert_of_mem _ rfl)
  have hG₁ : G₁ ∈ ({Gf w₁, (Gf w₁)ᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) := by
    cases up₁
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hG₂ : G₂ ∈ ({Gf w₂, (Gf w₂)ᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) := by
    cases up₂
    · exact Or.inr rfl
    · exact Or.inl rfl
  refine ⟨fun w hw => (key w hw).1, fun 𝒮 x y => ?_, ?_⟩
  · -- (7.30)
    let Pr : Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Prop := fun G' =>
      ∃ w ∈ ({w₁, w₂} : Set ℂ), G' ∈ ({Gf w, (Gf w)ᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ))
    have hb : ∀ G', Pr G' → _ := fun G' ⟨w, hw, hG'⟩ => (key w hw).2.2 G' hG'
    exact residual_core S hS hsymm hrow hall hM s hs1 h1 hR hυ0 hυ1 hh hτh hCD.le hCT.le Pr G₁ G₂
      ⟨w₁, Set.mem_insert _ _, hG₁⟩ ⟨w₂, Set.mem_insert_of_mem _ rfl, hG₂⟩ (fun G' hG' => (hb G' hG').1)
      (fun G' hG' => (hb G' hG').2.1) (fun G' hG' => (hb G' hG').2.2.1) (fun G' hG' => (hb G' hG').2.2.2.2.1)
      (fun G' hG' => (hb G' hG').2.2.2.2.2) 𝒮 x y
  · -- (7.31) and the box estimate of Lemma 7.7
    intro hw12 hu1 hu2 𝒜 f bQ
    have hG₁eq : G₁ = Gf w₁ := by
      change (if up₁ = true then Gf w₁ else (Gf w₁)ᴴ) = Gf w₁
      rw [hu1]
      rfl
    have hG₂eq : G₂ = (Gf w₁)ᴴ := by
      change (if up₂ = true then Gf w₂ else (Gf w₂)ᴴ) = (Gf w₁)ᴴ
      rw [hu2, hw12]
      rfl
    have hPa := hP cstar hc0 hc1 a b ha hab hb n Λ hcube c hc hdeg M hM1 H' hH' s hs0 hs1 E₁ E₂ η hE₁ hE₂ hη0 hη1
      up₁ up₂ hup gf hbr R hR
      (fun w hw => ⟨(hdata w hw).2.2.2.1, (hdata w hw).2.2.2.2.1, (hdata w hw).2.2.2.2.2.1⟩)
    obtain ⟨hbf, hΦ1, hΦ1', hΦ2, hΦ2'⟩ := hPa.2 hw12 hu1 hu2 𝒜
    have hbf0 : 0 ≤ M3.boxMass (Xp w₁) f := le_of_le_of_eq (sq_nonneg _) hbf.symm
    have hQ0 : 0 ≤ M3.boxQ h (Xp w₁) f := by
      unfold M3.boxQ M3.euclidNormSq
      positivity
    have hbQ0 : 0 ≤ bQ := add_nonneg hbf0 hQ0
    have hsq : √(M3.boxMass (Xp w₁) f) ≤ √bQ := Real.sqrt_le_sqrt (le_add_of_nonneg_right hQ0)
    have hU : ∑ z, M3.uWeight {w₁, w₂} Xp f z ^ 2 ≤ (√2 * h * √bQ) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hbQ0]
      refine (uWeight_sq_le w₁ w₂ hw12 Xp 𝒜 (h := h) (by linarith)).trans ?_
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hbf0) (by positivity)
    have hblk₁ := ((hPa.1 (M3.productPhi G₁ G₂) (Or.inl rfl)).1 f).2.1
    have hblk₂ := ((hPa.1 (M3.productPhi G₂ G₁) (Or.inr rfl)).1 f).2.1
    rw [hG₁eq, hG₂eq] at hblk₁ hblk₂
    have hφ : 0 ≤ R ^ 2 * h ^ 2 * √bQ := by positivity
    refine ⟨fun 𝒮 => ?_, fun D => ?_⟩
    · change √(M3.euclidNormSq (M3.residualDrift S s G₁ G₂ 𝒮 *ᵥ f)) +
          √(M3.euclidNormSq ((M3.residualDrift S s G₁ G₂ 𝒮)ᵀ *ᵥ f)) ≤ _
      rw [residual_transpose S hsymm s G₁ G₂ 𝒮, hG₁eq, hG₂eq]
      obtain ⟨hnG, hPG, hQG, hΥG, -, hTG⟩ := hk₁.2.2 (Gf w₁) (Or.inl rfl)
      obtain ⟨hnH, hPH, hQH, hΥH, -, hTH⟩ := hk₁.2.2 (Gf w₁)ᴴ (Or.inr rfl)
      have hΦa : ∑ p, ∑ q, ‖(Gf w₁ * orbDiag (M := M) f * (Gf w₁)ᴴ) p q‖ ^ 2 ≤ M * (R ^ 2 * h ^ 2 * √bQ) ^ 2 :=
        hs_le_of_schatten hM _ ((hΦ1.trans_le hΦ1').trans (mul_le_mul_of_nonneg_left hsq (by positivity)))
      have hΦb : ∑ p, ∑ q, ‖((Gf w₁)ᴴ * orbDiag (M := M) f * Gf w₁) p q‖ ^ 2 ≤ M * (R ^ 2 * h ^ 2 * √bQ) ^ 2 :=
        hs_le_of_schatten hM _ ((hΦ2.trans_le hΦ2').trans (mul_le_mul_of_nonneg_left hsq (by positivity)))
      have e1 := box_core S hS hsymm hrow hM s hs1 (Gf w₁) (Gf w₁)ᴴ (h1 _ _) hR hυ0 hυ1 hh hτh hCD.le hCT.le hPG hQH
        hnH hΥG hΥH hTG hTH f hΦa _ (block_hs_le hM _ _ hblk₁) hU 𝒮
      have e2 := box_core S hS hsymm hrow hM s hs1 (Gf w₁)ᴴ (Gf w₁) (h1 _ _) hR hυ0 hυ1 hh hτh hCD.le hCT.le hPH hQG
        hnG hΥH hΥG hTH hTG f hΦb _ (block_hs_le hM _ _ hblk₂) hU 𝒮
      have hK : 0 ≤ R ^ 154 * υ * h ^ 3 * √bQ := by positivity
      calc _ ≤ (2 * CD + 16 * CT + CT ^ 2) * R ^ 154 * υ * h ^ 3 * √bQ +
            (2 * CD + 16 * CT + CT ^ 2) * R ^ 154 * υ * h ^ 3 * √bQ := add_le_add e1 e2
        _ = 2 * (2 * CD + 16 * CT + CT ^ 2) * (R ^ 154 * υ * h ^ 3 * √bQ) := by ring
        _ ≤ max (2 * (2 * CD + 16 * CT + CT ^ 2)) CN * (R ^ 154 * υ * h ^ 3 * √bQ) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hK
        _ = _ := by ring
    · have hNa := hN' ν₀ hν0 hν1 L hLN' n Λ hcube c hc hdeg M hM1 H' hH' s hs0 hs1 E₁ E₂ η hE₁ hE₂ hη0 hη1 up₁ up₂
        hup gf υ hυ0 hυ1 hbr (fun w hw => ⟨(hdata w hw).2.2.2.1, (hdata w hw).2.2.2.2.1, (hdata w hw).2.2.2.2.2.1,
          (key w hw).1, (key w hw).2.1, (hdata w hw).1⟩) D
      refine (hNa.2.2 hw12 hu1 hu2 𝒜).trans ?_
      have hK : 0 ≤ R ^ 8 * υ * h ^ 4 * bQ := mul_nonneg (by positivity) hbQ0
      calc CN * R ^ 8 * υ * h ^ 4 * bQ = CN * (R ^ 8 * υ * h ^ 4 * bQ) := by ring
        _ ≤ max (2 * (2 * CD + 16 * CT + CT ^ 2)) CN * (R ^ 8 * υ * h ^ 4 * bQ) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hK
        _ = _ := by ring

end QD.M3Residual
