module

public import QD.Proofs.Persist.SchattenChain
public import QD.Proofs.Persist.InstGen
public import QD.Proofs.Persist.PieceNorm

/-!
# Persistence: the Schatten test on one piece, normalized

Proposition 8.11 (Steps 1 and 2 for the Schatten test, "by the integrated form of
(6.23)"). `QD.Persist.schatten_chain` (with the forcing constant `C` of Lemma 6.7, chosen first) gives
`QD.Persist.ChainBound` for the Schatten test `Φ(Z) = ‖P_l W^{1/2} Z^{[k]} W^{1/2} P_r‖²_{2q}` of Lemma 8.18, and
`QD.Persist.Setup.piece_gen` passes it to the input path up to the exit time. The normalization `Ξ = ξ` is deterministic
(`γ_{|k|}² 𝖿² h⁴`); the bounds of Lemma 8.18 where the bounds hold are the hypothesis `hF` (drift with forcing `≤ B Ξ`,
bracket `≤ Bv Ξ²`), Step 1 is `B ≤ c_f r + K h²`. The event is divided by `Ξ` as in `QD.Persist.Setup.piece_norm`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Matrix NNReal ENNReal

namespace QD.Persist

open QD.Lib.BranchRegularity

/-- **The Schatten test on one piece, normalized.** -/
theorem schatten_piece (hS2 : QD.M2Schatten.Stmt) (hM2 : QD.M2Ito.Stmt) (hIto : QD.ItoFormula.Stmt)
    (hMax : QD.M2Maximal.Stmt) (hEx : QD.ItoIntegralExists.Stmt) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {cstar a₀ b₀ : ℝ} {n : ℕ} {c : Cond} {E η : ℝ} {cont : Bool}
      {L R ε₂ δ J s₀ : ℝ} {sIn sFin : ℝ≥0} {qpol qstar qmaxIn : ℕ} {Cd : ℝ} {further : List (ℕ × ℝ)} {T : Finset ℝ≥0}
      {qmax : ℝ≥0 → ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
      {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} {H₀ : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₀ : Ω → Λ → ℂ}
      {H' Hpre : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g gpre : ℝ≥0 → Ω → Λ → ℂ},
    Setup cstar a₀ b₀ n c E η cont L R ε₂ δ J s₀ sIn sFin qpol qstar qmaxIn Cd further T qmax P ℱ W H₀ g₀ H' Hpre g
      gpre →
    ∀ {a b : ℝ≥0}, sIn ≤ a → a < b → b ≤ sFin → (∀ u ∈ T, ¬ (a < u ∧ u < b)) →
    ∀ (q : ℕ), 1 ≤ q → ∀ (k : Fin 3 → ℕ) (Pl Pr : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (adj : Bool),
    Measurable[ℱ.rightCont a] g₀ →
    ∀ {A : Set Ω}, MeasurableSet[ℱ.rightCont a] A →
    ∀ {ξ r B Bv v : ℝ → ℝ} {cf K V x : ℝ}, 0 ≤ cf → 0 ≤ K → 0 < V → 0 < x → 16 * V ≤ x ^ 2 →
    let S := walkMatrix c Λ
    let z : ℂ := ⟨E, η⟩
    let hf : ℝ → ℝ := fun t => heightLength (1 - t) η
    let G : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => shiftedResolvent (H' t ω) S t z (g t ω)
    let Gpc : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => by
      classical exact if t = b ∧ b ∈ T then shiftedResolvent (Hpre b ω) S b z (gpre b ω) else G t ω
    let ok : Ω → ℝ → Prop := fun ω t => okAt cont n L R ε₂ η (if 0 < η then scStieltjes z else mscBoundary E) z S J
      sIn sFin qpol qstar Cd further qmax (g₀ ω) (shiftedResolvent (H₀ ω) S s₀ z (g₀ ω)) (fun t => H' t ω)
      (fun t => g t ω) t
    let Φ : (Λ → ℂ) → ((Λ × Fin M) → (Λ × Fin M) → ℂ) → ℝ := fun g Z =>
      schattenNorm (2 * q) (Pl * M4.weightedDisplaced S g (fun _ => 1) k (Matrix.of Z) * Pr) ^ 2
    let Bn : (Λ → ℂ) → ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → CubeDirection Λ M →
        Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun g s G ι =>
      Pl * M4.weightedDisplaced S g (fun _ => 1) k
        (if adj then (resolventNoise S s G ι)ᴴ else resolventNoise S s G ι) * Pr
    let X : Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Ω → ℝ := fun G ω => Φ (g₀ ω) (Matrix.of.symm (if adj then Gᴴ else G))
    -- Lemma 8.18 where the bounds hold
    (∀ ω (t : ℝ≥0), a ≤ t → t < b → ok ω t →
      (∀ u, (a : ℝ) ≤ u → u ≤ b → 0 < ξ u) ∧
      (∀ t₁ t₂, (a : ℝ) ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ b → ∫ u in t₁..t₂, r u ≤ Real.log (ξ t₂) - Real.log (ξ t₁)) ∧
      fderiv ℝ (Φ (g₀ ω)) (Matrix.of.symm (if adj then (G t ω)ᴴ else G t ω))
          (Matrix.of.symm (if adj then (resolventDrift S t (G t ω))ᴴ else resolventDrift S t (G t ω))) +
          C * q * max (schattenNorm q (∑ ι, (Bn (g₀ ω) t (G t ω) ι)ᴴ * Bn (g₀ ω) t (G t ω) ι))
            (schattenNorm q (∑ ι, Bn (g₀ ω) t (G t ω) ι * (Bn (g₀ ω) t (G t ω) ι)ᴴ)) ≤ B t * ξ t ∧
      ∑ ι, fderiv ℝ (Φ (g₀ ω)) (Matrix.of.symm (if adj then (G t ω)ᴴ else G t ω))
          (Matrix.of.symm (if adj then (resolventNoise S t (G t ω) ι)ᴴ else resolventNoise S t (G t ω) ι)) ^ 2 ≤
        Bv t * ξ t ^ 2) →
    (∀ u ∈ Icc (a : ℝ) b, 0 ≤ r u) → ContinuousOn r (Icc (a : ℝ) b) →
    -- Step 1 ((8.31)) and the deterministic variance
    (∀ u, (a : ℝ) ≤ u → u ≤ b → B u ≤ cf * r u + K * hf u ^ 2) →
    (∀ u, (a : ℝ) ≤ u → u ≤ b → hf u ≤ n → Bv u ≤ v u) →
    IntervalIntegrable v volume a b → (∀ s ∈ Icc (a : ℝ) b, 0 ≤ v s) → ∫ s in (a : ℝ)..b, v s ≤ V →
    P (A ∩ {ω | ∃ t : ℝ≥0, a < t ∧ t ≤ b ∧ (t : ℝ) ≤ M4.exitTime sIn sFin (ok ω) ∧
        ξ a / ξ t * (X (G a ω) ω / ξ a) + cf * (1 - ξ a / ξ t) + K * (∫ s in (a : ℝ)..t, hf s ^ 2) + 2 * x <
          X (Gpc t ω) ω / ξ t}) ≤
      ENNReal.ofReal (2 * Real.exp (-(x ^ 2 / (16 * V)))) * P A := by
  obtain ⟨C, hC, hch⟩ := schatten_chain hS2 hM2 hIto hMax hEx
  refine ⟨C, hC, ?_⟩
  intro Λ M cstar a₀ b₀ n c E η cont L R ε₂ δ J s₀ sIn sFin qpol qstar qmaxIn Cd further T qmax Ω mΩ P ℱ W H₀ g₀ H'
    Hpre g gpre hS a b ha hab hb hT q hq k Pl Pr adj hg₀m A hA ξ r B Bv v cf K V x hcf hK0 hV0 hx0 hx S z hf G Gpc ok
    Φ Bn X hF hr0 hr hK hBv hvi hv0 hV
  have ha' : (sIn : ℝ) ≤ a := NNReal.coe_le_coe.2 ha
  have hbF : (b : ℝ) ≤ sFin := NNReal.coe_le_coe.2 hb
  have hcontb := continuousOn_heightLength (hS.pos_of_le hbF)
  have he : IntervalIntegrable (fun s => K * hf s ^ 2) volume a b := by
    refine ContinuousOn.intervalIntegrable (continuousOn_const.mul ((hcontb.mono fun s hs => ?_).pow 2))
    rw [uIcc_of_le (NNReal.coe_le_coe.2 hab.le)] at hs
    exact hs.2
  have hW' : IsBrownianFamily P ℱ.rightCont W := hS.hBRC Ω mΩ P ℱ _ W hS.hW
  -- the deterministic data, read off Lemma 8.18 at a path with the bounds at `a`
  have hdet : (∃ ωo, ok ωo a) → (∀ t ∈ Icc (a : ℝ) b, 0 < ξ t) ∧
      (∀ t₁ t₂, (a : ℝ) ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ b → ∫ t in t₁..t₂, r t ≤ Real.log (ξ t₂) - Real.log (ξ t₁)) := by
    rintro ⟨ωo, hok⟩
    obtain ⟨hpos, hrate, -⟩ := hF ωo a le_rfl hab hok
    exact ⟨fun t ht => hpos t ht.1 ht.2, fun t₁ t₂ h1 h12 h2 => hrate t₁ t₂ h1 h12 h2⟩
  have hchain := fun h : (∃ ωo, ok ωo a) => hch q hq hS.hc0 hS.hc1 hS.ha₀ hS.hab₀ hS.hb₀ hS.hcube hS.hc hS.hdeg hS.hM
    (z := z) hS.hE hS.hη hS.hη1 hW' (hS.hsIn0.trans_le ha) hab.le (hbF.trans hS.hsF1) hg₀m k Pl Pr adj
    (cn := fun _ => 1) measurable_const (fun _ => one_pos) (hdet h).1 hr0 hr (hdet h).2 hcf he hvi hv0 hV hV0 hx0 hx
    hA
  have key := hS.piece_gen ha hab hb hT hchain ?_ ?_
  · refine le_trans (measure_mono ?_) key
    rintro ω ⟨hωA, t, h1, h2, h3, hbad⟩
    refine ⟨hωA, t, h1, h2, h3, ?_⟩
    have haF : (a : ℝ) ≤ sFin := NNReal.coe_le_coe.2 (hab.le.trans hb)
    have hta : (a : ℝ) < t := h1
    by_cases hok : ok ω a
    swap
    · have := exitTime_le_of_not_ok ha' haF hok
      exact absurd (h3.trans this) (not_le.2 hta)
    obtain ⟨hξ, -⟩ := hdet ⟨ω, hok⟩
    have hξa := hξ a ⟨le_rfl, NNReal.coe_le_coe.2 hab.le⟩
    have hξt := hξ t ⟨hta.le, NNReal.coe_le_coe.2 h2⟩
    have hmax : (∫ s in (a : ℝ)..t, max (K * hf s ^ 2) 0) = K * ∫ s in (a : ℝ)..t, hf s ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun s _ => max_eq_left (by positivity)
    by_contra hle
    have hle' : X (Gpc t ω) ω ≤ X (G a ω) ω + cf * (ξ t - ξ a) + ξ t * (K * ∫ s in (a : ℝ)..t, hf s ^ 2) +
        2 * x * ξ t := by
      have h := not_lt.1 hle
      simp only [one_mul, hmax] at h
      linarith
    have key := comparison_div hξa hξt hle'
    linarith
  · intro ω s h1 h2 hok
    have hs1 : a ≤ s := h1.le
    have hs2 : s ≤ b := h2.le
    obtain ⟨hpos, -, hd, -⟩ := hF ω s hs1 h2 hok
    have hp0 := hpos s (NNReal.coe_le_coe.2 hs1) (NNReal.coe_le_coe.2 hs2)
    change _ ≤ 1 * ξ s * (cf * r s + K * hf s ^ 2)
    rw [one_mul]
    calc _ ≤ B s * ξ s := hd
      _ ≤ (cf * r s + K * hf s ^ 2) * ξ s :=
        mul_le_mul_of_nonneg_right (hK s (NNReal.coe_le_coe.2 hs1) (NNReal.coe_le_coe.2 hs2)) hp0.le
      _ = _ := mul_comm _ _
  · intro ω s h1 h2 hok
    have hs1 : a ≤ s := h1
    have hs2 : s ≤ b := h2.le
    obtain ⟨-, -, -, hbk⟩ := hF ω s hs1 h2 hok
    have hn : hf s ≤ n := hok.2.2.2.1.2.2.2.2.1
    change _ ≤ (1 * ξ s) ^ 2 * v s
    rw [one_mul]
    calc _ ≤ Bv s * ξ s ^ 2 := hbk
      _ ≤ v s * ξ s ^ 2 :=
        mul_le_mul_of_nonneg_right (hBv s (NNReal.coe_le_coe.2 hs1) (NNReal.coe_le_coe.2 hs2) hn) (sq_nonneg _)
      _ = _ := mul_comm _ _

end QD.Persist
