module

public import QD.Proofs.M3Boxdrift.Final
public import QD.Proofs.M3Boxdrift.Inputs
public import QD.Statements.M3.M3Boxdrift
public import QD.Statements.M2.M2Continuation
public import QD.Statements.M3.M3Noise
public import QD.Statements.M3.M3Residual
public import QD.Statements.M3.M3Ward
public import QD.Statements.M3.M3BoxaltClaim
public import QD.Statements.M3.M3NoisealtClaim
public import QD.Statements.Background.ItoFormula

/-!
# Proof of Lemma 7.9 (the drift of the box quantity)

§7.4. (6.8) decomposes `X⁺ = 𝒳(G, G^*)` with drift `X⁺ S X⁺ + X_res`; Itô's formula for
`𝖰_f = (1 + η - t) B_f(X⁺, X⁺)` gives (7.35) (`QD.M3Boxdrift.stoch`). The residual and noise box bounds
(`QD.M3Residual.Stmt`), the row and column sums of `|X⁺|` and the solve at `G^*` (`QD.M3Ward.Stmt`) and the comparison with
`K⁺` give both lines of (7.34) (`QD.M3Boxdrift.final_point`).
-/

public section

open MeasureTheory

namespace QD.M3Boxdrift

theorem proof : QD.M2Continuation.Stmt → QD.M3Noise.Stmt → QD.M3Residual.Stmt → QD.M3Ward.Stmt →
    QD.M3BoxaltClaim.Stmt → QD.M3NoisealtClaim.Stmt → QD.ItoFormula.Stmt → QD.M3Boxdrift.Stmt := by
  intro hCont _ hRes hWard _ _ hIto a b ha hab hb cstar hc0 hc1
  obtain ⟨CV₁, L₁, ε₁, hCV₁, hL₁, hε₁, hres⟩ := res_box hRes ha hab hb hc0 hc1
  obtain ⟨L₂, ε₂', hL₂, hε₂', hward⟩ := ward_box hWard ha hab hb hc0 hc1
  refine ⟨CV₁, max L₁ L₂, min ε₁ ε₂', hCV₁, le_max_of_le_left hL₁, lt_min hε₁ hε₂', ?_⟩
  intro CV hCV CP hCP ν₀ hν0 hν1 L hL ε₂ hε0 hε₂ n Λ hΛ c hc hdeg M hM E η hE hη0 hη1 𝒜 _ Ω mΩ P ℱ W hW sIn σ hσ
    hsσ hσ1 H' g υ
  dsimp only
  intro hHm hHh hHf _ hgc _ hlive
  have hLa : L₁ ≤ L := (le_max_left _ _).trans hL
  have hLb : L₂ ≤ L := (le_max_right _ _).trans hL
  have hεa : ε₂ ≤ ε₁ := hε₂.trans (min_le_left _ _)
  have hεb : ε₂ ≤ ε₂' := hε₂.trans (min_le_right _ _)
  have hR : 1 ≤ M3.lengthR L ν₀ := one_le_lengthR (by linarith) hν0.le
  have hc' : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  have hHherm : ∀ t ω, sIn ≤ t → (H' t ω).IsHermitian := fun t ω ht => by
    rw [hHf t ω ht]
    exact isHermitian_input _ (hHh ω) _
  have hle1 : ∀ t ω, t ≤ σ ω → (t : ℝ) ≤ 1 := fun t ω h => (NNReal.coe_le_coe.2 h).trans (hσ1 ω)
  have hpt := fun t ω (h1 : sIn ≤ t) (h2 : t ≤ σ ω) =>
    And.intro (hres ν₀ hν0 hν1 L hLa ε₂ hε0 hεa n Λ hΛ c hc hdeg M hM (H' t ω) (hHherm t ω h1) t t.2 (hle1 t ω h2)
        E η hE hη0 hη1 (g t ω) (υ t ω) (hlive t ω ⟨h1, h2⟩).2.1 (hlive t ω ⟨h1, h2⟩).2.2.1
        (hlive t ω ⟨h1, h2⟩).1 (hlive t ω ⟨h1, h2⟩).2.2.2.1 (hlive t ω ⟨h1, h2⟩).2.2.2.2.1)
      (hward ν₀ hν0 hν1 L hLb ε₂ hε0 hεb n Λ hΛ c hc hdeg M hM (H' t ω) (hHherm t ω h1) t t.2 (hle1 t ω h2)
        E η hE hη0 hη1 (g t ω) (hlive t ω ⟨h1, h2⟩).1 (hlive t ω ⟨h1, h2⟩).2.2.2.2.1)
  obtain ⟨κ, Mart, hMart, hae⟩ := stoch hCont hIto ha hab hb hc0 hc1 hΛ hc hdeg hM hE hη0 hη1 (indicator 𝒜) hW hσ hsσ
    hσ1 hHm hHh hHf hgc fun t ω h1 h2 =>
      ⟨(hlive t ω ⟨h1, h2⟩).1, (hpt t ω h1 h2).1.1, (hpt t ω h1 h2).2.2.2⟩
  refine ⟨fun t ω => driftQ (walkMatrix c Λ) (indicator 𝒜) (1 + η) t (resPath c ⟨E, η⟩ H' g t ω), κ, Mart, hMart, ?_⟩
  filter_upwards [hae] with ω hω t ht
  obtain ⟨hI, hbox, hκ⟩ := hω t ht.1 ht.2
  obtain ⟨hbr, hυ0, -, -, -, hXK, hKcol, hsmall⟩ := hlive t ω ht
  obtain ⟨⟨-, hrb⟩, hcol, hrow, -⟩ := hpt t ω ht.1 ht.2
  have hτ := height_pos hbr hη0 (hle1 t ω ht.2)
  have hτs := height_pos (hlive sIn ω ⟨le_rfl, hsσ ω⟩).1 hη0 (hle1 sIn ω (hsσ ω))
  obtain ⟨hdr, hk⟩ := final_point c hc' hdeg _ 𝒜 _ hτ hR hCV₁ hCV hCP hυ0 hcol hrow (hrb 𝒜).1 (hrb 𝒜).2 hXK hKcol
    hsmall
  refine ⟨hI, ?_, hdr, ?_⟩
  · rw [boxQ_eq _ _ hτ, boxQ_eq _ _ hτs]
    exact hbox
  · simp only [hκ]
    exact hk

end QD.M3Boxdrift
