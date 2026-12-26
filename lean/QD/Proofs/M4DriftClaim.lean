module

public import QD.Statements.M4.M4DriftClaim
public import QD.Statements.M3.M3Drift

/-!
# Proof of `QD.M4DriftClaim.Stmt` (claim `M4DriftClaim`)

(8.3) and (8.9) give (7.2); then this is Lemma 7.5 with all roots.
-/

public section

open scoped Matrix

namespace QD.M4DriftClaim

theorem proof : QD.M3Drift.Stmt → QD.M4DriftClaim.Stmt := by
  intro hdrift cstar hcs hcs' a b ha hab hb
  obtain ⟨C, L₀, ε₂₀, hC, hL₀, hε, H⟩ := hdrift cstar hcs hcs' a b ha hab hb
  refine ⟨C, L₀, ε₂₀, hC, hL₀, hε, fun Cq hCq => ?_⟩
  obtain ⟨Cq', hCq', H'⟩ := H Cq hCq
  refine ⟨Cq', hCq', ?_⟩
  intro ν₀ hν₀ hν₀' L hL ε₂ hε₂ hε₂' n Λ hΛ c hc hdeg M hM E η hE hη0 hη1 s₀ s hs₀ hss hs1 _ H₀ H1 g₀ g _ hH1 _ hg
    υ hυ0 hυ1 S z G₀ G h m R hbasic hblock him hpm hpp f γ qmax hdisp hfour G' hG'
  have hdata : M3.DataBounds S s η m n L R ε₂ G g :=
    ⟨hbasic.1, hbasic.2.1, hblock, him, hpm, hpp⟩
  obtain ⟨hzero, hk⟩ := H' ν₀ hν₀ hν₀' L hL ε₂ hε₂ hε₂' n Λ hΛ c hc hdeg M hM H1 hH1 s (by linarith) hs1 E η hE hη0
    hη1 g hg υ hυ0 hυ1 hfour hdata
  obtain ⟨hunit, hz⟩ := hzero G' hG'
  refine ⟨hunit, (hz Finset.univ).1, fun k hkq => ?_⟩
  obtain ⟨-, -, hW, hP, hB⟩ := hk f γ qmax hdisp G' hG' Finset.univ k hkq
  exact ⟨hW, fun x => (add_comm _ _).trans_le (hP x), hB⟩

end QD.M4DriftClaim
