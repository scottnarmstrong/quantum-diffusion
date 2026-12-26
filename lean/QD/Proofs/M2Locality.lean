module

public import QD.Statements.M3.M2Locality
public import QD.Statements.M2.M2Continuation
public import QD.Statements.M2.M2Inverses
public import QD.Statements.M2.M2Ito
public import QD.Statements.Exist.ExistResidualDrift
public import QD.Lib.LocalityData
public import QD.Lib.LocalityDrift

/-!
# Proof of Lemma 7.10: localization at one root

The resolvents have band approximations in operator norm (Schur test on blocks), hence so do
all undifferentiated factors, the inverses by (6.33) with a degree a multiple of `1 + log 𝖶`. Every coefficient at a
root contains a direction of that root, which localizes both sites of the term; the exponents of `𝖶` lost in the fixed number of
operations are recovered by the choice of the input accuracy.
-/

public section

open scoped Matrix ComplexOrder NNReal ComplexConjugate Matrix.Norms.L2Operator

namespace QD.M2Locality

open QD.Lib.Approx QD.Lib.TransformLine QD.Lib.PairBounds QD.Lib.Locality

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

theorem proof : QD.M2Continuation.Stmt → QD.M2Inverses.Stmt → QD.M2Ito.Stmt → QD.ExistResidualDrift.Stmt →
    QD.M2Locality.Stmt := by
  intro _ hInv _ _ cstar hc0 _ a b ha hab hb K A _ hA p hp
  obtain ⟨q, hq, Cp, C, hCp, hC, H⟩ := data hInv cstar hc0 a b ha hab hb K A hA p hp
  refine ⟨q, hq, Cp, C, hCp, hC, fun W hW n Λ _ cf hcf hdeg M hM1 hMK E₁ E₂ η hE₁ hE₂ hη hη1
    up₁ up₂ hup s s' hs0 hss hs1 H' gf _ 𝒢 b' hb' => ?_⟩
  intro S 𝒬 τ' ζ₁ ζ₂ mζ Gf G₁ G₂ z₁ z₂ m₁ m₂ X 𝒴 Δ vs p₀ T NormInv hres hNI hNX hNX' near locS locO locV D₀ D𝒬 r
  obtain ⟨u, δ, U, V, hSc, hWalk, hP, -, hbU, hUV', hD₀, hD𝒬, hsmall, hWK, hopp⟩ := H W hW Λ cf hcf hdeg M hM1
    hMK E₁ E₂ η hE₁ hE₂ hη hη1 up₁ up₂ hup s s' hs0 hss hs1 H' gf 𝒢 b' hb' hres hNI hNX hNX' r
  change 12 * U ≤ D₀ at hD₀
  change 21 * V ≤ D𝒬 at hD𝒬
  have hδ : 0 ≤ δ := hSc.hδ
  have hU1 : 1 ≤ U := hSc.hU
  have hu : 3 ≤ u := hSc.hu
  have hM : (M : ℝ) ≤ W ^ u := hSc.hM
  have h1s : 0 ≤ 1 - s := by linarith
  have h1s1 : 1 - s ≤ 1 := by linarith
  have hds : 0 ≤ s' - s := by linarith
  have hds1 : s' - s ≤ 1 := by linarith
  have hS : ∀ (R : ℝ) (N : ℕ) (Z : Matrix Λ Λ ℂ), Ap W δ opn (Supp id r.site R) N Z → N ≤ 1000 * u →
      ∀ D, R ≤ D → locS D r Z := fun _ N _ h hN _ hD => siteLoc_of_ap h (hsmall N hN) hD
  have hO : ∀ (R : ℝ) (N : ℕ) (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ), Ap W δ hsS (Supp Prod.fst r.site R) N Z →
      N ≤ 1000 * u → ∀ D, R ≤ D → locO D r Z := fun _ N _ h hN _ hD => orbLoc_of_ap h (hsmall N hN) hD
  have hVec : ∀ (R : ℝ) (N : ℕ) (f : Λ → ℂ), Ap W δ l2S (VSupp r.site R) N f → N ≤ 1000 * u →
      ∀ D, R ≤ D → locV D r f := fun _ N _ h hN _ hD => vecLoc_of_ap h (hsmall N hN) hD
  have hR1 := hP.left
  have hR2 := hP.right
  have hdir : ∀ ι ∈ M7.directionSet r, (ι : CubeDirection Λ M).root = r := fun ι hι => (Finset.mem_filter.1 hι).2
  refine ⟨⟨fun G' hG' => ?_, fun ι hι => ?_, ?_, ?_⟩, fun hne hden hT => ?_⟩
  · have hR : ResOK W δ U u S s G' := by
      rcases Set.mem_insert_iff.1 hG' with rfl | h
      · exact hR1
      · rw [Set.mem_singleton_iff] at h
        rw [h]
        exact hR2
    have hdr := ap_drift_coeffs hSc hWalk h1s h1s1 hR r
    refine ⟨fun ι hι => ?_, ?_, ?_⟩
    · have h := ap_direction_coeffs hSc hWalk h1s h1s1 hR r ι (hdir ι hι)
      exact ⟨hO _ _ _ h.2.2.2.2 (by omega) _ (by linarith), hVec _ _ _ h.2.1 (by omega) _ (by linarith)⟩
    · exact hO _ _ _ hdr.2 (by omega) _ (by linarith)
    · exact hVec _ _ _ hdr.1 (by omega) _ (by linarith)
  · have h := ap_pairNoise hSc hWalk h1s h1s1 hP r ι (hdir ι hι)
    exact ⟨hS _ _ _ h.1 (by omega) _ (by linarith), hS _ _ _ h.2.1 (by omega) _ (by linarith)⟩
  · have h := ap_pairDrift hSc hWalk h1s h1s1 hds hds1 hP r
    exact hS _ _ _ h.1 (by omega) _ (by linarith)
  · have h := ap_pairDrift hSc hWalk h1s h1s1 hds hds1 hP r
    exact hS _ _ _ h.2.1 (by omega) _ (by linarith)
  -- opposite signs
  obtain ⟨F, htrans⟩ := hopp hne hden hT
  have hTeq : T = transformT 𝒬 (1 - s') Δ vs (M7.contPoint S s s' G₁ G₂).1 := rfl
  have h𝒴eq : 𝒴 = Matrix.of (M7.contPoint S s s' G₁ G₂).2 := rfl
  obtain ⟨hcoefN, hcoefD⟩ := coef_of hSc hWalk hs0 hss hs1 hP hUV' r
  have hcard : ((M7.directionSet r : Finset (CubeDirection Λ M)).card : ℝ) ≤ W ^ (3 * u) :=
    card_directionSet_le_pow r hW (by omega) hM
  refine ⟨fun ι hι => ?_, ?_, fun hNM => ?_⟩
  · exact hS _ _ _ (ap_centredNoise hTeq h𝒴eq F ι (hcoefN ι hι)) (by omega) _ (by linarith)
  · exact hS _ _ _ (ap_centredDrift hTeq h𝒴eq F hcoefN hcoefD hcard) (by omega) _ (by linarith)
  -- the centred `𝒞`
  have hWi := htrans hNM
  have hC := ap_comparison hTeq h𝒴eq F hWi hNM.1 hcoefN hcoefD hcard
  intro Φ
  have hΦ : Φ = centredComp S 𝒬 (1 - s') Δ vs := rfl
  rw [hΦ]
  exact ⟨hC.1, fun ι hι => hS _ _ _ (hC.2.1 ι hι) (by omega) _ hD𝒬, hS _ _ _ hC.2.2 (by omega) _ hD𝒬⟩

end QD.M2Locality
