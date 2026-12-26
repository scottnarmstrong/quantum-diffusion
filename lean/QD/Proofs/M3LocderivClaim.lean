module

public import QD.Statements.M3.M3LocderivClaim
public import QD.Statements.M3.M2Locality
public import QD.Statements.M2.M2Continuation
public import QD.Statements.M2.M2Inverses
public import QD.Statements.M2.M2Ito
public import QD.Lib.LocalityData
public import QD.Lib.LocalityDrift

/-!
# Proof of claim `M3LocderivClaim`: localization of a derivative in a Hermitian input direction

§7.5. The data of Lemma 7.10 (Step 1) are used unchanged. In Step 2 the direction `Y''` is put in
Hilbert–Schmidt norm, with both sites within `b'` of the root; hence the derivative of each resolvent, of the trace vector, of `X`
and of `𝒴` is localized. Step 3 then applies to the derivatives of the centred matrices in the resulting direction of `(v, 𝒴)`.
-/

public section

open scoped Matrix ComplexOrder NNReal ComplexConjugate Matrix.Norms.L2Operator

namespace QD.M3LocderivClaim

open QD.Lib.Approx QD.Lib.Locality

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {W δ U V s s' : ℝ} {u : ℕ} {S : Matrix Λ Λ ℝ}
  {G G₁ G₂ Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {x0 : Λ}

/-- The derivatives of the trace vector and of one resolvent in a direction `Y` localized near `x0`. -/
private lemma ap_input (h : Scales M W δ U u) (hS : WalkOK S) (hs0 : 0 ≤ 1 - s) (hs1 : 1 - s ≤ 1)
    (hG : ResOK W δ U u S s G) (hY : Ap W δ hsS (Supp Prod.fst x0 U) u Y) :
    Ap W δ l2S (VSupp x0 (4 * U)) (12 * u) (inputTraceDrift S s G Y) ∧
    Ap W δ hsS (Supp Prod.fst x0 (6 * U)) (18 * u) (inputDrift S s G Y) := by
  have hW := h.hW
  have hδ := h.hδ
  have hU := h.hU
  have hu := h.hu
  have hGYG : Ap W δ hsS (Supp Prod.fst x0 (2 * U)) (4 * u) (G * Y * G) :=
    ap_sand_hs hG.band hY hG.band hW hδ (by linarith) (by linarith) (by omega)
  have hf : Ap W δ l2S (VSupp x0 (4 * U)) (12 * u) (inputTraceDrift S s G Y) :=
    (ap_mulVec (E := 4 * U) (K := 12 * u) hG.solve (ap_siteTraces h.hM1 hGYG hW hδ le_rfl) hW hδ (by linarith)
      (by omega)).neg fun _ => VSupp.neg
  have hSf : Ap W δ l2S (VSupp x0 (5 * U)) (13 * u) (cplx S *ᵥ inputTraceDrift S s G Y) :=
    ap_mulVec (hS.ap h) hf hW hδ (by linarith) (by omega)
  have hsqrt : √(M : ℝ) ≤ W ^ u := by
    have h1 : (1 : ℝ) ≤ M := by exact_mod_cast h.hM1
    refine le_trans ?_ h.hM
    rw [Real.sqrt_le_left (by linarith)]
    exact le_self_pow₀ h1 two_ne_zero
  have hdiag : Ap W δ hsS (Supp Prod.fst x0 (5 * U)) (14 * u)
      (orbDiag (cplx S *ᵥ inputTraceDrift S s G Y) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :=
    ap_orbDiag hSf hsqrt hW hδ (by omega)
  have hmod : Ap W δ hsS (Supp Prod.fst x0 (5 * U)) (15 * u)
      (Y - ((1 - s : ℝ) : ℂ) • orbDiag (cplx S *ᵥ inputTraceDrift S s G Y)) := by
    have h2 := ap_csmul (M := 14 * u) hdiag hW hδ hsS_smul (c := ((1 - s : ℝ) : ℂ)) (k := 0)
      (norm_coe_le_pow hW hs0 hs1) (fun _ => Supp.smul _) (by omega)
    have hY' : Ap W δ hsS (Supp Prod.fst x0 (5 * U)) u Y := hY.imp fun _ hz => hz.mono (by linarith)
    exact hY'.sub h2 hW hδ (fun _ _ => Supp.add) (fun _ => Supp.neg) (by omega) (by omega)
  refine ⟨hf, ?_⟩
  exact (ap_sand_hs (E := 6 * U) (M := 18 * u) hG.band hmod hG.band hW hδ (by linarith) (by linarith) (by omega)).neg
    fun _ => Supp.neg

/-- The derivative of `v` from the derivatives of the two trace vectors. -/
private lemma ap_gap {D : ℝ} {N : ℕ} {f g : Λ → ℂ} (hf : Ap W δ l2S (VSupp x0 D) N f)
    (hg : Ap W δ l2S (VSupp x0 D) N g) (hW : 2 ≤ W) (hδ : 0 ≤ δ) : Ap W δ l2S (VSupp x0 D) (N + 1) (traceGap f g) := by
  have e : traceGap f g = (2 * Complex.I)⁻¹ • (f - g) := by
    funext x
    exact div_eq_inv_mul _ _
  have hhalf : ‖(2 * Complex.I)⁻¹‖ ≤ 1 := by
    rw [norm_inv, norm_mul, Complex.norm_I, mul_one, Complex.norm_two]
    norm_num
  have hsub := hf.sub hg (M := N + 1) hW hδ (fun _ _ => VSupp.add) (fun _ => VSupp.neg) (by omega) (by omega)
  rw [e]
  refine hsub.map (L := fun a => (2 * Complex.I)⁻¹ • a) (m := 0) hW (fun a b => smul_sub _ a b) (fun a => ?_)
    (fun _ => VSupp.smul _) le_rfl hδ
  rw [pow_zero, one_mul, l2S_eq, l2S_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun x _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
  rw [Pi.smul_apply, norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) hhalf

/-- The derivatives of `X` and of `𝒴` in the input direction `Y`. -/
private lemma ap_pairInput (h : Scales M W δ U u) (hS : WalkOK S) (hs0 : 0 ≤ 1 - s) (hs1 : 1 - s ≤ 1)
    (hP : PairOK W δ U u S s s' G₁ G₂) (hY : Ap W δ hsS (Supp Prod.fst x0 U) u Y) :
    Ap W δ opn (Supp id x0 (6 * U)) (21 * u)
      (twoRes (inputDrift S s G₁ Y) G₂ + twoRes G₁ (inputDrift S s G₂ Y)) ∧
    Ap W δ opn (Supp id x0 (8 * U)) (36 * u)
      (contFactorLeft S (s' - s) (twoRes G₁ G₂) *
        (twoRes (inputDrift S s G₁ Y) G₂ + twoRes G₁ (inputDrift S s G₂ Y)) *
        contFactorRight S (s' - s) (twoRes G₁ G₂)) := by
  have hW := h.hW
  have hδ := h.hδ
  have hU := h.hU
  have hu := h.hu
  have d₁ := (ap_input h hS hs0 hs1 hP.left hY).2.hs_opn
  have d₂ := (ap_input h hS hs0 hs1 hP.right hY).2.hs_opn
  have hdX := (ap_twoRes_left (K := 20 * u) h.hM1 d₁ hP.right.band.le hW hδ (by omega)).add
    (ap_twoRes_right (K := 20 * u) h.hM1 hP.left.band.le d₂ hW hδ (by omega)) (M := 21 * u) hW hδ
    (fun _ _ => Supp.add) (by omega) (by omega)
  exact ⟨hdX, ap_sand hP.contL hdX hP.contR hW hδ (by linarith) (by linarith) (by omega)⟩

theorem proof : QD.M2Continuation.Stmt → QD.M2Inverses.Stmt → QD.M2Ito.Stmt → QD.M2Locality.Stmt →
    QD.M3LocderivClaim.Stmt := by
  intro _ hInv _ _ cstar hc0 _ a b ha hab hb K A _ hA p hp
  obtain ⟨q, hq, Cp, C, hCp, hC, H⟩ := data hInv cstar hc0 a b ha hab hb K A hA p hp
  refine ⟨q, hq, Cp, C, hCp, hC, fun W hW n Λ _ cf hcf hdeg M hM1 hMK E₁ E₂ η hE₁ hE₂ hη hη1
    up₁ up₂ hup s s' hs0 hss hs1 H' gf _ 𝒢 b' hb' => ?_⟩
  intro S 𝒬 τ' ζ₁ ζ₂ mζ Gf G₁ G₂ z₁ z₂ m₁ m₂ X 𝒴 Δ vs p₀ T NormInv hres hNI hNX hNX' near locS locO locV D₀ D𝒬
    r Y hY hYsupp _ hYhs dG dX R R' dv dp
  obtain ⟨u, δ, U, V, hSc, hWalk, hP, -, hbU, hUV, hD₀, hD𝒬, hsmall, hWK, hopp⟩ := H W hW Λ cf hcf hdeg M hM1
    hMK E₁ E₂ η hE₁ hE₂ hη hη1 up₁ up₂ hup s s' hs0 hss hs1 H' gf 𝒢 b' hb' hres hNI hNX hNX' r
  change 12 * U ≤ D₀ at hD₀
  change 21 * V ≤ D𝒬 at hD𝒬
  have hδ : 0 ≤ δ := hSc.hδ
  have hU1 : 1 ≤ U := hSc.hU
  have hu : 3 ≤ u := hSc.hu
  have h1s : 0 ≤ 1 - s := by linarith
  have h1s1 : 1 - s ≤ 1 := by linarith
  -- the direction
  have hYap : Ap W δ hsS (Supp Prod.fst r.site U) u Y := by
    refine Ap.exact hW hδ (fun i j hij => ?_) (hYhs.trans hWK)
    have hblock : block Y i.1 j.1 ≠ 0 := fun h0 => hij (congrFun (congrFun h0 i.2) j.2)
    exact ⟨le_trans (hYsupp _ _ hblock).1 hbU, le_trans (hYsupp _ _ hblock).2 hbU⟩
  have hres' : ∀ G' ∈ ({G₁, G₂} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)), ResOK W δ U u S s G' := by
    rintro G' (rfl | rfl)
    exacts [hP.left, hP.right]
  have hpair := ap_pairInput hSc hWalk h1s h1s1 hP hYap
  have hdX : Ap W δ opn (Supp id r.site (6 * U)) (21 * u) dX := hpair.1
  have hdY : Ap W δ opn (Supp id r.site (8 * U)) (36 * u) (R * dX * R') := hpair.2
  refine ⟨⟨fun G' hG' => ?_, ?_, ?_⟩, fun hne hden hT => ?_⟩
  · have hd := ap_input hSc hWalk h1s h1s1 (hres' G' hG') hYap
    exact ⟨orbLoc_of_ap hd.2 (hsmall _ (by omega)) (by linarith),
      vecLoc_of_ap hd.1 (hsmall _ (by omega)) (by linarith)⟩
  · exact siteLoc_of_ap hdX (hsmall _ (by omega)) (by linarith)
  · exact siteLoc_of_ap hdY (hsmall _ (by omega)) (by linarith)
  obtain ⟨F, htrans⟩ := hopp hne hden hT
  have hdv : Ap W δ l2S (VSupp r.site (4 * U)) (12 * u + 1) dv :=
    ap_gap (ap_input hSc hWalk h1s h1s1 hP.left hYap).1 (ap_input hSc hWalk h1s h1s1 hP.right hYap).1 hW hδ
  have hCo : Coef W δ V u r.site dv (R * dX * R') :=
    ⟨(hdv.mono hW hδ (by omega)).imp fun _ hz => hz.mono (by linarith),
      (hdY.mono hW hδ (by omega)).imp fun _ hz => hz.mono (by linarith)⟩
  refine ⟨?_, fun hNM => ?_⟩
  · have h : Ap W δ opn (Supp id r.site (19 * V)) (100 * u)
        (Matrix.of (M7.itoNoise (M7.centredCircMap S 𝒬 τ' Δ vs) p₀ dp)) := by
      have h1 := F.ap_circ1 hCo
      unfold M7.itoNoise
      rw [(QD.Lib.TransformLine.fderiv_centredCircMap S 𝒬 τ' Δ vs p₀ dp).1]
      exact h1
    exact siteLoc_of_ap h (hsmall _ (by omega)) (by linarith)
  · have hMp : IsUnit (QD.Lib.TransformLine.facM S τ' p₀) := hNM.1
    have hd := QD.Lib.Locality.fderiv_centredComp S 𝒬 τ' Δ vs hMp dp
    have h : Ap W δ opn (Supp id r.site (21 * V)) (140 * u)
        (Matrix.of (M7.itoNoise (centredComp S 𝒬 τ' Δ vs) p₀ dp)) := by
      have h1 := F.ap_comp1 (htrans hNM) hCo
      unfold M7.itoNoise
      rw [hd.2.1]
      exact h1
    intro Φ
    have hΦ : Φ = centredComp S 𝒬 τ' Δ vs := rfl
    rw [hΦ]
    exact ⟨hd.1, siteLoc_of_ap h (hsmall _ (by omega)) hD𝒬⟩

end QD.M3LocderivClaim
