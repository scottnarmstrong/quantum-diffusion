module

public import QD.Proofs.M2Continuation.Continued
public import QD.Lib.PairIncrement
public import QD.Statements.M2.M2Continuation
public import QD.Statements.Exist.ExistResidualDrift
public import QD.Statements.M2.M2Ito
public import QD.Statements.M1.M1ContinuationClaim
public import QD.Statements.M2.M2CovarianceClaim
public import QD.Statements.Background.ItoFormula
public import QD.Statements.Background.ItoIntegralExists
public import Mathlib.Analysis.Calculus.FDeriv.Bilinear

/-!
# Proof of Lemma 6.2 (Differential of the continuation)

The two factors of `X` are Itô processes by Lemma 6.1 (`QD.Lib.PairIncrement.exists_leg`).
Itô's formula for the bilinear map `𝒳` gives (6.8), with `M2CovarianceClaim` for the term `XS_bX`; Itô's formula for
`(s, X) ↦ 𝒴` gives (6.9).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ComplexConjugate Topology
open QD.Lib.Direction QD.Lib.PairIncrement

namespace QD.M2Continuation

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The two forms of the continuation on a cube (`M1ContinuationClaim`; trivial on the empty cube).
-/
lemma continuation_swap (hC : QD.M1ContinuationClaim.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    {n : ℕ} (hΛ : IsCubeOfSide Λ n) (c : Cond) (hcl : ∀ x j, cstar ≤ c x j) (hcd : ∀ x, c.degree x ≤ 1 / 2)
    (δ : ℝ) (X : Matrix Λ Λ ℂ) (h : IsUnit (1 - (δ : ℂ) • (X * cplx (walkMatrix c Λ)))) :
    IsUnit (1 - (δ : ℂ) • (cplx (walkMatrix c Λ) * X)) ∧
      continuation (walkMatrix c Λ) δ X = X * (1 - (δ : ℂ) • (cplx (walkMatrix c Λ) * X))⁻¹ := by
  obtain ⟨a, ha⟩ := hΛ
  rcases Nat.eq_zero_or_pos n with hn | hn
  · have : IsEmpty Λ := by
      refine ⟨fun x => ?_⟩
      have hx : x.1 ∈ cube a n := ha ▸ x.2
      rw [hn] at hx
      have h0 := Finset.mem_Icc.1 hx
      have h1 := h0.1 0
      have h2 := h0.2 0
      simp at h1 h2
      omega
    exact ⟨isUnit_of_subsingleton _, Subsingleton.elim _ _⟩
  · have hbox : IsBox Λ := by
      refine ⟨fun i => a i + 1, fun i => a i + n, fun i => ?_, ha⟩
      change a i + 1 ≤ a i + (n : ℤ)
      omega
    exact (hC cstar hc0 hc1 Λ hbox c hcl hcd).1 δ X h

theorem proof : QD.M2Ito.Stmt → QD.M1ContinuationClaim.Stmt → QD.M2CovarianceClaim.Stmt →
    QD.ExistResidualDrift.Stmt → QD.ItoFormula.Stmt → QD.ItoIntegralExists.Stmt → QD.M2Continuation.Stmt := by
  intro hIto hClaim hCov _ hFormula hExists cstar hc0 hc1 a b ha hab hb n Λ hΛ c hcl hcd M hM z₁ z₂ l₁ l₂ hz₁ hz₂ hz0
    hz1 hzim Ω mΩ P ℱ W hW sIn sFin σ hIn hFin hσ H Hdr g₁ g₂ S Wc Gup Gv G₁ G₂ live hmeas hherm hprogdr hHdr hint
    hinput hbranch X Nι Ψ inX Xdrift
  have hb₁ : ∀ᵐ ω ∂P, ∀ t, live t ω →
      (if 0 < z₁.im then IsUpperSolution (H t ω) S t z₁ (g₁ t ω) else IsPositiveBranch (H t ω) S t z₁.re (g₁ t ω)) ∧
      IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes (Gup z₁ g₁ t ω) (Gup z₁ g₁ t ω) * cplx S)) := by
    filter_upwards [hbranch] with ω h t ht
    exact h t ht (z₁, g₁) List.mem_cons_self
  have hb₂ : ∀ᵐ ω ∂P, ∀ t, live t ω →
      (if 0 < z₂.im then IsUpperSolution (H t ω) S t z₂ (g₂ t ω) else IsPositiveBranch (H t ω) S t z₂.re (g₂ t ω)) ∧
      IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes (Gup z₂ g₂ t ω) (Gup z₂ g₂ t ω) * cplx S)) := by
    filter_upwards [hbranch] with ω h t ht
    exact h t ht (z₂, g₂) (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨H₀, g₁₀, hH₀, hg₁₀, hv₁, NG₁, Ng₁, hNG₁, -, hdec₁⟩ :=
    hIto cstar hc0 hc1 a b ha hab hb n Λ hΛ c hcl hcd M hM z₁ hz₁ hz0 hz1 Ω mΩ P ℱ W hW sIn sFin σ hIn hFin hσ H Hdr
      g₁ hmeas hherm hprogdr hHdr hint hinput hb₁
  obtain ⟨Hm, g₂₀, -, hg₂₀, hv₂, NG₂, Ng₂, hNG₂, -, hdec₂⟩ :=
    hIto cstar hc0 hc1 a b ha hab hb n Λ hΛ c hcl hcd M hM z₂ hz₂ (hzim ▸ hz0) (hzim ▸ hz1) Ω mΩ P ℱ W hW sIn sFin σ
      hIn hFin hσ H Hdr g₂ hmeas hherm hprogdr hHdr hint hinput hb₂
  -- the input is Hermitian at the live times
  have hHH : ∀ᵐ ω ∂P, ∀ t, live t ω → (H t ω).IsHermitian := by
    filter_upwards [hherm, hinput, hint] with ω h0 h1 h2 t ht
    set L := LinearMap.toContinuousLinearMap (sideMap (Λ := Λ) (M := M) true) with hL
    have hdr : (Matrix.of (timeIntegral (fun s => Matrix.of.symm (Hdr s ω)) sIn t)).IsHermitian := by
      have h3 : L (timeIntegral (fun s => Matrix.of.symm (Hdr s ω)) sIn t) =
          timeIntegral (fun s => Matrix.of.symm (Hdr s ω)) sIn t := by
        rw [timeIntegral, ← L.intervalIntegral_comp_comm (h2 t)]
        refine intervalIntegral.integral_congr fun r _ => ?_
        change sideMap true (Matrix.of.symm (Hdr r.toNNReal ω)) = _
        rw [sideMap_apply]
        exact congrArg Matrix.of.symm (hHdr _ _).eq
      exact congrArg Matrix.of h3
    rw [h1 t ht.1 ht.2.1]
    refine (h0.add ?_).add hdr
    refine Finset.sum_induction _ Matrix.IsHermitian (fun _ _ => Matrix.IsHermitian.add) Matrix.isHermitian_zero
      fun ι _ => ?_
    change (_ • direction S ι)ᴴ = _ • direction S ι
    rw [Matrix.conjTranspose_smul, (isHermitian_direction S ι).eq, Complex.star_def, Complex.conj_ofReal]
  have hWc : IsBrownianFamily P ℱ Wc := QD.Lib.ItoTools.brownian_subfamily hW QD.Lib.toLattice_injective
  have hg₁good : ∀ᵐ ω ∂P, ∀ t, live t ω → H₀ t ω = H t ω ∧ H₀ t ω = H t ω ∧ g₁₀ t ω = g₁ t ω ∧
      (H t ω).IsHermitian ∧ (Hdr t ω).IsHermitian ∧
      IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes (Gup z₁ g₁ t ω) (Gup z₁ g₁ t ω) * cplx S)) := by
    filter_upwards [hv₁, hHH, hb₁] with ω h1 h2 h3 t ht
    exact ⟨(h1 t ht).1, (h1 t ht).1, (h1 t ht).2, h2 t ht, hHdr _ _, (h3 t ht).2⟩
  have hg₂good : ∀ᵐ ω ∂P, ∀ t, live t ω → H₀ t ω = H t ω ∧ Hm t ω = H t ω ∧ g₂₀ t ω = g₂ t ω ∧
      (H t ω).IsHermitian ∧ (Hdr t ω).IsHermitian ∧
      IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes (Gup z₂ g₂ t ω) (Gup z₂ g₂ t ω) * cplx S)) := by
    filter_upwards [hv₁, hv₂, hHH, hb₂] with ω h1 h1' h2 h3 t ht
    exact ⟨(h1 t ht).1, (h1' t ht).1, (h1' t ht).2, h2 t ht, hHdr _ _, (h3 t ht).2⟩
  obtain ⟨hG₁p, hσ₁p, N₁, hN₁, hleg₁⟩ := exists_leg (P := P) Wc S sIn sFin σ hσ H Hdr H₀ H₀ g₁ g₁₀ l₁ z₁ hH₀ hg₁₀ NG₁
    hNG₁ hg₁good (by
      filter_upwards [hdec₁] with ω h t ht
      exact ⟨(h t ht).1, (h t ht).2.2.1⟩)
  obtain ⟨hG₂p, hσ₂p, N₂, hN₂, hleg₂⟩ := exists_leg (P := P) Wc S sIn sFin σ hσ H Hdr H₀ Hm g₂ g₂₀ l₂ z₂ hH₀ hg₂₀ NG₂
    hNG₂ hg₂good (by
      filter_upwards [hdec₂] with ω h t ht
      exact ⟨(h t ht).1, (h t ht).2.2.1⟩)
  refine ⟨H₀, g₁₀, g₂₀, hH₀, hg₁₀, hg₂₀, ?_, ?_⟩
  · filter_upwards [hv₁, hv₂] with ω h1 h2 t ht
    exact ⟨(h1 t ht).1, (h1 t ht).2, (h2 t ht).2⟩
  intro G₁₀ G₂₀ X₀ Nι₀
  set τ : Ω → WithTop ℝ≥0 := fun ω => min (σ ω) (sFin : WithTop ℝ≥0) with hτdef
  have hτ : IsStoppingTime ℱ τ := hσ.min_const sFin
  have hτlive : ∀ s : ℝ≥0, {ω | sIn ≤ s ∧ (s : WithTop ℝ≥0) ≤ τ ω} = {ω | live s ω} := by
    intro s
    ext ω
    simp only [Set.mem_ofPred_eq, hτdef, live, le_min_iff, WithTop.coe_le_coe]
    tauto
  have hcov := hCov cstar hc0 hc1 n Λ hΛ c hcl hcd M hM
  have hswap := continuation_swap (Λ := Λ) hClaim hc0 hc1 hΛ c hcl hcd
  have hxd := fun (s : ℝ) (A B K : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) =>
    pairDrift_eq (Λ := Λ) (M := M) S s hM A B K fun r Z => (hcov.1 r Z).1
  have hxd' : ∀ (s : ℝ) (A B K : Matrix (Λ × Fin M) (Λ × Fin M) ℂ),
      Matrix.of.symm (∑ r, (twoRes A B * cplx (rootMatrix S r) * twoRes A B + pairRootDrift S s A B r) +
          (twoRes (inputDrift S s A K) B + twoRes A (inputDrift S s B K))) =
        Matrix.of.symm (twoRes (resolventDrift S s A + inputDrift S s A K) B) +
          Matrix.of.symm (twoRes A (resolventDrift S s B + inputDrift S s B K)) +
          ∑ ι, Matrix.of.symm (twoRes (resolventNoise S s A ι) (resolventNoise S s B ι)) := by
    intro s A B K
    rw [hxd]
    have h := map_sum (Matrix.ofLinearEquiv ℝ).symm
      (fun ι => twoRes (resolventNoise S s A ι) (resolventNoise S s B ι)) Finset.univ
    simp only [Matrix.coe_ofLinearEquiv_symm] at h
    rw [← h]
    rfl
  -- the noise and drift of `X`
  set e₁ : ℝ≥0 → Ω → (Λ × Fin M → Λ × Fin M → ℂ) := fun t ω => Matrix.of.symm (G₁₀ t ω) with he₁
  set e₂ : ℝ≥0 → Ω → (Λ × Fin M → Λ × Fin M → ℂ) := fun t ω => Matrix.of.symm (G₂₀ t ω) with he₂
  set NX₀ : CubeDirection Λ M → ℝ≥0 → Ω → (Λ → Λ → ℂ) := fun ι s ω =>
    {ω' | IsLive sIn sFin σ s ω'}.indicator (fun ω' => Matrix.of.symm (Nι₀ ι s ω')) ω with hNX₀
  set Xd : ℝ≥0 → Ω → (Λ → Λ → ℂ) := fun s ω => Matrix.of.symm (Xdrift s ω) with hXd
  -- the facts on a good path
  have hpath : ∀ᵐ ω ∂P, ∀ t, live t ω →
      G₁₀ t ω = G₁ t ω ∧ G₂₀ t ω = G₂ t ω ∧
      IntervalIntegrable (fun r : ℝ => Xd r.toNNReal ω) volume sIn t ∧
      ContinuousOn (fun r : ℝ => Matrix.of.symm (X r.toNNReal ω)) (Set.uIcc (sIn : ℝ) t) ∧
      (∀ ι, ContinuousOn (fun r : ℝ => Matrix.of.symm (Nι ι r.toNNReal ω)) (Set.uIcc (sIn : ℝ) t)) := by
    filter_upwards [hleg₁, hleg₂] with ω h1 h2 t ht
    obtain ⟨a1, a2, -, a4, a5⟩ := h1 t ht
    obtain ⟨b1, b2, -, b4, b5⟩ := h2 t ht
    have c1 : ContinuousOn (fun r : ℝ => Matrix.of.symm (G₁ r.toNNReal ω)) (Set.uIcc (sIn : ℝ) t) := a4
    have c2 : ContinuousOn (fun r : ℝ => Matrix.of.symm (G₂ r.toNNReal ω)) (Set.uIcc (sIn : ℝ) t) := b4
    have n1 : ∀ ι, ContinuousOn (fun r : ℝ => Matrix.of.symm (resolventNoise S r.toNNReal (G₁ r.toNNReal ω) ι))
        (Set.uIcc (sIn : ℝ) t) := a5
    have n2 : ∀ ι, ContinuousOn (fun r : ℝ => Matrix.of.symm (resolventNoise S r.toNNReal (G₂ r.toNNReal ω) ι))
        (Set.uIcc (sIn : ℝ) t) := b5
    have hpair : ∀ {f g : ℝ → (Λ × Fin M → Λ × Fin M → ℂ)} {A : Set ℝ}, ContinuousOn f A → ContinuousOn g A →
        ContinuousOn (fun r => pairCLM (f r) (g r)) A := fun hf hg =>
      (pairCLM.continuous.comp_continuousOn hf).clm_apply hg
    refine ⟨a1, b1, ?_, (hpair c1 c2).congr fun r _ => (pairCLM_apply _ _).symm,
      fun ι => ((hpair (n1 ι) c2).add (hpair c1 (n2 ι))).congr fun r _ => by
        simp only [Pi.add_apply, pairCLM_apply]
        rfl⟩
    have hsum : IntervalIntegrable (fun r : ℝ => ∑ ι : CubeDirection Λ M,
        pairCLM (Matrix.of.symm (resolventNoise S r.toNNReal (G₁ r.toNNReal ω) ι))
          (Matrix.of.symm (resolventNoise S r.toNNReal (G₂ r.toNNReal ω) ι))) volume sIn t :=
      (continuousOn_finsetSum _ fun ι _ => hpair (n1 ι) (n2 ι)).intervalIntegrable
    refine (((intervalIntegrable_bilin (pairCLM (Λ := Λ) (M := M)) a2 c2).add
      (intervalIntegrable_bilin (pairCLM (Λ := Λ) (M := M)).flip b2 c1)).add hsum |>.congr fun r _ => ?_)
    simp only [ContinuousLinearMap.flip_apply, pairCLM_apply]
    exact (hxd' r.toNNReal (G₁ r.toNNReal ω) (G₂ r.toNNReal ω) (Hdr r.toNNReal ω)).symm
  -- the Itô integral of the pair of resolvents
  set σ₁ : CubeDirection Λ M → ℝ≥0 → Ω → (Λ × Fin M → Λ × Fin M → ℂ) := fun ι s ω =>
    {ω' | IsLive sIn sFin σ s ω'}.indicator (fun ω' => Matrix.of.symm (resolventNoise S s (G₁₀ s ω') ι)) ω with hσ₁
  set σ₂ : CubeDirection Λ M → ℝ≥0 → Ω → (Λ × Fin M → Λ × Fin M → ℂ) := fun ι s ω =>
    {ω' | IsLive sIn sFin σ s ω'}.indicator (fun ω' => Matrix.of.symm (resolventNoise S s (G₂₀ s ω') ι)) ω with hσ₂
  have hNpair : IsItoIntegral P ℱ Wc (fun ι s ω => (σ₁ ι s ω, σ₂ ι s ω)) (fun t ω => (N₁ t ω, N₂ t ω)) := by
    have h1 := QD.Lib.Ito.isItoIntegral_linearMap hN₁ (LinearMap.inl ℝ (Λ × Fin M → Λ × Fin M → ℂ)
      (Λ × Fin M → Λ × Fin M → ℂ))
    have h2 := QD.Lib.Ito.isItoIntegral_linearMap hN₂ (LinearMap.inr ℝ (Λ × Fin M → Λ × Fin M → ℂ)
      (Λ × Fin M → Λ × Fin M → ℂ))
    have h := (hExists Ω mΩ P ℱ _ Wc hWc
      ((Λ × Fin M → Λ × Fin M → ℂ) × (Λ × Fin M → Λ × Fin M → ℂ))).2.2.2.1 _ _ _ _ 1 1 h1 h2
    simp only [one_smul, LinearMap.inl_apply, LinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add] at h
    exact h
  set D₁ : ℝ≥0 → Ω → (Λ × Fin M → Λ × Fin M → ℂ) := fun s ω =>
    Matrix.of.symm (resolventDrift S s (G₁ s ω) + inputDrift S s (G₁ s ω) (Hdr s ω)) with hD₁
  set D₂ : ℝ≥0 → Ω → (Λ × Fin M → Λ × Fin M → ℂ) := fun s ω =>
    Matrix.of.symm (resolventDrift S s (G₂ s ω) + inputDrift S s (G₂ s ω) (Hdr s ω)) with hD₂
  set DP : ℝ≥0 → Ω → (Λ × Fin M → Λ × Fin M → ℂ) × (Λ × Fin M → Λ × Fin M → ℂ) := fun s ω =>
    {ω' | IsLive sIn sFin σ s ω'}.indicator (fun ω' => (D₁ s ω', D₂ s ω')) ω with hDP
  have hin : ∀ t ω, live t ω → live sIn ω := fun t ω ht => IsLive.start ht
  have hsub : ∀ (t : ℝ≥0) ω, live t ω → ∀ r ∈ Set.uIcc (sIn : ℝ) t, live r.toNNReal ω ∧ (r.toNNReal : ℝ) = r :=
    fun t ω ht r hr => IsLive.uIcc ht hr
  obtain ⟨hφ, hφ1, hφ2⟩ := fderiv_bilin_diag (pairCLM (Λ := Λ) (M := M))
  have hDPint : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntervalIntegrable (fun r : ℝ => DP r.toNNReal ω) volume sIn t := by
    filter_upwards [hleg₁, hleg₂] with ω h1 h2
    refine intervalIntegrable_indicator_isLive (sIn := sIn) (sFin := sFin) (σ := σ) (fun s ω => (D₁ s ω, D₂ s ω)) ω
      fun t ht => ?_
    have i1 : IntervalIntegrable (fun r : ℝ => D₁ r.toNNReal ω) volume sIn t := (h1 t ht).2.1
    have i2 : IntervalIntegrable (fun r : ℝ => D₂ r.toNNReal ω) volume sIn t := (h2 t ht).2.1
    exact ⟨i1.1.prodMk i2.1, i1.2.prodMk i2.2⟩
  have hdecP : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, sIn ≤ t → (t : WithTop ℝ≥0) ≤ τ ω →
      (e₁ t ω, e₂ t ω) = (e₁ sIn ω, e₂ sIn ω) + ((N₁ t ω, N₂ t ω) - (N₁ sIn ω, N₂ sIn ω)) +
        timeIntegral (fun s => DP s ω) sIn t ∧ (e₁ t ω, e₂ t ω) ∈ Set.univ := by
    filter_upwards [hleg₁, hleg₂] with ω h1 h2 t ht1 ht2
    have ht : live t ω := (Set.ext_iff.1 (hτlive t) ω).1 ⟨ht1, ht2⟩
    obtain ⟨a1, a2, a3, -⟩ := h1 t ht
    obtain ⟨b1, b2, b3, -⟩ := h2 t ht
    have a0 := (h1 sIn (hin t ω ht)).1
    have b0 := (h2 sIn (hin t ω ht)).1
    have i1 : IntervalIntegrable (fun r : ℝ => D₁ r.toNNReal ω) volume sIn t := a2
    have i2 : IntervalIntegrable (fun r : ℝ => D₂ r.toNNReal ω) volume sIn t := b2
    have hI : timeIntegral (fun s => DP s ω) sIn t =
        (timeIntegral (fun s => D₁ s ω) sIn t, timeIntegral (fun s => D₂ s ω) sIn t) := by
      have hc : timeIntegral (fun s => DP s ω) sIn t =
          ∫ r in (sIn : ℝ)..t, (D₁ r.toNNReal ω, D₂ r.toNNReal ω) :=
        intervalIntegral.integral_congr fun r hr =>
          Set.indicator_of_mem (s := {ω' | IsLive sIn sFin σ r.toNNReal ω'}) (hsub t ω ht r hr).1 _
      have hp : IntervalIntegrable (fun r : ℝ => (D₁ r.toNNReal ω, D₂ r.toNNReal ω)) volume sIn t :=
        ⟨i1.1.prodMk i2.1, i1.2.prodMk i2.2⟩
      rw [hc]
      refine Prod.ext ?_ ?_
      · exact ((ContinuousLinearMap.fst ℝ _ _).intervalIntegral_comp_comm hp).symm
      · exact ((ContinuousLinearMap.snd ℝ _ _).intervalIntegral_comp_comm hp).symm
    refine ⟨?_, Set.mem_univ _⟩
    rw [hI]
    refine Prod.ext ?_ ?_
    · have : e₁ t ω = Matrix.of.symm (G₁ t ω) := congrArg Matrix.of.symm a1
      have h0 : e₁ sIn ω = Matrix.of.symm (G₁ sIn ω) := congrArg Matrix.of.symm a0
      change e₁ t ω = e₁ sIn ω + (N₁ t ω - N₁ sIn ω) + timeIntegral (fun s => D₁ s ω) sIn t
      rw [this, h0]
      exact a3
    · have : e₂ t ω = Matrix.of.symm (G₂ t ω) := congrArg Matrix.of.symm b1
      have h0 : e₂ sIn ω = Matrix.of.symm (G₂ sIn ω) := congrArg Matrix.of.symm b0
      change e₂ t ω = e₂ sIn ω + (N₂ t ω - N₂ sIn ω) + timeIntegral (fun s => D₂ s ω) sIn t
      rw [this, h0]
      exact b3
  obtain ⟨Nφ, hNφ, hform⟩ := hFormula Ω mΩ P ℱ _ Wc hWc
    ((Λ × Fin M → Λ × Fin M → ℂ) × (Λ × Fin M → Λ × Fin M → ℂ)) (Λ → Λ → ℂ) Set.univ
    (fun p => pairCLM p.1 p.2) isOpen_univ hφ.contDiffOn sIn τ hτ (fun t ω => (e₁ t ω, e₂ t ω))
    (fun ι s ω => (σ₁ ι s ω, σ₂ ι s ω)) (fun t ω => (N₁ t ω, N₂ t ω)) DP
    (fun i => (hG₁p i).prodMk (hG₂p i)) hNpair hDPint hdecP
  have hNφ' : IsItoIntegral P ℱ Wc NX₀ Nφ := by
    have h : (fun ι (s : ℝ≥0) ω => {ω' | sIn ≤ s ∧ (s : WithTop ℝ≥0) ≤ τ ω'}.indicator
        (fun ω' => fderiv ℝ (fun p : (Λ × Fin M → Λ × Fin M → ℂ) × (Λ × Fin M → Λ × Fin M → ℂ) => pairCLM p.1 p.2)
          (e₁ s ω', e₂ s ω') (σ₁ ι s ω', σ₂ ι s ω')) ω) = NX₀ := by
      funext ι s ω
      rw [setOf_stopped]
      by_cases hs : live s ω
      · simp only [hNX₀]
        rw [Set.indicator_of_mem (s := {ω' | IsLive sIn sFin σ s ω'}) hs, Set.indicator_of_mem (s := {ω' | IsLive sIn sFin σ s ω'}) hs, hφ1]
        simp only [hσ₁, hσ₂]
        rw [Set.indicator_of_mem (s := {ω' | IsLive sIn sFin σ s ω'}) hs, Set.indicator_of_mem (s := {ω' | IsLive sIn sFin σ s ω'}) hs, add_comm]
        simp only [pairCLM_apply]
        rfl
      · simp only [hNX₀]
        rw [Set.indicator_of_notMem (s := {ω' | IsLive sIn sFin σ s ω'}) hs, Set.indicator_of_notMem (s := {ω' | IsLive sIn sFin σ s ω'}) hs]
    rw [h] at hNφ
    exact hNφ
  have hX₀ : ∀ t ω, G₁₀ t ω = G₁ t ω → G₂₀ t ω = G₂ t ω → X₀ t ω = X t ω := by
    intro t ω h1 h2
    change twoRes (G₁₀ t ω) (G₂₀ t ω) = twoRes (G₁ t ω) (G₂ t ω)
    rw [h1, h2]
  -- (6.8)
  have hpairdec : ∀ᵐ ω ∂P, ∀ t, live t ω →
      Matrix.of.symm (X t ω) = Matrix.of.symm (X sIn ω) + (Nφ t ω - Nφ sIn ω) +
        timeIntegral (fun s => Xd s ω) sIn t := by
    filter_upwards [hpath, hform] with ω hp hf t ht
    have h0 : Nφ sIn ω = 0 := by
      have h := hf sIn le_rfl ((Set.ext_iff.1 (hτlive sIn) ω).2 (hin t ω ht)).2
      simp only [timeIntegral, intervalIntegral.integral_same, add_zero] at h
      exact left_eq_add.1 h
    have h := hf t ht.1 ((Set.ext_iff.1 (hτlive t) ω).2 ht).2
    have ha := hp t ht
    have hb := hp sIn (hin t ω ht)
    have e1 : pairCLM (e₁ t ω) (e₂ t ω) = Matrix.of.symm (X t ω) :=
      (pairCLM_apply _ _).trans (congrArg Matrix.of.symm (hX₀ t ω ha.1 ha.2.1))
    have e0 : pairCLM (e₁ sIn ω) (e₂ sIn ω) = Matrix.of.symm (X sIn ω) :=
      (pairCLM_apply _ _).trans (congrArg Matrix.of.symm (hX₀ sIn ω hb.1 hb.2.1))
    rw [e1, e0] at h
    rw [h0, sub_zero, h]
    congr 1
    refine intervalIntegral.integral_congr fun r hr => ?_
    have hl := (hsub t ω ht r hr).1
    have hr' := hp _ hl
    simp only [hDP, hσ₁, hσ₂]
    rw [Set.indicator_of_mem (s := {ω' | IsLive sIn sFin σ r.toNNReal ω'}) hl, hφ1]
    simp only [Set.indicator_of_mem (s := {ω' | IsLive sIn sFin σ r.toNNReal ω'}) hl, hφ2, ← Finset.smul_sum, smul_smul]
    norm_num only [one_smul]
    have h := hxd' r.toNNReal (G₁ r.toNNReal ω) (G₂ r.toNNReal ω) (Hdr r.toNNReal ω)
    have e1 : e₁ r.toNNReal ω = Matrix.of.symm (G₁ r.toNNReal ω) := congrArg Matrix.of.symm hr'.1
    have e2 : e₂ r.toNNReal ω = Matrix.of.symm (G₂ r.toNNReal ω) := congrArg Matrix.of.symm hr'.2.1
    rw [e1, e2, hr'.1, hr'.2.1]
    simp only [hD₁, hD₂, pairCLM_apply]
    exact (congrArg₂ (· + ·) (add_comm _ _) rfl).trans h.symm
  refine ⟨⟨fun t ω => Matrix.of (Nφ t ω), ?_, ?_⟩, ?_⟩
  · have h := QD.Lib.Ito.isItoIntegral_linearMap hNφ' (Matrix.ofLinearEquiv ℝ).toLinearMap
    have e : (fun ι (s : ℝ≥0) ω => (Matrix.ofLinearEquiv ℝ).toLinearMap (NX₀ ι s ω)) =
        fun ι s ω => {ω' | IsLive sIn sFin σ s ω'}.indicator (fun ω' => Nι₀ ι s ω') ω := by
      funext ι s ω
      by_cases hs : live s ω
      · simp only [hNX₀]
        rw [Set.indicator_of_mem (s := {ω' | IsLive sIn sFin σ s ω'}) hs, Set.indicator_of_mem (s := {ω' | IsLive sIn sFin σ s ω'}) hs]
        rfl
      · simp only [hNX₀]
        rw [Set.indicator_of_notMem (s := {ω' | IsLive sIn sFin σ s ω'}) hs, Set.indicator_of_notMem (s := {ω' | IsLive sIn sFin σ s ω'}) hs,
          map_zero]
    rw [e] at h
    exact h
  · filter_upwards [hpath, hpairdec] with ω hp hd t ht
    exact ⟨(hp t ht).2.2.1, congrArg Matrix.of (hd t ht)⟩
  intro s' hs' hs'1 hunit
  have hNι₀p : ∀ ι, IsStronglyProgressive ℱ (fun t ω => Matrix.of.symm (Nι₀ ι t ω)) := by
    intro ι
    have hn : ∀ (e : ℝ≥0 → Ω → (Λ × Fin M → Λ × Fin M → ℂ)), IsStronglyProgressive ℱ e →
        IsStronglyProgressive ℱ (fun s ω => Matrix.of.symm (resolventNoise S s (Matrix.of (e s ω)) ι)) := by
      intro e he
      refine progressive_of_measurable fun i => ?_
      let := ℱ i
      have hG : MeasM fun p : Set.Iic i × Ω => Matrix.of (e p.1 p.2) := fun x y =>
        (((measurable_of_progressive he i).eval (a := x)).eval (a := y))
      have h := measM_resolventNoise S (measurable_time i) hG ι
      exact Measurable.of_eval fun x => Measurable.of_eval fun y => h x y
    intro i
    have h1 := pairCLM.continuous₂.comp_stronglyMeasurable ((hn e₁ hG₁p i).prodMk (hG₂p i))
    have h2 := pairCLM.continuous₂.comp_stronglyMeasurable ((hG₁p i).prodMk (hn e₂ hG₂p i))
    have h := h1.add h2
    simp only [pairCLM_apply] at h
    exact h
  have hx₀p : IsStronglyProgressive ℱ (fun t ω => Matrix.of.symm (X₀ t ω)) := fun i => by
    have h := pairCLM.continuous₂.comp_stronglyMeasurable ((hG₁p i).prodMk (hG₂p i))
    simp only [pairCLM_apply] at h
    exact h
  refine continued hFormula Wc hWc S hswap hcov.2.1 sIn sFin σ hσ X X₀ Nι Nι₀ Ψ inX Xdrift (fun _ _ => rfl) hx₀p
    hNι₀p Nφ hNφ' ?_ s' hunit
  filter_upwards [hpath, hpairdec] with ω hp hd t ht
  obtain ⟨h1, h2, h3, h4, h5⟩ := hp t ht
  refine ⟨hX₀ t ω h1 h2, fun ι => ?_, h3, h4, h5, hd t ht⟩
  change pairNoise S t (G₁₀ t ω) (G₂₀ t ω) ι = pairNoise S t (G₁ t ω) (G₂ t ω) ι
  rw [h1, h2]

end QD.M2Continuation
