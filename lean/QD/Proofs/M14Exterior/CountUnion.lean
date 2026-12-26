module

public import QD.Proofs.M14Exterior.Count3
public import QD.Proofs.M14Exterior.Step2
public import QD.Proofs.M14Exterior.Geometry
public import QD.Proofs.M14Exterior.Link
public import QD.Proofs.M14Exterior.Cut

/-!
# Lemma 19.6, Steps 1-3: the union over the candidate regions

Source: ("Apply Lemma 9.7 and Markov's inequality to the whole polynomial,
integrate and sum over all candidate sets and all `𝒜` before choosing the set from Step 1"). For each candidate set `A` of
sites near `x₀` the region `candOf A` is fixed; for each `𝒜 ⊆ 𝒮_{l+1}` the event of `count_region` is fixed. Outside their
union, the count of the levelcount on any candidate `A` gives the count of `G^e` on every `𝒜` (`count_all`).
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexOrder ENNReal

namespace QD.M14Exterior

open QD.Lib.PathRegion QD.Lib.RegionPaths QD.Lib.L1Shells

variable {Λ' : Finset Site} {M : ℕ}

/-- The sites of the ball `𝖢`, as sites of `Λ'`. -/
def ballSites (Λ' : Finset Site) (x₀ : Site) (l : ℕ) : Finset Λ' :=
  Λ'.attach.filter fun x => x.1 ∈ shellBall x₀ l

/-- The candidate region of `A`, with the ball deleted. -/
def candOf (Λ' : Finset Site) (x₀ : Site) (l Rc r₀ : ℕ) (A : Finset Λ') : Finset Λ' :=
  extRegion Λ' (cornerOf x₀ (Rc + r₀)) (regionOf x₀ Rc r₀ (A.image Subtype.val)) (shellBall x₀ l)

lemma candOf_avoid {x₀ : Site} {l Rc r₀ : ℕ} {A : Finset Λ'} :
    ∀ x ∈ candOf Λ' x₀ l Rc r₀ A, x ∉ ballSites Λ' x₀ l := fun _ hx hb =>
  (mem_extRegion.1 hx).2 (Finset.mem_filter.1 hb).2

lemma sub_candOf {x₀ : Site} {l Rc r₀ : ℕ} {A : Finset Λ'} (hA : ∀ a ∈ A, ∀ i, |a.1 i - x₀ i| ≤ Rc) :
    orbitalsOf M A \ orbitalsOf M (ballSites Λ' x₀ l) ⊆ orbitalsOf M (candOf Λ' x₀ l Rc r₀ A) := by
  intro p hp
  obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hp
  rw [mem_orbitalsOf] at h1 h2 ⊢
  have hA' : ∀ a ∈ A.image Subtype.val, ∀ i, |a i - x₀ i| ≤ Rc := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
    exact hA b hb
  obtain ⟨t, ht, e⟩ := target_sub (r₀ := r₀) hA' (Finset.mem_image_of_mem _ h1)
  refine mem_extRegion.2 ⟨⟨t, ht, e⟩, fun hb => h2 ?_⟩
  exact Finset.mem_filter.2 ⟨Finset.mem_attach _ _, hb⟩

lemma shell_sub_candOf {x₀ : Site} {l Rc r₀ : ℕ} {A : Finset Λ'}
    (hbig : ∀ y : Site, (∀ i, |y i - x₀ i| ≤ sideOf Rc r₀) → y ∈ Λ') (hr₀ : l + 1 ≤ r₀) {a : Site}
    (ha : a ∈ shellSet x₀ (l + 1)) : ∃ x ∈ candOf Λ' x₀ l Rc r₀ A, x.1 = a := by
  have hn := mem_shellSet.1 ha
  have hbox : ∀ i, |a i - x₀ i| ≤ r₀ := fun i => (abs_sub_le_norm1 a x₀ i).trans (by rw [hn]; exact_mod_cast hr₀)
  obtain ⟨t, ht, e⟩ := box_sub x₀ Rc r₀ (A.image Subtype.val) a hbox
  have hΛ := hbig _ (siteAt_mem ht)
  refine ⟨⟨_, hΛ⟩, mem_extRegion.2 ⟨⟨t, ht, rfl⟩, ?_⟩, e⟩
  change siteAt _ unitDir t ∉ shellBall x₀ l
  rw [e]
  intro hb
  have := mem_shellBall.1 hb
  omega

/-- **The union over the candidate regions.** -/
theorem count_all (hPoly : QD.M5Polynomial.Stmt) (hMatch : QD.M5MatchingClaim.Stmt) (hCB : QD.CauchyBinet.Stmt)
    (hMin : QD.M5Minors.Stmt) (hE : QD.ExteriorPowerFormula.Stmt) (hP : QD.Products.Stmt)
    (hI : QD.CauchyInterlacing.Stmt) (hPaths : QD.Paths.Stmt) (hRays : QD.OutwardRaysClaim.Stmt) (x₀ : Site)
    (l Rc r₀ : ℕ) (hbig : ∀ y : Site, (∀ i, |y i - x₀ i| ≤ sideOf Rc r₀) → y ∈ Λ')
    (hr₀ : l + 1 + ((shellBall x₀ l).card + (shellSet x₀ (l + 1)).card) ≤ r₀)
    (hw : (shellBall x₀ l).card + (shellSet x₀ (l + 1)).card + 2 ≤ 2 * r₀ + 1)
    {cg Cz : ℝ} (hcg : 0 < cg) (hC : cg ≤ 1) (hMp : polyStart hPoly hcg hC 27 ≤ M)
    (hMm : momStart hMin Cz hcg hC 27 ≤ M) (sd : Λ' × Fin M → Λ' × Fin M → ℝ)
    (hlaw : M5.IsBlockGaussianLaw (cutSites (nnGraph Λ') (ballSites Λ' x₀ l)) cg 1 M (gaussMatLaw sd))
    {z : ℂ} (hz : 0 < z.im) (hzn : ‖z‖ ≤ Cz) {kStar q₂ m : ℕ} (hq₂ : 1 ≤ q₂)
    (hq₂big : M * ((shellBall x₀ l).card + (shellSet x₀ (l + 1)).card) ^ 3 + (shellSet x₀ (l + 1)).card * M < q₂)
    (hq₁₂ : q₂ ≤ kStar * M - 2 * (orbitalsOf M (ballSites Λ' x₀ l)).card) (hm : m < M)
    {T₀ ε₀ lam τ₁ τ β : ℝ} (hT₀ : 0 < T₀) (hε₀ : 0 < ε₀) (hlam : 0 ≤ lam) (hτ₁ : 0 ≤ τ₁) (hτ0 : 0 ≤ τ)
    (hτ1 : τ ≤ 1)
    (hlamτ : lam ^ (kStar * M - 2 * (orbitalsOf M (ballSites Λ' x₀ l)).card - q₂ + 1) * T₀ ^ 3 ≤
      τ₁ ^ (kStar * M - 2 * (orbitalsOf M (ballSites Λ' x₀ l)).card))
    (hnum : ∀ k, 1 ≤ k → k ≤ (shellSet x₀ (l + 1)).card → T₀ * τ ^ m < lam ^ (k * M) * ε₀ ^ 2 / T₀ ^ 2)
    (𝔄 : Finset (Finset Λ')) (h𝔄 : ∀ A ∈ 𝔄, ∀ a ∈ A, ∀ i, |a.1 i - x₀ i| ≤ Rc)
    (hβ : ∀ A ∈ 𝔄, ∀ k, 1 ≤ k → k ≤ (shellSet x₀ (l + 1)).card →
      2 * Real.exp (momConst hMin Cz hcg hC 27 * (M * (candOf Λ' x₀ l Rc r₀ A).card)) / T₀ ^ (1 / 8 : ℝ) +
        (q₂ : ℝ) ^ (k * M) * (Real.exp (polyConst hPoly hcg hC 27 * (M * (candOf Λ' x₀ l Rc r₀ A).card)) *
          ε₀ ^ (1 / 4 : ℝ)) ≤ β) :
    ∃ BadC : Set (Matrix (Λ' × Fin M) (Λ' × Fin M) ℂ),
      gaussMatLaw sd BadC ≤ (𝔄.card * (shellSet x₀ (l + 1)).powerset.card : ℝ≥0∞) * ENNReal.ofReal β ∧
      ∀ H : Matrix (Λ' × Fin M) (Λ' × Fin M) ℂ, H.IsHermitian →
        decouple (orbitalsOf M (ballSites Λ' x₀ l)) H ∉ BadC → ∀ A ∈ 𝔄,
        kStar * M ≤ eigCountAtLeast (compress (matImPart (matResolvent H z)) (orbitalsOf M A)) τ₁ →
        ∀ 𝒜 ⊆ shellSet x₀ (l + 1), 𝒜.Nonempty →
          𝒜.card * M - m ≤ eigCountAtLeast (matImPart (matCompress (geOf (orbitalsOf M (ballSites Λ' x₀ l))
            (deletedResolvent H z (orbitalsOf M (ballSites Λ' x₀ l)))) 𝒜 𝒜)) τ := by
  classical
  set Bs := ballSites Λ' x₀ l with hBs
  set q₁ := kStar * M - 2 * (orbitalsOf M Bs).card with hq₁
  have hΔ : ∀ x, (cutSites (nnGraph Λ') Bs).degree x ≤ 27 := fun x =>
    (degree_cutSites_le _ Bs x).trans (QD.Lib.ExteriorProb.degree_le Λ' x)
  have key : ∀ A ∈ 𝔄, ∀ 𝒜 ∈ (shellSet x₀ (l + 1)).powerset, ∃ Bad : Set (Matrix (Λ' × Fin M) (Λ' × Fin M) ℂ),
      gaussMatLaw sd Bad ≤ ENNReal.ofReal β ∧ (𝒜.Nonempty → ∀ H : Matrix (Λ' × Fin M) (Λ' × Fin M) ℂ,
        H.IsHermitian → H ∉ Bad →
        q₁ ≤ eigCountAtLeast (matImPart (compressedResolvent H z (orbitalsOf M (candOf Λ' x₀ l Rc r₀ A)))) τ₁ →
        𝒜.card * M - m ≤ eigCountAtLeast (compress (matImPart (compressedResolvent H z
          (orbitalsOf M (candOf Λ' x₀ l Rc r₀ A)))) (presOrbitals (candOf Λ' x₀ l Rc r₀ A) 𝒜)) τ) := by
    intro A hA 𝒜 h𝒜
    rw [Finset.mem_powerset] at h𝒜
    rcases 𝒜.eq_empty_or_nonempty with h0 | hne
    · exact ⟨∅, by simp, fun h => absurd h0 h.ne_empty⟩
    have hk1 : 1 ≤ 𝒜.card := Finset.card_pos.2 hne
    have hk2 : 𝒜.card ≤ (shellSet x₀ (l + 1)).card := Finset.card_le_card h𝒜
    have hcard : (presOrbitals (M := M) (candOf Λ' x₀ l Rc r₀ A) 𝒜).card = 𝒜.card * M :=
      card_presOrbitals fun a ha => shell_sub_candOf hbig (by omega) (h𝒜 ha)
    have hΛ : ∀ t ∈ regionOf x₀ Rc r₀ (A.image Subtype.val), siteAt (cornerOf x₀ (Rc + r₀)) unitDir t ∈ Λ' :=
      fun t ht => hbig _ (siteAt_mem ht)
    have hpaths : ∀ J₀ : Finset (orbitalsOf M (candOf Λ' x₀ l Rc r₀ A)), J₀.card = q₂ →
        HasDisjointPaths (orbitalGraph (cutSites (nnGraph Λ') Bs) (candOf Λ' x₀ l Rc r₀ A) M)
          (presOrbitals (candOf Λ' x₀ l Rc r₀ A) 𝒜) J₀ := by
      intro J₀ hJ₀
      rw [orbitalGraph_cut _ Bs _ candOf_avoid]
      have hm₀ : (shellBall x₀ l).card + 𝒜.card ≤ (shellBall x₀ l).card + (shellSet x₀ (l + 1)).card := by omega
      refine (hasDisjointPaths_ext hPaths hRays hΛ (box_sub x₀ Rc r₀ _) h𝒜 (by omega) (by omega) J₀ ?_).2
      have h3 : M * ((shellBall x₀ l).card + 𝒜.card) ^ 3 + 𝒜.card * M < J₀.card := by
        rw [hJ₀]
        refine lt_of_le_of_lt ?_ hq₂big
        gcongr
      exact h3
    have hmI : m < (presOrbitals (M := M) (candOf Λ' x₀ l Rc r₀ A) 𝒜).card := by
      rw [hcard]
      nlinarith
    obtain ⟨Bad, hBad, hgood⟩ := count_region hPoly hMatch hCB hMin hE hP hI hcg hC hMp hMm
      (cutSites (nnGraph Λ') Bs) hΔ sd hlaw hz hzn (candOf Λ' x₀ l Rc r₀ A)
      (presOrbitals (candOf Λ' x₀ l Rc r₀ A) 𝒜) hq₂ hq₁₂ hmI hpaths hT₀ hε₀ hlam hτ₁ hτ0 hτ1 hlamτ
      (by rw [hcard]; exact hnum _ hk1 hk2)
    refine ⟨Bad, hBad.trans (ENNReal.ofReal_le_ofReal ?_), fun _ H hH hHB hcnt => ?_⟩
    · rw [hcard]
      exact hβ A hA _ hk1 hk2
    · have := hgood H hH hHB hcnt
      rwa [hcard] at this
  choose! Bad hBadμ hBad using key
  refine ⟨⋃ A ∈ 𝔄, ⋃ 𝒜 ∈ (shellSet x₀ (l + 1)).powerset, Bad A 𝒜, ?_, ?_⟩
  · refine (measure_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_sum fun A hA => (measure_biUnion_finset_le _ _).trans
      (Finset.sum_le_card_nsmul _ _ _ fun 𝒜 h𝒜 => hBadμ A hA 𝒜 h𝒜)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc]
  · intro H hH hHB A hA hcnt 𝒜 h𝒜 hne
    have hnot : decouple (orbitalsOf M Bs) H ∉ Bad A 𝒜 := fun h =>
      hHB (Set.mem_biUnion hA (Set.mem_biUnion (Finset.mem_powerset.2 h𝒜) h))
    have hc2 := count_decouple hH hz (orbitalsOf M Bs) (orbitalsOf M A) (orbitalsOf M (candOf Λ' x₀ l Rc r₀ A))
      (sub_candOf (h𝔄 A hA)) hcnt
    have hc3 := hBad A hA 𝒜 (Finset.mem_powerset.2 h𝒜) hne _ (isHermitian_decouple _ hH) hnot hc2
    rw [count_ge_eq hH hz Bs (candOf Λ' x₀ l Rc r₀ A) candOf_avoid 𝒜
      (fun a ha => shell_sub_candOf hbig (by omega) (h𝒜 ha))]
    exact hc3

end QD.M14Exterior
