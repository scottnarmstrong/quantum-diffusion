module

public import QD.Proofs.M8Distances.LocEntries
public import QD.Lib.Approx
public import QD.Lib.SupDist
public import QD.Defs.M8.Stopping
public import QD.Lib.M8DistBand

/-!
# Lemma 13.8, Step 3 (Step 3 ): the groups of the localization and their far coefficients

"On intervals starting with `h̃_in ≤ 2h_in`, group the sites and bonds as in Step 2": one group per insertion box `B i` of
the correction at the start `c` of the interval (`M8.IsInsertionBoxes` at `h̃ = (1 - c)^{-1/2}`), a root going to the box of
`assign`. Items 4(a)-(b) of `Step3.lean`:
* `exists_boxes_of_reached`: if the left side of some `t > c` is reached, so is the right side of the correction time `c`, and the
  correction rule (`M8.IsCorrectionRule`) supplies the boxes. (On the event of `CIntervalBound` with `t > c` the boxes exist;
  for `t = c` the conclusion is trivial.)
* `site_mem_layerEnlarge`: the site of a root lies in the enlarged box of its group.
* `mem_of_near_root`: with `o`, `U` of `SegGroups.insertion_groups` at `d ≥ C₁h̃ + D`, the ball of radius `D` around the site of
  a root of group `i` lies in `U i`.
* `norm_entry_le_of_loc_root`, `QD.Lib.M8DistBand.norm_sum_apply_le_card_mul`: a coefficient localized near the site of the root (`locS D r Z` of
  Lemma 7.10, error `ε`) has entries `≤ ε` off `U i × U i`; a sum over the roots of a group, `≤ |𝒮| ε` (the hypotheses `hN`,
  `hD` of `loc_tail_of_groups`).
-/

@[expose] public section

open scoped Matrix

namespace QD.M8Distances

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The insertion boxes at the start of an interval** (proof of Lemma 13.6, proof of Lemma 13.8). See the
module docstring. -/
lemma exists_boxes_of_reached {S : Matrix Λ Λ ℝ} {𝒬 : Matrix Λ Λ ℂ} {Cpr qin μ₀ μ E ℓ ℓin : ℝ}
    {Λobs : Finset (Fin 3 → ℤ)} {qpol qstar : ℕ} {c₁ C₁ : ℝ} {Hhat Hdot Ytilde : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {g₀ : ℕ → Λ → ℂ} {c t : ℝ}
    (hrule : M8.IsCorrectionRule S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar c₁ C₁ Hhat Hdot Ytilde g₀)
    (hc : M8.IsCorrectionTime ℓ ℓin c) (hs₀ : M8.startTime ℓin ≤ c) (hct : c < t)
    (hRL : M8.IsReachedLeft S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar Hhat Ytilde g₀ t) :
    ∃ (N : ℕ) (B : Fin N → Finset (Fin 3 → ℤ)) (assign : Root Λ → Fin N) (xQ : Fin N → Fin 3 → ℤ),
      M8.IsInsertionBoxes Λ c₁ C₁ (heightLength (1 - c) 0) B assign xQ := by
  have hRR : M8.IsReachedRight S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar Hhat Ytilde g₀ c :=
    ⟨⟨hRL.1, hRL.2.1, fun u h1 h2 => hRL.2.2 u h1 (h2.trans hct)⟩, (hRL.2.2 c hs₀ hct).1⟩
  obtain ⟨_, N, B, assign, xQ, _, hB, _⟩ := (hrule c hc).1 hRR
  exact ⟨N, B, assign, xQ, hB⟩

/-- The site of a root lies in the enlarged box of its group. -/
lemma site_mem_layerEnlarge {c₁ C₁ hT : ℝ} {N : ℕ} {B : Fin N → Finset (Fin 3 → ℤ)} {assign : Root Λ → Fin N}
    {xQ : Fin N → Fin 3 → ℤ} (hB : M8.IsInsertionBoxes Λ c₁ C₁ hT B assign xQ) (r : Root Λ) :
    (Root.site r).1 ∈ M8.layerEnlarge Λ (B (assign r)) := by
  rcases hB.2.2.2.1 r with h | ⟨b, rfl, hb⟩
  · exact Finset.mem_filter.2 ⟨(Root.site r).2, _, h, by simp [supDist]⟩
  · refine Finset.mem_filter.2 ⟨(Root.site (Sum.inr b : Root Λ)).2, _, hb, ?_⟩
    rw [QD.Lib.SupDist.supDist_comm]
    exact QD.Lib.Approx.supDist_upper_le_one b

/-- **The ball around the site of a root lies in the enlargement of its group** when `b' + D ≤ d`. See the module docstring. -/
lemma mem_of_near_root {N : ℕ} {B : Fin N → Finset (Fin 3 → ℤ)} {assign : Root Λ → Fin N} {o : Fin N → Λ}
    {U : Fin N → Finset (Fin 3 → ℤ)} {b' D : ℝ} {d : ℕ}
    (hsite : ∀ r : Root Λ, (Root.site r).1 ∈ M8.layerEnlarge Λ (B (assign r)))
    (ho : ∀ i, ∀ w ∈ M8.layerEnlarge Λ (B i), (supDist w (o i).1 : ℝ) ≤ b')
    (hU : ∀ i (x : Λ), (supDist x.1 (o i).1 : ℝ) ≤ d → x.1 ∈ U i) (hd : b' + D ≤ d)
    (r : Root Λ) (x : Λ) (hx : (supDist x.1 (Root.site r).1 : ℝ) ≤ D) : x.1 ∈ U (assign r) := by
  refine hU _ x ?_
  have h : (supDist x.1 (o (assign r)).1 : ℝ) ≤
      supDist x.1 (Root.site r).1 + supDist (Root.site r).1 (o (assign r)).1 := by
    exact_mod_cast QD.Lib.Walk.supDist_triangle x.1 (Root.site r).1 (o (assign r)).1
  linarith [ho _ _ (hsite r)]

/-- **Far entries of a coefficient localized near a root** (`locS D r Z` of Lemma 7.10): off `U × U`, where `U` contains
the ball of radius `D` around the site of `r`, the entries are at most the error `ε`. -/
lemma norm_entry_le_of_loc_root {r : Root Λ} {D ε : ℝ} {U : Finset (Fin 3 → ℤ)} {Z : Matrix Λ Λ ℂ}
    (hZ : ∃ Z' : Matrix Λ Λ ℂ, (∀ x y, Z' x y ≠ 0 →
      (supDist x.1 (Root.site r).1 : ℝ) ≤ D ∧ (supDist y.1 (Root.site r).1 : ℝ) ≤ D) ∧ matOpNorm (Z - Z') ≤ ε)
    (hmem : ∀ x : Λ, (supDist x.1 (Root.site r).1 : ℝ) ≤ D → x.1 ∈ U) {x y : Λ} (hxy : ¬(x.1 ∈ U ∧ y.1 ∈ U)) :
    ‖Z x y‖ ≤ ε := by
  obtain ⟨Z', hs, hn⟩ := hZ
  exact norm_entry_le_of_approx hs hn fun h => hxy ⟨hmem x h.1, hmem y h.2⟩

end QD.M8Distances
