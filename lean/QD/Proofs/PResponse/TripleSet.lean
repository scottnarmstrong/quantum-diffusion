module

public import QD.Proofs.PResponse.Net
public import QD.Proofs.PResponse.Triples

/-!
# Proposition 17.1, Step 1: the finite set of triples

"Take a net of the parameters (17.2) with mesh `r^{-10}`; it has at most `Cr^{30}` points. … Given one prescribed list
of pairs … the event can be chosen to give (17.4) also for `𝒴` on that list."

`exists_triples`: a finite set `𝒯` of triples in the range, containing a point within `h` of every triple of the range (in each
coordinate) and the triple of every pair of the prescribed list `L` (in each of its four forms), with
`#𝒯 ≤ (6/h + 2)³ + 3#L`.
-/

@[expose] public section

open scoped ComplexConjugate

namespace QD.PResponse

/-- The candidate triples of the pairs of a list (one for each form of a pair). -/
noncomputable def listTriples (L : Finset (ℂ × ℂ)) : Finset (ℝ × ℝ × ℝ) :=
  L.biUnion fun zz => {(zz.1.re, zz.2.re, zz.1.im), (zz.2.re, zz.1.re, zz.2.im), (zz.1.re, zz.2.re, -zz.1.im)}

lemma card_listTriples_le (L : Finset (ℂ × ℂ)) : (listTriples L).card ≤ 3 * L.card := by
  unfold listTriples
  refine Finset.card_biUnion_le.trans ?_
  rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun zz _ => ?_
  refine (Finset.card_insert_le _ _).trans ?_
  have := Finset.card_insert_le (zz.2.re, zz.1.re, zz.2.im) {(zz.1.re, zz.2.re, -zz.1.im)}
  rw [Finset.card_singleton] at this
  omega

lemma mem_listTriples {L : Finset (ℂ × ℂ)} {zz : ℂ × ℂ} (hzz : zz ∈ L) {t : ℝ × ℝ × ℝ}
    (h : zz = (up₁ t, conj (up₂ t)) ∨ zz = (conj (up₂ t), up₁ t) ∨ zz = (up₁ t, up₂ t) ∨
      zz = (conj (up₁ t), conj (up₂ t))) : t ∈ listTriples L := by
  unfold listTriples
  refine Finset.mem_biUnion.2 ⟨zz, hzz, ?_⟩
  rcases h with rfl | rfl | rfl | rfl
  · simp
  · simp
  · simp
  · simp

/-- `#{m : ℤ ≤ ⌊hi/h⌋} - ⌊lo/h⌋ + 1 ≤ 6/h + 2` for `[lo, hi] = [-3, 3]`. -/
lemma toNat_floor_le {h : ℝ} (hh : 0 < h) : (((⌊3 / h⌋ + 1 - ⌊-3 / h⌋).toNat : ℕ) : ℝ) ≤ 6 / h + 2 := by
  have h1 : (⌊3 / h⌋ : ℝ) ≤ 3 / h := Int.floor_le _
  have h2 : -3 / h - 1 < (⌊-3 / h⌋ : ℝ) := by have := Int.lt_floor_add_one (-3 / h); linarith
  have e : -3 / h = -(3 / h) := by ring
  have h3 : 0 ≤ 3 / h := by positivity
  rcases le_or_gt 0 (⌊3 / h⌋ + 1 - ⌊-3 / h⌋) with hm | hm
  · have : (((⌊3 / h⌋ + 1 - ⌊-3 / h⌋).toNat : ℤ) : ℝ) = ((⌊3 / h⌋ + 1 - ⌊-3 / h⌋ : ℤ) : ℝ) := by
      rw [Int.toNat_of_nonneg hm]
    rw [show (((⌊3 / h⌋ + 1 - ⌊-3 / h⌋).toNat : ℕ) : ℝ) = (((⌊3 / h⌋ + 1 - ⌊-3 / h⌋).toNat : ℤ) : ℝ) by
      push_cast; rfl, this]
    push_cast
    have e6 : 6 / h = 2 * (3 / h) := by ring
    linarith
  · rw [Int.toNat_of_nonpos hm.le]
    push_cast
    positivity

/-- **The triples of Step 1** (proof of Proposition 17.1). -/
theorem exists_triples {J r ν E h : ℝ} (hJ : 1 ≤ J) (hν : 0 ≤ ν) (hr : 0 < r) (hE : |E| ≤ 2)
    (hJr : J ^ ν * r ^ (-2 : ℝ) ≤ 1) (hh : 0 < h) (L : Finset (ℂ × ℂ)) :
    ∃ 𝒯 : Finset (ℝ × ℝ × ℝ), 𝒯.Nonempty ∧ (∀ t ∈ 𝒯, IsM12Pair J r ν E (up₁ t) (conj (up₂ t))) ∧
      (∀ t : ℝ × ℝ × ℝ, IsM12Pair J r ν E (up₁ t) (conj (up₂ t)) →
        ∃ t' ∈ 𝒯, |t.1 - t'.1| ≤ h ∧ |t.2.1 - t'.2.1| ≤ h ∧ |t.2.2 - t'.2.2| ≤ h) ∧
      (∀ zz ∈ L, ∀ t : ℝ × ℝ × ℝ, IsM12Pair J r ν E (up₁ t) (conj (up₂ t)) →
        (zz = (up₁ t, conj (up₂ t)) ∨ zz = (conj (up₂ t), up₁ t) ∨ zz = (up₁ t, up₂ t) ∨
          zz = (conj (up₁ t), conj (up₂ t))) → t ∈ 𝒯) ∧
      (𝒯.card : ℝ) ≤ (6 / h + 2) ^ 3 + 3 * L.card := by
  classical
  set Rg : Set (ℝ × ℝ × ℝ) := {t | IsM12Pair J r ν E (up₁ t) (conj (up₂ t))} with hRg
  have hbox : ∀ t ∈ Rg, t.1 ∈ Set.Icc (-3) 3 ∧ t.2.1 ∈ Set.Icc (-3) 3 ∧ t.2.2 ∈ Set.Icc (-3) 3 := by
    intro t ht
    obtain ⟨b1, b2, b3⟩ := triple_bounds ht
    have hJν : 0 < J ^ (-ν) := Real.rpow_pos_of_pos (one_pos.trans_le hJ) _
    have hη : 0 < t.2.2 := by
      by_contra hn
      push Not at hn
      nlinarith [sq_nonneg r]
    have hη1 : t.2.2 ≤ 1 := by
      have e : J ^ ν * r ^ (-2 : ℝ) = J ^ ν / r ^ 2 := by
        rw [Real.rpow_neg hr.le, show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        ring
      rw [e, div_le_one (by positivity)] at hJr
      nlinarith [sq_nonneg r]
    have a1 := abs_nonneg (t.1 - E)
    have a2 := abs_nonneg (t.2.1 - E)
    have c1 := abs_le.1 (show |t.1 - E| ≤ 1 by linarith)
    have c2 := abs_le.1 (show |t.2.1 - E| ≤ 1 by linarith)
    have cE := abs_le.1 hE
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨N, hNR, hNc, hNn⟩ := exists_mesh_net Rg hh hbox
  refine ⟨N ∪ (listTriples L).filter (· ∈ Rg), ?_, ?_, ?_, ?_, ?_⟩
  · -- the range contains `(E, E, r^{-2})`
    have h0 : (E, E, r ^ (-2 : ℝ)) ∈ Rg := by
      refine ⟨E, E, r ^ (-2 : ℝ), rfl, by simp [conj_up₂], by simp; positivity, ?_, ?_⟩
      · have e : r ^ 2 * r ^ (-2 : ℝ) = 1 := by
          rw [Real.rpow_neg hr.le, show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          field_simp
        rw [e]
        exact Real.rpow_le_one_of_one_le_of_nonpos hJ (by linarith)
      · have e : r ^ 2 * r ^ (-2 : ℝ) = 1 := by
          rw [Real.rpow_neg hr.le, show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          field_simp
        rw [e]
        exact Real.one_le_rpow hJ hν
    obtain ⟨y, hy, -⟩ := hNn _ h0
    exact ⟨y, Finset.mem_union_left _ hy⟩
  · intro t ht
    rcases Finset.mem_union.1 ht with ht | ht
    · exact hNR t ht
    · exact (Finset.mem_filter.1 ht).2
  · intro t ht
    obtain ⟨y, hy, hyd⟩ := hNn t ht
    exact ⟨y, Finset.mem_union_left _ hy, hyd⟩
  · intro zz hzz t ht hf
    exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨mem_listTriples hzz hf, ht⟩)
  · have h1 := Finset.card_union_le N ((listTriples L).filter (· ∈ Rg))
    have h2 := (Finset.card_filter_le (listTriples L) (· ∈ Rg)).trans (card_listTriples_le L)
    have h3 : (N.card : ℝ) ≤ (6 / h + 2) ^ 3 := by
      refine (Nat.cast_le.2 hNc).trans ?_
      push_cast
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (toNat_floor_le hh) 3
    have h4 : ((N ∪ (listTriples L).filter (· ∈ Rg)).card : ℝ) ≤ N.card + 3 * L.card := by
      exact_mod_cast h1.trans (Nat.add_le_add_left h2 _)
    linarith

end QD.PResponse
