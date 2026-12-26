module

public import QD.Lib.M11CorrectorFields.Decomp

/-!
# Library: the truncated series with an approximate projection (proof of Lemma 16.9)

In a Banach space with local elements `Loc r`: the iterates `p_{k+1} = e + 𝒫𝒦p_k` and `p̃_{k+1} = e + 𝒫_R𝒦p̃_k` started at
`e ∈ Loc R_min`, for contractions `𝒫`, `𝒫_R` and `‖𝒦‖ ≤ q ≤ 1`, where `𝒦` doubles at most the input radius and `𝒫` is the limit
of the approximations of `hasDecomp_of_approx`.

* "each partial sum of (16.21) through degree `k`, also after one further action of `B_J` or `𝒦`, admits a
  decomposition with (16.28) at most `C_prj^{k+2}`" (`hasDecomp_iterate`);
* "Subtracting the iterations, for `k < k_prj` we get `‖p̃_{k+1} - p_{k+1}‖ ≤ q‖p̃_k - p_k‖ + CR_minJ⁵/R`"
  (`norm_approxIter_sub_le`);
* the tail of the series: `‖p - p_k‖ ≤ q^k ‖p - e‖` for a fixed point `p = e + 𝒫𝒦p` (`norm_fixed_sub_iter_le`).
-/

@[expose] public section

namespace QD.Lib.M11CorrectorFields

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  {Loc : ℝ → Set H} {Rmin : ℝ}

/-- **`𝒫` maps an element of weight `W` to an element of weight `K_C W`.** -/
lemma HasDecomp.applyP (hmono : ∀ r r', r ≤ r' → Loc r ⊆ Loc r')
    (hsub : ∀ r a b, a ∈ Loc r → b ∈ Loc r → a - b ∈ Loc r) (Pinf : H →L[ℝ] H) (Pr : ℕ → H →L[ℝ] H)
    (hcontr : ∀ R z, ‖Pr R z‖ ≤ ‖z‖) (hloc : ∀ (R : ℕ) r z, Rmin ≤ r → z ∈ Loc r → Pr R z ∈ Loc (r + 4 * R + 2))
    {C : ℝ} (hC : 0 ≤ C)
    (herr : ∀ (R : ℕ) r z, Rmin ≤ r → r ≤ R → z ∈ Loc r → ‖Pinf z - Pr R z‖ ≤ C * (r / R) ^ (3 / 2 : ℝ) * ‖z‖)
    (hR1 : 1 ≤ Rmin) {y : H} {W : ℝ} (h : HasDecomp Loc Rmin y W) :
    HasDecomp Loc Rmin (Pinf y) (approxConst C * W) := by
  obtain ⟨Y, r, hY, hr, hs, hws, hle⟩ := h
  have hd : ∀ n, HasDecomp Loc Rmin (Pinf (Y n)) (approxConst C * (r n * ‖Y n‖)) := fun n => by
    have := hasDecomp_of_approx hmono hsub Pinf Pr hcontr hloc hC herr hR1 (hr n) (hY n)
    rwa [mul_assoc] at this
  have h := HasDecomp.of_hasSum (zero_lt_one.trans_le hR1) (Pinf.hasSum hs) hd (hws.mul_left _)
  rw [tsum_mul_left] at h
  exact h.mono (mul_le_mul_of_nonneg_left hle (approxConst_nonneg hC))

/-- The iterates `x ↦ e + T x` started at `e`. -/
def affIter (e : H) (T : H → H) : ℕ → H
  | 0 => e
  | k + 1 => e + T (affIter e T k)

omit [NormedSpace ℝ H] [CompleteSpace H] in
lemma affIter_succ (e : H) (T : H → H) (k : ℕ) : affIter e T (k + 1) = e + T (affIter e T k) :=
  rfl

/-- **The weight of the exact iterates**: `W(p_k) ≤ r_e ‖e‖ (1 + 2K_C)^k`. -/
lemma hasDecomp_iterate (h0 : ∀ r, (0 : H) ∈ Loc r) (hmono : ∀ r r', r ≤ r' → Loc r ⊆ Loc r')
    (hsub : ∀ r a b, a ∈ Loc r → b ∈ Loc r → a - b ∈ Loc r) (Pinf : H →L[ℝ] H) (Pr : ℕ → H →L[ℝ] H)
    (hcontr : ∀ R z, ‖Pr R z‖ ≤ ‖z‖) (hloc : ∀ (R : ℕ) r z, Rmin ≤ r → z ∈ Loc r → Pr R z ∈ Loc (r + 4 * R + 2))
    {C : ℝ} (hC : 0 ≤ C)
    (herr : ∀ (R : ℕ) r z, Rmin ≤ r → r ≤ R → z ∈ Loc r → ‖Pinf z - Pr R z‖ ≤ C * (r / R) ^ (3 / 2 : ℝ) * ‖z‖)
    (hR1 : 1 ≤ Rmin) (K : H →L[ℝ] H) (hK : ∀ z, ‖K z‖ ≤ ‖z‖) (hKloc : ∀ r z, Rmin ≤ r → z ∈ Loc r → K z ∈ Loc (2 * r))
    {e : H} {re : ℝ} (he : e ∈ Loc re) (hre : Rmin ≤ re) (k : ℕ) :
    HasDecomp Loc Rmin (affIter e (fun x => Pinf (K x)) k) (re * ‖e‖ * (1 + 2 * approxConst C) ^ k) := by
  have hR0 : 0 ≤ Rmin := zero_le_one.trans hR1
  have hKC := approxConst_nonneg hC
  have hw0 : 0 ≤ re * ‖e‖ := mul_nonneg (hR0.trans hre) (norm_nonneg _)
  induction k with
  | zero => simpa [affIter] using hasDecomp_single h0 he hre
  | succ k ih =>
    have h1 := HasDecomp.map K zero_le_one (fun z => by simpa using hK z) hKloc hR0 ih
    have h2 := HasDecomp.applyP hmono hsub Pinf Pr hcontr hloc hC herr hR1 h1
    have h3 := HasDecomp.add h0 (zero_lt_one.trans_le hR1) (hasDecomp_single h0 he hre) h2
    refine h3.mono ?_
    have hp : 1 ≤ (1 + 2 * approxConst C) ^ k := one_le_pow₀ (by linarith)
    rw [pow_succ]
    nlinarith [mul_nonneg hw0 (pow_nonneg (by linarith : (0 : ℝ) ≤ 1 + 2 * approxConst C) k)]

omit [CompleteSpace H] in
/-- **The difference of the approximate and the exact iterates** is at most the sum of the errors `‖(𝒫_R - 𝒫)𝒦p_k‖`. -/
lemma norm_approxIter_sub_le (e : H) (Pinf PR K : H →L[ℝ] H) (hPR : ∀ z, ‖PR z‖ ≤ ‖z‖) (hK : ∀ z, ‖K z‖ ≤ ‖z‖)
    (n : ℕ) : ‖affIter e (fun x => PR (K x)) n - affIter e (fun x => Pinf (K x)) n‖ ≤
      ∑ k ∈ Finset.range n, ‖PR (K (affIter e (fun x => Pinf (K x)) k)) - Pinf (K (affIter e (fun x => Pinf (K x)) k))‖ := by
  induction n with
  | zero => simp [affIter]
  | succ n ih =>
    rw [Finset.sum_range_succ, affIter_succ, affIter_succ]
    set a := affIter e (fun x => PR (K x)) n
    set b := affIter e (fun x => Pinf (K x)) n
    have e1 : e + PR (K a) - (e + Pinf (K b)) = PR (K (a - b)) + (PR (K b) - Pinf (K b)) := by
      rw [map_sub, map_sub]
      abel
    rw [e1]
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    exact (hPR _).trans ((hK _).trans ih)

omit [CompleteSpace H] in
/-- **The tail**: a fixed point `p = e + 𝒫𝒦p` with `‖𝒫𝒦z‖ ≤ q‖z‖` satisfies `‖p - p_k‖ ≤ q^k ‖p - e‖`. -/
lemma norm_fixed_sub_iter_le (e : H) (T : H →L[ℝ] H) {q : ℝ} (hq : 0 ≤ q) (hT : ∀ z, ‖T z‖ ≤ q * ‖z‖) {p : H}
    (hp : p = e + T p) (k : ℕ) : ‖p - affIter e (fun x => T x) k‖ ≤ q ^ k * ‖p - e‖ := by
  induction k with
  | zero => simp [affIter]
  | succ k ih =>
    rw [affIter_succ]
    have e1 : p - (e + T (affIter e (fun x => T x) k)) = T (p - affIter e (fun x => T x) k) := by
      conv_lhs => rw [hp]
      rw [map_sub]
      abel
    rw [e1, pow_succ]
    refine (hT _).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left ih hq, norm_nonneg (p - e), pow_nonneg hq k]

end QD.Lib.M11CorrectorFields
