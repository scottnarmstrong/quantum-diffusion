module

public import QD.Statements.M11.EllipticClaim
public import QD.Proofs.EllipticClaim.Translate
public import QD.Proofs.EllipticClaim.Cube
public import QD.Lib.LengthLarge

/-!
# Proof of the claim `EllipticClaim` (§16.3, (16.18), range and input radius of `B_J`)

The bound `‖B_J - diag(c, 1)‖ ≤ CM^{-0.389}` is Lemma 16.6 applied to the clipped blocks, summed over the
offsets; with (C3) it gives the ellipticity. For `B^Λ` the block bounds are (16.8) of Lemma 16.5. The range and the
input radius come from the boxes read by a term, and the translation covariance from the uniqueness of the upper solutions.
-/

public section

open Filter

namespace QD.EllipticClaim

/-- **Claim `EllipticClaim`**. -/
theorem proof : QD.M11Form.Stmt → QD.M11Reconstruction.Stmt → QD.EllipticClaim.Stmt := by
  intro hF hR cstar hc0 hc1 lo hi hlo hlohi hhi
  obtain ⟨Cpr₀, Cbulk₀, hF⟩ := hF cstar hc0 hc1 lo hi hlo hlohi hhi
  refine ⟨Cpr₀, Cbulk₀, fun Cpr Cbulk hCpr hCbulk => ?_⟩
  obtain ⟨ν₀max, γ₂max, hν, hγ, Cemp₀, qStar₀, m₀, hF⟩ := hF Cpr Cbulk hCpr hCbulk
  refine ⟨ν₀max, γ₂max, hν, hγ, Cemp₀, qStar₀, m₀, fun p hp h1 h2 h3 h4 h5 h6 Cemp h7 h8 h9 h10 => ?_⟩
  obtain ⟨CG₀, hF⟩ := hF p hp h1 h2 h3 h4 h5 h6 Cemp h7 h8 h9 h10
  refine ⟨CG₀, fun CG hCG => ?_⟩
  obtain ⟨CF, MF, hF⟩ := hF CG hCG
  obtain ⟨CS, hCS0, hS⟩ := exists_stat_bound hR
  obtain ⟨CC, hCC0, hC⟩ := cube_quad_bound hR
  set C := max CS (CC * max CF 0) with hCdef
  have hC0 : 0 ≤ C := hCS0.trans (le_max_left _ _)
  have hB : 1 ≤ p.B := by
    obtain ⟨-, -, -, hb₃, -, -, -, -, -, -, -, -, hBmax, -, -⟩ := hp
    have h : 1000 * p.b₃ < p.B := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hBmax
    linarith only [h, hb₃]
  have hsmall : ∀ᶠ M : ℕ in atTop, C * (M : ℝ) ^ (-(0.389 : ℝ)) ≤ cstar / 2 := by
    have h : Tendsto (fun M : ℕ => C * (M : ℝ) ^ (-(0.389 : ℝ))) atTop (nhds (C * 0)) :=
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 0.389)).comp tendsto_natCast_atTop_atTop).const_mul C
    rw [mul_zero] at h
    exact h.eventually (ge_mem_nhds (half_pos hc0))
  have hlong : ∀ᶠ M : ℕ in atTop, ∀ j, (18 : ℝ) ≤ lengthJ M p.B j :=
    QD.Lib.LengthLarge.eventually_forall_lengthJ hB (eventually_ge_atTop 18)
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.1 ((hsmall.and hlong).and (eventually_ge_atTop (max MF 1)))
  refine ⟨C, M₁, fun M hM E hE j => ?_⟩
  obtain ⟨⟨hMsmall, hMlong⟩, hMF⟩ := hM₁ M hM
  have hM1 : 1 ≤ M := le_trans (le_max_right _ _) hMF
  intro J fnorm FS
  have hJ : (18 : ℝ) ≤ J := hMlong j
  have hJ1 : (1 : ℝ) ≤ J := le_trans (by norm_num) hJ
  constructor
  · intro sol hsol ω hlow hdeg
    have hω0 : ∀ x i, 0 ≤ ω.1 x i := fun x i => hc0.le.trans (hlow x i)
    have hbound : ∀ q q', FS q → FS q' →
        |statFormB sol E J ω q q' -
            ∑ᶠ x : Site, ((∑ i : Fin 3, ω.1 x i * q x (some i) * q' x (some i)) + q x none * q' x none)| ≤
          C * (M : ℝ) ^ (-(0.389 : ℝ)) * fnorm q * fnorm q' := by
      intro q q' hq hq'
      refine (hS M hM1 J E hJ1 sol ω q q' hq hq').trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (Nat.cast_nonneg M) _)) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    refine ⟨hbound, fun q hq => ?_, fun x a y b => statKernel_symm x a y b,
      fun x a y b => statKernel_range hJ x a y b,
      fun x ω' h => stat_inputRadius hM1 hJ hsol hω0 hdeg x ω' h, fun z x => stat_translate hM1 hJ1 hsol hω0 hdeg z x⟩
    have h := hbound q q hq hq
    rw [statForm_self] at h
    have hdiag : ∑ᶠ x : Site, ((∑ i : Fin 3, ω.1 x i * q x (some i) * q x (some i)) + q x none * q x none) =
        diagQ ω.1 q :=
      finsum_congr fun x => congrArg₂ _ (Finset.sum_congr rfl fun i _ => by ring) (by ring)
    have hN : 0 ≤ ∑ᶠ x : Site, ∑ c, q x c ^ 2 := finsum_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsq : fnorm q ^ 2 = ∑ᶠ x : Site, ∑ c, q x c ^ 2 := Real.sq_sqrt hN
    rw [hdiag, mul_assoc, ← sq, hsq] at h
    obtain ⟨e1, e2⟩ := abs_le.1 (h.trans (mul_le_mul_of_nonneg_right hMsmall hN))
    obtain ⟨d1, d2⟩ := diag_bounds hc0.le (hc1.trans (by norm_num)) hlow hdeg hq
    have hcN : cstar * (∑ᶠ x : Site, ∑ c, q x c ^ 2) ≤ ∑ᶠ x : Site, ∑ c, q x c ^ 2 :=
      mul_le_of_le_one_left hN (hc1.trans (by norm_num))
    rw [hsq]
    constructor <;> linarith only [d1, d2, e1, e2, hcN, hN]
  · intro cf hlow hdeg a₀ n 𝒢 hd a e ha0 ha he0 he H' hgood g hg Λ cubeNorm q
    have hform := hF M ((le_max_left _ _).trans hMF) cf hlow hdeg j n (cube a₀ n) E 𝒢 hd a e ha0 ha he0 he H' hgood g hg
    obtain ⟨-, -, -, -, hblocks, -⟩ := hform
    have hn : ⌈J⌉₊ ≤ n := by
      have h90 : J ^ Numbers.minSideExp ≤ (n : ℝ) := hd.2.1
      have h : J ≤ J ^ Numbers.minSideExp := by
        have := Real.rpow_le_rpow_of_exponent_le hJ1 (show (1 : ℝ) ≤ Numbers.minSideExp by
          unfold Numbers.minSideExp
          norm_num)
        rwa [Real.rpow_one] at this
      exact Nat.ceil_le.2 (h.trans h90)
    have hblocks' := fun π π1 π2 π3 π4 π5 m k hm hk =>
      (hblocks π π1 π2 π3 π4 π5 m k hm hk).trans (mul_le_mul_of_nonneg_right (le_max_left CF 0)
        (le_min (Real.rpow_nonneg (Nat.cast_nonneg M) _)
          (Real.rpow_nonneg (add_nonneg zero_le_one (QD.Lib.ResponseWeight.site_norm_nonneg k)) _)))
    have h := hC M hM1 J hJ1 cf a₀ n hn (max CF 0) (le_max_right _ _) _ hblocks' q
    have hε : CC * max CF 0 * (M : ℝ) ^ (-(0.389 : ℝ)) ≤ cstar / 2 :=
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (Nat.cast_nonneg M) _)).trans hMsmall
    have hfin := cube_elliptic hc0 hc1 hlow hdeg hε h
    have hsq : cubeNorm q ^ 2 = cubeNormSq a₀ n q :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => by
        split_ifs
        exacts [sq_nonneg _, le_rfl]))
    rw [hsq]
    exact hfin

end QD.EllipticClaim
