module

public import QD.Lib.LocalityInverse
public import QD.Lib.LocalitySetup
public import QD.Defs.M3.Band
public import QD.Defs.M4.Setting
public import QD.Defs.M7.ContinuationIto

/-!
# Library: the data of the localization at one root

proof of Lemma 7.10 (Step 1 of Lemma 7.10): the choice of the input accuracy `q`, the exponent unit `u` and the
width units; the band approximations of the resolvents, of the inverses, of the factors of the transform and of the transfer; and
the three ways in which an approximation gives localization near a root.

Moved out of the body of the proof of Lemma 7.10 (`Proofs/M2Locality.lean`); also used for `M3LocderivClaim`.
-/

@[expose] public section

open scoped Matrix ComplexOrder NNReal ComplexConjugate Matrix.Norms.L2Operator

namespace QD.Lib.Locality

open QD.Lib.Approx QD.Lib.TransformLine QD.Lib.PairBounds

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- An inverse after the resolvents: bounded by a power of `W`, and bounded with the matrix after a scalar normalization. -/
def NormInv (W K A : ℝ) (Z : Matrix Λ Λ ℂ) : Prop :=
  IsUnit Z ∧ matOpNorm Z⁻¹ ≤ W ^ K ∧
    ∃ l : ℝ, 0 < l ∧ matOpNorm (((l⁻¹ : ℝ) : ℂ) • Z) ≤ A ∧ matOpNorm (((l : ℝ) : ℂ) • Z⁻¹) ≤ A

/-! ### Localization from an approximation -/

section Localization

variable {W δ p R D : ℝ} {N : ℕ} {x0 : Λ}

lemma loc_of_ap {E : Type*} [AddCommGroup E] {ν : AddGroupSeminorm E} {P : E → Prop} {z : E} (h : Ap W δ ν P N z)
    (hs : W ^ N * δ ≤ W ^ (-p)) : ∃ z', P z' ∧ ν (z - z') ≤ W ^ (-p) := by
  obtain ⟨-, z', h1, -, h2⟩ := h
  exact ⟨z', h1, h2.trans hs⟩

lemma siteLoc_of_ap {Z : Matrix Λ Λ ℂ} (h : Ap W δ opn (Supp id x0 R) N Z) (hs : W ^ N * δ ≤ W ^ (-p)) (hD : R ≤ D) :
    ∃ Z' : Matrix Λ Λ ℂ, (∀ x y, Z' x y ≠ 0 → Near x0 D x ∧ Near x0 D y) ∧ matOpNorm (Z - Z') ≤ W ^ (-p) := by
  obtain ⟨Z', h1, h2⟩ := loc_of_ap h hs
  exact ⟨Z', fun x y hxy => (h1.mono hD) x y hxy, h2⟩

lemma orbLoc_of_ap {Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (h : Ap W δ hsS (Supp Prod.fst x0 R) N Z)
    (hs : W ^ N * δ ≤ W ^ (-p)) (hD : R ≤ D) :
    ∃ Z' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, (∀ x y, block Z' x y ≠ 0 → Near x0 D x ∧ Near x0 D y) ∧
      matOpNorm (Z - Z') ≤ W ^ (-p) := by
  obtain ⟨Z', h1, h2⟩ := loc_of_ap h.hs_opn hs
  refine ⟨Z', fun x y hxy => ?_, h2⟩
  obtain ⟨i, j, hij⟩ : ∃ i j, Z' (x, i) (y, j) ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hxy (Matrix.ext h0)
  exact (h1.mono hD) (x, i) (y, j) hij

lemma vecLoc_of_ap {f : Λ → ℂ} (h : Ap W δ l2S (VSupp x0 R) N f) (hs : W ^ N * δ ≤ W ^ (-p)) (hD : R ≤ D) :
    ∃ f' : Λ → ℂ, (∀ x, f' x ≠ 0 → Near x0 D x) ∧ √(∑ x, ‖f x - f' x‖ ^ 2) ≤ W ^ (-p) := by
  obtain ⟨f', h1, h2⟩ := loc_of_ap h hs
  refine ⟨f', fun x hx => (h1.mono hD) x hx, ?_⟩
  rw [l2S_eq] at h2
  exact h2

end Localization

/-! ### The data -/

/-- The accuracy `q` and the constants of the widths, and for every configuration and root the approximations of all
undifferentiated factors. -/
theorem data (hInv : QD.M2Inverses.Stmt) (cstar : ℝ) (hc0 : 0 < cstar) (a b : ℝ) (ha : -2 < a) (hab : a ≤ b) (hb : b < 2)
    (K A : ℝ) (hA : 1 ≤ A) (p : ℝ) (hp : 0 < p) :
    ∃ q : ℝ, 0 < q ∧ ∃ Cp C : ℝ, 0 < Cp ∧ 0 < C ∧
    ∀ Wt : ℝ, 2 ≤ Wt →
    ∀ (Λ : Finset (Fin 3 → ℤ)) (c : Cond), (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ M : ℕ, 1 ≤ M → (M : ℝ) ≤ Wt ^ K →
    ∀ E₁ E₂ η : ℝ, E₁ ∈ Set.Icc a b → E₂ ∈ Set.Icc a b → 0 ≤ η → η ≤ 1 →
    ∀ up₁ up₂ : Bool, (up₁ = false → up₂ = false) →
    ∀ s s' : ℝ, 0 ≤ s → s ≤ s' → s' ≤ 1 →
    ∀ (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (gf : ℂ → Λ → ℂ) (𝒢 : Finpartition Λ) (b' : ℝ), 1 ≤ b' →
      let S := walkMatrix c Λ
      let 𝒬 := cellAverage 𝒢
      let τ' : ℝ := 1 - s'
      let ζ₁ : ℂ := ⟨E₁, η⟩
      let ζ₂ : ℂ := ⟨E₂, η⟩
      let mζ : ℂ → ℂ := fun ζ => if 0 < η then scStieltjes ζ else mscBoundary ζ.re
      let Gf : ℂ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ζ => shiftedResolvent H' S s ζ (gf ζ)
      let G₁ := if up₁ then Gf ζ₁ else (Gf ζ₁)ᴴ
      let G₂ := if up₂ then Gf ζ₂ else (Gf ζ₂)ᴴ
      let z₁ : ℂ := if up₁ then ζ₁ else starRingEnd ℂ ζ₁
      let z₂ : ℂ := if up₂ then ζ₂ else starRingEnd ℂ ζ₂
      let m₁ : ℂ := if up₁ then mζ ζ₁ else starRingEnd ℂ (mζ ζ₁)
      let m₂ : ℂ := if up₂ then mζ ζ₂ else starRingEnd ℂ (mζ ζ₂)
      let X := twoRes G₁ G₂
      let 𝒴 := continuation S (s' - s) X
      let Δ := specGap z₁ z₂
      let vs := vStarPair m₁ m₂
      let p₀ := M7.contPoint S s s' G₁ G₂
      let T := transformT 𝒬 τ' Δ vs p₀.1
      (∀ ζ ∈ ({ζ₁, ζ₂} : Set ℂ), M4.IsStabilityBranch H' S s ζ (gf ζ) ∧ matOpNorm (Gf ζ) ≤ Wt ^ K ∧
        M3.HasBlockSumBandApprox b' (Wt ^ (-q)) (Gf ζ)) →
      (∀ G' ∈ ({G₁, G₂} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)),
        NormInv Wt K A (1 - ((1 - s : ℝ) : ℂ) • (twoRes G' G' * cplx S))) →
      NormInv Wt K A (1 - ((s' - s : ℝ) : ℂ) • (X * cplx S)) →
      NormInv Wt K A (1 - ((s' - s : ℝ) : ℂ) • (cplx S * X)) →
      Root Λ → ∃ (u : ℕ) (δ U V : ℝ),
        Scales M Wt δ U u ∧ WalkOK S ∧ PairOK Wt δ U u S s s' G₁ G₂ ∧
        Ap Wt δ opn (Rng id b') (2 * u + 1) X ∧ b' ≤ U ∧ U ≤ V ∧
        12 * U ≤ Cp * b' * (1 + Real.log Wt) ^ C ∧
        21 * V ≤ Cp * (b' + M3.gridDiameter 𝒢) * (1 + Real.log Wt) ^ C ∧
        (∀ N : ℕ, N ≤ 1000 * u → Wt ^ N * δ ≤ Wt ^ (-p)) ∧ Wt ^ K ≤ Wt ^ u ∧
        (up₁ ≠ up₂ → Δ + τ' * vs ≠ 0 → matOpNorm T ≤ Wt ^ K →
          Fac Wt δ V (M3.gridDiameter 𝒢 : ℝ) u S 𝒬 T 𝒴 (kappa τ' Δ vs) (alphaTau τ' Δ vs) τ' ∧
          (NormInv Wt K A (1 + (τ' : ℂ) • (𝒴 * (1 - cplx S))) →
            Trans Wt δ V u S 𝒴 (1 + (τ' : ℂ) • (𝒴 * (1 - cplx S)))⁻¹ τ')) := by
  obtain ⟨c, hc, m, Hinv⟩ := ap_inverse hInv A hA
  set k : ℕ := ⌈K⌉₊ with hk
  set A₀ : ℝ := max |a| |b| with hA₀
  have hA₀2 : A₀ < 2 := by
    rw [hA₀, max_lt_iff, abs_lt, abs_lt]
    exact ⟨⟨ha, lt_of_le_of_lt hab hb⟩, ⟨lt_of_lt_of_le ha hab, hb⟩⟩
  have hA₀0 : 0 ≤ A₀ := le_trans (abs_nonneg a) (le_max_left _ _)
  set c₀ : ℝ := √((4 - A₀ ^ 2) / 64) with hc₀
  have hc₀0 : 0 < c₀ := by
    refine Real.sqrt_pos.2 (div_pos (sub_pos.2 ?_) (by norm_num))
    nlinarith
  obtain ⟨n0, hn0⟩ : ∃ n0 : ℕ, 1 + c₀⁻¹ ≤ (2 : ℝ) ^ n0 := by
    refine ⟨⌈1 + c₀⁻¹⌉₊, (Nat.le_ceil _).trans ?_⟩
    exact_mod_cast (Nat.lt_two_pow_self).le
  set u : ℕ := k + m + n0 + 3 with hudef
  set q : ℝ := p + 1000 * u with hqdef
  have hq : 0 < q := add_pos_of_pos_of_nonneg hp (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
  set θ : ℝ := 2 * q / c + 7 with hθdef
  have hθ1 : 1 ≤ θ := by
    have : 0 ≤ 2 * q / c := div_nonneg (mul_nonneg zero_le_two hq.le) hc.le
    linarith
  refine ⟨q, hq, 100 * θ ^ 2, 2, by positivity, two_pos, fun W hW Λ cf hcf hdeg M hM1 hMK E₁ E₂ η hE₁ hE₂ hη hη1
    up₁ up₂ hup s s' hs0 hss hs1 H' gf 𝒢 b' hb' => ?_⟩
  intro S 𝒬 τ' ζ₁ ζ₂ mζ Gf G₁ G₂ z₁ z₂ m₁ m₂ X 𝒴 Δ vs p₀ T hres hNI hNX hNX' r
  have hW0 : 0 < W := by linarith
  have hW1 : 1 ≤ W := by linarith
  set δ : ℝ := W ^ (-q) with hδdef
  have hδ : 0 ≤ δ := Real.rpow_nonneg hW0.le _
  have hδ1 : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hW1 (neg_nonpos.2 hq.le)
  have hlog : 0 ≤ Real.log W := Real.log_nonneg hW1
  set kd : ℕ := ⌈q * Real.log W / c⌉₊ + 1 with hkd
  have hkd1 : 1 ≤ kd := Nat.le_add_left _ _
  have hexp : Real.exp (-(c * kd)) ≤ δ := by
    rw [hδdef, Real.rpow_def_of_pos hW0]
    refine Real.exp_le_exp.2 ?_
    have h1 : q * Real.log W / c ≤ kd := by
      refine (Nat.le_ceil _).trans ?_
      exact_mod_cast Nat.le_succ _
    rw [div_le_iff₀ hc] at h1
    linarith
  set L : ℝ := 1 + Real.log W with hL
  have hL1 : 1 ≤ L := le_add_of_nonneg_right hlog
  set w₁ : ℝ := 2 * (kd : ℝ) + 1 with hw₁
  have hw1 : 1 ≤ w₁ := le_add_of_nonneg_left (mul_nonneg zero_le_two (Nat.cast_nonneg _))
  have hwθ : w₁ ≤ θ * L := by
    have h1 : (kd : ℝ) ≤ q * Real.log W / c + 2 := by
      have h2 := (Nat.ceil_lt_add_one (div_nonneg (mul_nonneg hq.le hlog) hc.le)).le
      rw [hkd]
      push_cast
      linarith
    have h3 : θ * L = 2 * q / c + 7 + 2 * (q * Real.log W / c) + 7 * Real.log W := by
      rw [hθdef, hL]
      ring
    have h4 : 0 ≤ 2 * q / c := div_nonneg (mul_nonneg zero_le_two hq.le) hc.le
    rw [hw₁, h3]
    linarith
  set U : ℝ := w₁ * b' with hU
  set d : ℝ := (M3.gridDiameter 𝒢 : ℝ) with hd
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  set V : ℝ := w₁ ^ 2 * (b' + d) with hV
  have hbU : b' ≤ U := le_mul_of_one_le_left (by linarith) hw1
  have hU1 : 1 ≤ U := hb'.trans hbU
  have hw2 : 1 ≤ w₁ ^ 2 := one_le_pow₀ hw1
  have hUV : w₁ * U ≤ V := by
    rw [hU, hV, ← mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hd0) (sq_nonneg _)
  have hUV' : U ≤ V := le_trans (le_mul_of_one_le_left (by linarith) hw1) hUV
  have hdV : d ≤ V := (le_add_of_nonneg_left (by linarith : (0 : ℝ) ≤ b')).trans (le_mul_of_one_le_left (by linarith) hw2)
  have hV1 : 1 ≤ V := hU1.trans hUV'
  -- the radii
  have hD₀ : 12 * U ≤ 100 * θ ^ 2 * b' * L ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    have h1 : w₁ ≤ θ ^ 2 * L ^ 2 := by
      rw [← mul_pow]
      exact hwθ.trans (le_self_pow₀ (one_le_mul_of_one_le_of_one_le hθ1 hL1) two_ne_zero)
    have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ b')
    have h3 : 0 ≤ θ ^ 2 * L ^ 2 * b' := mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by linarith)
    rw [hU]
    linarith [show 100 * θ ^ 2 * b' * L ^ 2 = 100 * (θ ^ 2 * L ^ 2 * b') by ring]
  have hD𝒬 : 21 * V ≤ 100 * θ ^ 2 * (b' + d) * L ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    have h1 : w₁ ^ 2 ≤ θ ^ 2 * L ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by linarith) hwθ 2
    have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ b' + d)
    have h3 : 0 ≤ θ ^ 2 * L ^ 2 * (b' + d) := mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by linarith)
    rw [hV]
    linarith [show 100 * θ ^ 2 * (b' + d) * L ^ 2 = 100 * (θ ^ 2 * L ^ 2 * (b' + d)) by ring]
  -- powers of `W`
  have hWK : W ^ K ≤ W ^ k := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hW1 (Nat.le_ceil K)
  have hku : W ^ k ≤ W ^ u := pow_le_pow_right₀ hW1 (by omega)
  have hsmall : ∀ N : ℕ, N ≤ 1000 * u → W ^ N * δ ≤ W ^ (-p) := by
    intro N hN
    have h1 : W ^ N ≤ W ^ (1000 * (u : ℝ)) := by
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le hW1 ?_
      exact_mod_cast hN
    refine (mul_le_mul_of_nonneg_right h1 hδ).trans_eq ?_
    rw [hδdef, ← Real.rpow_add hW0, hqdef]
    ring_nf
  have hsmall1 : ∀ N : ℕ, N ≤ 1000 * u → W ^ N * δ ≤ 1 := fun N hN =>
    (hsmall N hN).trans (Real.rpow_le_one_of_one_le_of_nonpos hW1 (neg_nonpos.2 hp.le))
  -- the walk and the scales
  have hcf0 : ∀ x j, 0 ≤ cf x j := fun x j => hc0.le.trans (hcf x j)
  have hS0 : ∀ x y, 0 ≤ S x y := QD.Lib.Walk.walkMatrix_nonneg hcf0 hdeg
  have hSsym : ∀ x y, S x y = S y x := QD.Lib.Walk.walkMatrix_symm
  have hSrow : ∀ x, ∑ y, S x y = 1 := QD.Lib.Walk.walkMatrix_row_sum
  have hWalk : WalkOK S := by
    refine ⟨hS0, fun x y => ?_, QD.Lib.Walk.norm_cplx_le_one_of_symm_stochastic S hSsym hS0 hSrow, fun x y hxy => ?_⟩
    · exact (Finset.single_le_sum (fun z _ => hS0 x z) (Finset.mem_univ y)).trans_eq (hSrow x)
    · have h1 : S x y ≠ 0 := fun h => hxy (by simp [cplx, h])
      exact_mod_cast QD.Lib.Walk.supDist_le_one_of_walkMatrix_ne_zero x y h1
  have hM : (M : ℝ) ≤ W ^ u := hMK.trans (hWK.trans hku)
  have hSc : Scales M W δ U u := ⟨hW, hδ, hU1, by omega, hM1, hM⟩
  have hSsymm : (cplx S)ᵀ = cplx S := by
    ext x y
    simp only [Matrix.transpose_apply, cplx, Matrix.map_apply, hSsym y x]
  -- the inverses
  have inv : ∀ (Z : Matrix Λ Λ ℂ) (w : ℝ) (N N' : ℕ), 0 ≤ w → Ap W δ opn (Rng id w) N Z → NormInv W K A Z →
      N + 3 * u ≤ N' → N ≤ 100 * u → Ap W δ opn (Rng id (w₁ * w)) N' Z⁻¹ := by
    intro Z w N N' hw hZ ⟨hu', hn, hl⟩ hN hN100
    have : Nonempty Λ := ⟨r.site⟩
    have h := Hinv W δ hW hδ hδ1 Λ this Z N k kd w hw hZ hu' (hn.trans hWK) hl (hsmall1 _ (by omega)) hkd1 hexp
    exact h.mono hW hδ (by omega)
  -- the resolvents
  have hres' : ∀ ζ ∈ ({ζ₁, ζ₂} : Set ℂ), Ap W δ opn (Rng Prod.fst b') u (Gf ζ) ∧
      Ap W δ opn (Rng Prod.fst b') u (Gf ζ)ᴴ := by
    intro ζ hζ
    obtain ⟨-, hn, hband⟩ := hres ζ hζ
    exact ap_resolvent (u := u) (k := k) hW hδ (by omega) (hn.trans hWK) hband hδ1
  have hG1 : Ap W δ opn (Rng Prod.fst b') u G₁ := by
    change Ap W δ opn (Rng Prod.fst b') u (if up₁ then Gf ζ₁ else (Gf ζ₁)ᴴ)
    split_ifs
    exacts [(hres' ζ₁ (Set.mem_insert _ _)).1, (hres' ζ₁ (Set.mem_insert _ _)).2]
  have hG2 : Ap W δ opn (Rng Prod.fst b') u G₂ := by
    change Ap W δ opn (Rng Prod.fst b') u (if up₂ then Gf ζ₂ else (Gf ζ₂)ᴴ)
    split_ifs
    exacts [(hres' ζ₂ (Set.mem_insert_of_mem _ rfl)).1, (hres' ζ₂ (Set.mem_insert_of_mem _ rfl)).2]
  have h1s : 0 ≤ 1 - s := by linarith
  have h1s1 : 1 - s ≤ 1 := by linarith
  have hds : 0 ≤ s' - s := by linarith
  have hds1 : s' - s ≤ 1 := by linarith
  have inv' : ∀ Z : Matrix Λ Λ ℂ, Ap W δ opn (Rng id (2 * b')) (3 * u) Z → NormInv W K A Z →
      Ap W δ opn (Rng id (2 * U)) (7 * u) Z⁻¹ := by
    intro Z hZ hNZ
    have h := inv Z (2 * b') (3 * u) (7 * u) (by linarith) hZ hNZ (by omega) (by omega)
    have e : w₁ * (2 * b') = 2 * U := by
      rw [hU]
      ring
    rwa [e] at h
  obtain ⟨hP, hX⟩ := pairOK_of hSc hWalk hb' hbU hs0 hss hs1 hG1 hG2 (NormInv W K A) inv'
    (hNI G₁ (Set.mem_insert _ _)) (hNI G₂ (Set.mem_insert_of_mem _ rfl)) hNX hNX'
  refine ⟨u, δ, U, V, hSc, hWalk, hP, hX, hbU, hUV', hD₀, hD𝒬, hsmall, hWK.trans hku, fun hne hden hT => ?_⟩
  have hup1 : up₁ = true := by
    cases h1 : up₁
    · exact absurd (h1.trans (hup h1).symm) hne
    · rfl
  have hup2 : up₂ = false := by
    cases h2 : up₂
    · rfl
    · exact absurd (hup1.trans h2.symm) hne
  have hEA : ∀ E ∈ Set.Icc a b, |E| ≤ A₀ := by
    intro E hE
    rw [abs_le]
    have h1 : -A₀ ≤ a := by
      have := neg_abs_le a
      have := le_max_left |a| |b|
      linarith
    have h2 : b ≤ A₀ := (le_abs_self b).trans (le_max_right _ _)
    exact ⟨h1.trans hE.1, hE.2.trans h2⟩
  have hmsc1 := msc_bounds (hEA E₁ hE₁) hA₀2 hη hη1 (mζ ζ₁) rfl
  have hmsc2 := msc_bounds (hEA E₂ hE₂) hA₀2 hη hη1 (mζ ζ₂) rfl
  have hsp := spec_bounds (E₁ := E₁) (E₂ := E₂) hmsc1.1 hmsc2.1 hmsc1.2 hmsc2.2 hη
  have hvs' : vs = vStarPair (mζ ζ₁) (conj (mζ ζ₂)) := by
    change vStarPair (if up₁ then mζ ζ₁ else conj (mζ ζ₁)) (if up₂ then mζ ζ₂ else conj (mζ ζ₂)) = _
    rw [hup1, hup2]
    rfl
  have hΔ' : Δ = specGap ⟨E₁, η⟩ (conj (⟨E₂, η⟩ : ℂ)) := by
    change specGap (if up₁ then ζ₁ else conj ζ₁) (if up₂ then ζ₂ else conj ζ₂) = _
    rw [hup1, hup2]
    rfl
  rw [← hvs', ← hΔ', ← hc₀] at hsp
  have hτ0 : 0 ≤ 1 - s' := sub_nonneg.2 hs1
  have hτ1 : 1 - s' ≤ 1 := by linarith
  have hden' : Δ + ((1 - s' : ℝ) : ℂ) * vs ≠ 0 := hden
  have htb := transform_bounds hc₀0 hτ0 hsp.1 hsp.2.1 hsp.2.2 hden'
  have hn0u : 1 + c₀⁻¹ ≤ W ^ u :=
    hn0.trans ((pow_le_pow_left₀ zero_le_two hW n0).trans (pow_le_pow_right₀ hW1 (by omega)))
  have h𝒬rng : Rng id d 𝒬 := rng_cellAverage 𝒢
  have hTeq : T = transformT 𝒬 (1 - s') Δ vs (M7.contPoint S s s' G₁ G₂).1 := rfl
  have h𝒴eq : 𝒴 = Matrix.of (M7.contPoint S s s' G₁ G₂).2 := rfl
  have h𝒴 : Ap W δ opn (Rng id (3 * U)) (10 * u) 𝒴 :=
    ap_band_mul hP.contL hX hW hδ (by linarith) (by omega)
  have F : Fac W δ V d u S 𝒬 T 𝒴 (kappa (1 - s') Δ vs) (alphaTau (1 - s') Δ vs) (1 - s') := by
    refine ⟨hW, hδ, hV1, hd0, hdV, by omega, hSsymm, hWalk.norm, hWalk.range, h𝒬rng, norm_cellAverage_le 𝒢,
      QD.Lib.cellAverage_transpose 𝒢, ?_, hT.trans (hWK.trans hku), h𝒴.imp fun _ h => h.mono (by linarith),
      htb.1.trans ((le_add_of_nonneg_left zero_le_one).trans hn0u), htb.2.trans hn0u, hτ0, hτ1⟩
    rw [hTeq]
    exact rng_transformT hd0 h𝒬rng _ _ _ _
  have hZ : Ap W δ opn (Rng id (4 * U)) (13 * u) (1 + ((1 - s' : ℝ) : ℂ) • (𝒴 * (1 - cplx S))) := by
    have h1 := F.ap_oneSubS
    have h2 := ap_band_mul (v := 4 * U) (M := 12 * u) h𝒴 h1 hW hδ (by linarith) (by omega)
    have h3 := ap_csmul (M := 12 * u) h2 hW hδ opn_smul (c := ((1 - s' : ℝ) : ℂ)) (k := 0) F.norm_tau
      (fun _ => Rng.smul _) (by omega)
    exact (F.ap_one (w := 4 * U) (by linarith)).add h3 hW hδ (fun _ _ => Rng.add) (by omega) (by omega)
  refine ⟨F, fun hNM => ?_⟩
  have h := inv _ (4 * U) (13 * u) (16 * u) (by linarith) hZ hNM (by omega) (by omega)
  exact ⟨h.imp fun _ h => h.mono (by linarith)⟩

end QD.Lib.Locality
