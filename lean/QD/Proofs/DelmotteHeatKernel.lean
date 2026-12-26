module

public import QD.Statements.Background.DelmotteHeatKernel
public import QD.Proofs.DelmotteHeatKernel.Tail

/-!
# Proof of `QD.DelmotteHeatKernel.Stmt` (`DelmotteHeatKernel`)

The Gaussian upper bound `(S^k)_{xy} ≤ C k^{-3/2} e^{-c |x-y|_∞²/k}` for the lazy walk with conductances `≥ c_*`, with
Grigor'yan's iteration in place of the Carlen–Kusuoka–Stroock argument:

* Nash inequality on `ℤ³` by comparison with moving averages (`Nash`), and on-diagonal decay
  `‖S^n δ_x‖₂² ≤ (108/c_*)^{3/2} n^{-3/2}` by Nash's recursion (`OnDiagonal`);
* the energy inequality of the lazy walk and Davies' twist `e^{μ xᵢ} S e^{-μ xᵢ}`, `‖·‖ ≤ (1 + 24μ²)^{1/2}` on `ℓ²`
  (`Energy`, `Twist`), which gives the Gaffney estimate for half-spaces;
* Gaussian tails of `S^n δ_x` in half-spaces by strong induction on `n` (`Tail`);
* `(S^k)_{xy} = ∑_z (S^m δ_x)(z) (S^l δ_y)(z)` (`k = m + l`), split along the half-space through the midpoint in the
  coordinate that realizes `|x - y|_∞`.
-/

@[expose] public section

open Function QD.Lib.WalkOps QD.Lib.Nash

namespace QD.DelmotteHeatKernel

variable {c : Cond}

/-- The kernel of `S^m` against a finitely supported function. -/
lemma opPow_eq_finsum (c : Cond) (m : ℕ) (x : Site) {F : Site → ℝ} (hF : F.HasFiniteSupport) :
    opPow c m F x = ∑ᶠ z, col c x m z * F z := by
  induction m generalizing F with
  | zero =>
    change F x = ∑ᶠ z, delta x z * F z
    rw [finsum_eq_single _ x fun z hz => by simp [delta, hz]]
    simp [delta]
  | succ m ih =>
    have e1 : opPow c (m + 1) F = opPow c m (op c F) := by
      have := opPow_add_iter c m 1 F
      rw [this]
      rfl
    rw [e1, ih (fs_op c hF)]
    have e2 : col c x (m + 1) = op c (col c x m) := rfl
    rw [e2, finsum_op_mul_comm c (fs_col c x m) hF]

lemma rpow_third_le {m n : ℕ} (hn : 1 ≤ n) (hmn : (n : ℝ) ≤ 3 * m) :
    (m : ℝ) ^ (-(3 / 2) : ℝ) ≤ 6 * (n : ℝ) ^ (-(3 / 2) : ℝ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h3 : (3 : ℝ) ^ (3 / 2 : ℝ) ≤ 6 := by
    have h : ((3 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = 27 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    have h0 : 0 ≤ (3 : ℝ) ^ (3 / 2 : ℝ) := by positivity
    nlinarith
  calc (m : ℝ) ^ (-(3 / 2) : ℝ) ≤ ((n : ℝ) / 3) ^ (-(3 / 2) : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
    _ = 3 ^ (3 / 2 : ℝ) * (n : ℝ) ^ (-(3 / 2) : ℝ) := by
        rw [div_eq_mul_inv, Real.mul_rpow hnR.le (by norm_num), Real.inv_rpow (by norm_num),
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), inv_inv, mul_comm]
    _ ≤ 6 * (n : ℝ) ^ (-(3 / 2) : ℝ) := mul_le_mul_of_nonneg_right h3 (by positivity)

lemma supDist_le_one_of_eq {x y : Site} (j : Fin 3) (h : y = x + coordVec j ∨ y = x - coordVec j) :
    supDist x y ≤ 1 := by
  refine Finset.sup_le fun i _ => ?_
  rcases h with h | h <;> subst h <;> simp only [Pi.add_apply, Pi.sub_apply, coordVec_apply] <;>
    split_ifs <;> simp

/-- One step of the walk: `S_xy ≤ 1`, and `S_xy = 0` for `|x - y|_∞ ≥ 2`. -/
lemma walkPow_one_le (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (x y : Site) :
    walkPow c 1 x y ≤ 1 ∧ (2 ≤ supDist x y → walkPow c 1 x y = 0) := by
  have e : walkPow c 1 x y = op c (delta y) x := congrFun (walkPow_col c 1 y) x
  rw [e]
  have hd : ∀ w, delta y w ≤ 1 := fun w => by unfold delta; split_ifs <;> norm_num
  have hd0 : ∀ w, 0 ≤ delta y w := fun w => by unfold delta; split_ifs <;> norm_num
  refine ⟨?_, fun h2 => ?_⟩
  · unfold op
    have h1 : (1 - c.degree x) * delta y x ≤ 1 - c.degree x :=
      mul_le_of_le_one_right (by linarith [hdeg x]) (hd x)
    have h2 : ∑ j, (c x j * delta y (x + coordVec j) + c (x - coordVec j) j * delta y (x - coordVec j)) ≤
        c.degree x :=
      Finset.sum_le_sum fun j _ => add_le_add (mul_le_of_le_one_right (hc _ _) (hd _))
        (mul_le_of_le_one_right (hc _ _) (hd _))
    linarith
  · have hne : ∀ w, delta y w ≠ 0 → w = y := fun w hw => by
      unfold delta at hw
      split_ifs at hw with h
      · exact h
      · exact absurd rfl hw
    have hx : delta y x = 0 := by
      by_contra h
      have := hne x h
      subst this
      simp [supDist] at h2
    have hp : ∀ j, delta y (x + coordVec j) = 0 := fun j => by
      by_contra h
      have := supDist_le_one_of_eq j (Or.inl (hne _ h).symm)
      omega
    have hm : ∀ j, delta y (x - coordVec j) = 0 := fun j => by
      by_contra h
      have := supDist_le_one_of_eq j (Or.inr (hne _ h).symm)
      omega
    simp [op, hx, hp, hm]

theorem proof : QD.DelmotteHeatKernel.Stmt := by
  intro cstar hcs
  set Cd : ℝ := (108 / cstar) ^ (3 / 2 : ℝ) with hCd
  set K : ℝ := 12 * Cd * Real.exp 200 with hK
  have hCd0 : 0 ≤ Cd := by positivity
  have hK0 : 0 ≤ K := by positivity
  refine ⟨6 * K + 6 * Cd + 3, 1 / 9600, by positivity, by norm_num, ?_⟩
  intro cond hc hdeg k hk x y
  have hc0 : ∀ x j, 0 ≤ cond x j := fun x j => hcs.le.trans (hc x j)
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hkp : 0 ≤ (k : ℝ) ^ (-(3 / 2) : ℝ) := by positivity
  set d : ℝ := (supDist x y : ℝ) with hd
  have hd0 : 0 ≤ d := by positivity
  set u : ℝ := Real.exp (-(1 / 9600 * d ^ 2 / k)) with hu
  have hu0 : 0 < u := Real.exp_pos _
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · -- one step
    have hk1 : k = 1 := by omega
    subst hk1
    obtain ⟨h1, h2⟩ := walkPow_one_le hc0 hdeg x y
    by_cases hd2 : 2 ≤ supDist x y
    · rw [h2 hd2]
      positivity
    · have hd1 : d ≤ 1 := by
        have : supDist x y ≤ 1 := by omega
        rw [hd]
        exact_mod_cast this
      have hu1 : 1 / 3 ≤ u := by
        rw [hu]
        have : -(1 / 9600) ≤ -(1 / 9600 * d ^ 2 / ((1 : ℕ) : ℝ)) := by
          rw [Nat.cast_one, div_one]
          nlinarith
        linarith [Real.add_one_le_exp (-(1 / 9600 * d ^ 2 / ((1 : ℕ) : ℝ)))]
      simp only [Nat.cast_one, Real.one_rpow, mul_one]
      nlinarith
  -- `k ≥ 2`: split `k = m + l`
  set l := k / 2 with hl
  set m := k - l with hm
  have hl1 : 1 ≤ l := by omega
  have hm1 : 1 ≤ m := by omega
  have hkml : k = m + l := by omega
  have hmk : (m : ℝ) ≤ k := by exact_mod_cast (show m ≤ k by omega)
  have hlk : (l : ℝ) ≤ k := by exact_mod_cast (show l ≤ k by omega)
  have hm3 : (k : ℝ) ≤ 3 * m := by exact_mod_cast (show k ≤ 3 * m by omega)
  have hl3 : (k : ℝ) ≤ 3 * l := by exact_mod_cast (show k ≤ 3 * l by omega)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm1
  have hlR : (0 : ℝ) < l := by exact_mod_cast hl1
  have hkernel : walkPow cond k x y = ∑ᶠ z, col cond x m z * col cond y l z := by
    have e : walkPow cond k x y = opPow cond k (delta y) x := congrFun (walkPow_col cond k y) x
    rw [e, hkml, opPow_add_iter]
    exact opPow_eq_finsum cond m x (fs_col cond y l)
  -- the coordinate realizing `|x - y|_∞`
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => (x i - y i).natAbs)
  have hdi : d = |((x i : ℝ) - y i)| := by
    rw [hd]
    unfold supDist
    rw [hi, Nat.cast_natAbs, Int.cast_abs]
    push_cast
    rfl
  obtain ⟨s, hs, hsd⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ((s * y i : ℤ) : ℝ) - ((s * x i : ℤ) : ℝ) = d := by
    by_cases hxy : x i ≤ y i
    · refine ⟨1, Or.inl rfl, ?_⟩
      have : (x i : ℝ) ≤ y i := by exact_mod_cast hxy
      rw [hdi, abs_of_nonpos (by linarith)]
      push_cast
      ring
    · refine ⟨-1, Or.inr rfl, ?_⟩
      have : (y i : ℝ) < x i := by exact_mod_cast (not_le.mp hxy)
      rw [hdi, abs_of_pos (by linarith)]
      push_cast
      ring
  have hs' : -s = 1 ∨ -s = -1 := by rcases hs with h | h <;> simp [h]
  -- the weights
  set t : ℝ := Real.exp (1 / 9600 * d ^ 2 / k) with ht
  have ht0 : 0 < t := Real.exp_pos _
  have htu : t * u = 1 := by rw [ht, hu, ← Real.exp_add]; simp
  set A : Site → Prop := fun z => ((s * x i : ℤ) : ℝ) + d / 2 ≤ ((s * z i : ℤ) : ℝ)
  set B : Site → Prop := fun z => ((-s * y i : ℤ) : ℝ) + d / 2 ≤ ((-s * z i : ℤ) : ℝ)
  set f := col cond x m
  set g := col cond y l
  have hpt : ∀ z, f z * g z ≤ t / 2 * (if A z then f z ^ 2 else 0) + (u / 2 * g z ^ 2 +
      (u / 2 * f z ^ 2 + t / 2 * (if B z then g z ^ 2 else 0))) := by
    intro z
    have k1 : f z * g z ≤ t / 2 * f z ^ 2 + u / 2 * g z ^ 2 := by
      nlinarith [mul_nonneg hu0.le (sq_nonneg (t * f z - g z))]
    have k2 : f z * g z ≤ u / 2 * f z ^ 2 + t / 2 * g z ^ 2 := by
      nlinarith [mul_nonneg hu0.le (sq_nonneg (t * g z - f z))]
    have p1 : 0 ≤ u / 2 * f z ^ 2 := by positivity
    have p2 : 0 ≤ u / 2 * g z ^ 2 := by positivity
    by_cases hA : A z
    · rw [ite_eq_left hA]
      have : 0 ≤ t / 2 * (if B z then g z ^ 2 else 0) := by split_ifs <;> positivity
      linarith
    · have hB : B z := by
        simp only [A, B] at hA ⊢
        push Not at hA
        push_cast at hA hsd ⊢
        linarith
      rw [ite_eq_right hA, ite_eq_left hB]
      linarith
  have hffs := fs_col cond x m
  have hgfs := fs_col cond y l
  have hA1 := fs_cmul (fs_ite (fs_sq hffs) A) (t / 2)
  have hA2 := fs_cmul (fs_sq hgfs) (u / 2)
  have hA3 := fs_cmul (fs_sq hffs) (u / 2)
  have hA4 := fs_cmul (fs_ite (fs_sq hgfs) B) (t / 2)
  have hsum : walkPow cond k x y ≤ t / 2 * tailSum cond s i x m (d / 2) + (u / 2 * ∑ᶠ z, g z ^ 2 +
      (u / 2 * ∑ᶠ z, f z ^ 2 + t / 2 * tailSum cond (-s) i y l (d / 2))) := by
    rw [hkernel]
    refine (finsum_le_finsum (HasFiniteSupport.mul_right f hgfs) (fs_add hA1 (fs_add hA2 (fs_add hA3 hA4))) hpt).trans
      (le_of_eq ?_)
    rw [finsum_add_distrib hA1 (fs_add hA2 (fs_add hA3 hA4)), finsum_add_distrib hA2 (fs_add hA3 hA4),
      finsum_add_distrib hA3 hA4, ← mul_finsum, ← mul_finsum, ← mul_finsum, ← mul_finsum]
    rfl
  -- the four bounds
  set E : ℝ := Real.exp (-(d ^ 2 / (4800 * k))) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hexp : ∀ n : ℕ, (n : ℝ) ≤ k → 0 < (n : ℝ) →
      Real.exp (-((d / 2) ^ 2 / (1200 * n))) ≤ E := by
    intro n hn hn0
    rw [hE]
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg d]
  have hT1 : tailSum cond s i x m (d / 2) ≤ 6 * K * (k : ℝ) ^ (-(3 / 2) : ℝ) * E := by
    refine (tail_le hcs hc hdeg hs i m hm1 x (d / 2) (by positivity)).trans ?_
    have := mul_le_mul (rpow_third_le hk hm3) (hexp m hmk hmR) (Real.exp_pos _).le (by positivity)
    calc 12 * Cd * Real.exp 200 * (m : ℝ) ^ (-(3 / 2) : ℝ) * Real.exp (-((d / 2) ^ 2 / (1200 * m)))
        = K * ((m : ℝ) ^ (-(3 / 2) : ℝ) * Real.exp (-((d / 2) ^ 2 / (1200 * m)))) := by rw [hK]; ring
      _ ≤ K * (6 * (k : ℝ) ^ (-(3 / 2) : ℝ) * E) := mul_le_mul_of_nonneg_left this hK0
      _ = 6 * K * (k : ℝ) ^ (-(3 / 2) : ℝ) * E := by ring
  have hT2 : tailSum cond (-s) i y l (d / 2) ≤ 6 * K * (k : ℝ) ^ (-(3 / 2) : ℝ) * E := by
    refine (tail_le hcs hc hdeg hs' i l hl1 y (d / 2) (by positivity)).trans ?_
    have := mul_le_mul (rpow_third_le hk hl3) (hexp l hlk hlR) (Real.exp_pos _).le (by positivity)
    calc 12 * Cd * Real.exp 200 * (l : ℝ) ^ (-(3 / 2) : ℝ) * Real.exp (-((d / 2) ^ 2 / (1200 * l)))
        = K * ((l : ℝ) ^ (-(3 / 2) : ℝ) * Real.exp (-((d / 2) ^ 2 / (1200 * l)))) := by rw [hK]; ring
      _ ≤ K * (6 * (k : ℝ) ^ (-(3 / 2) : ℝ) * E) := mul_le_mul_of_nonneg_left this hK0
      _ = 6 * K * (k : ℝ) ^ (-(3 / 2) : ℝ) * E := by ring
  have hF : ∑ᶠ z, f z ^ 2 ≤ 6 * Cd * (k : ℝ) ^ (-(3 / 2) : ℝ) := by
    refine (sq_col_le hcs hc hdeg x hm1).trans ?_
    rw [← hCd, mul_assoc]
    exact mul_le_mul_of_nonneg_left (rpow_third_le hk hm3) hCd0 |>.trans_eq (by ring)
  have hG : ∑ᶠ z, g z ^ 2 ≤ 6 * Cd * (k : ℝ) ^ (-(3 / 2) : ℝ) := by
    refine (sq_col_le hcs hc hdeg y hl1).trans ?_
    rw [← hCd, mul_assoc]
    exact mul_le_mul_of_nonneg_left (rpow_third_le hk hl3) hCd0 |>.trans_eq (by ring)
  have htE : t * E = u := by
    rw [ht, hE, hu, ← Real.exp_add]
    congr 1
    field_simp
    ring
  clear_value Cd K E t u f g
  calc walkPow cond k x y
      ≤ t / 2 * (6 * K * (k : ℝ) ^ (-(3 / 2) : ℝ) * E) + (u / 2 * (6 * Cd * (k : ℝ) ^ (-(3 / 2) : ℝ)) +
          (u / 2 * (6 * Cd * (k : ℝ) ^ (-(3 / 2) : ℝ)) + t / 2 * (6 * K * (k : ℝ) ^ (-(3 / 2) : ℝ) * E))) := by
        have := mul_le_mul_of_nonneg_left hT1 (by positivity : (0 : ℝ) ≤ t / 2)
        have := mul_le_mul_of_nonneg_left hT2 (by positivity : (0 : ℝ) ≤ t / 2)
        have := mul_le_mul_of_nonneg_left hF (by positivity : (0 : ℝ) ≤ u / 2)
        have := mul_le_mul_of_nonneg_left hG (by positivity : (0 : ℝ) ≤ u / 2)
        linarith
    _ = (6 * K + 6 * Cd) * (k : ℝ) ^ (-(3 / 2) : ℝ) * u := by
        have e : t / 2 * (6 * K * (k : ℝ) ^ (-(3 / 2) : ℝ) * E) =
            3 * K * (k : ℝ) ^ (-(3 / 2) : ℝ) * (t * E) := by ring
        rw [e, htE]
        ring
    _ ≤ (6 * K + 6 * Cd + 3) * (k : ℝ) ^ (-(3 / 2) : ℝ) * u := by
        have := mul_nonneg hkp hu0.le
        nlinarith

end QD.DelmotteHeatKernel
