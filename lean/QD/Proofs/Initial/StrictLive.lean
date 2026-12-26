module

public import QD.Proofs.Initial.StrictPos
public import QD.Proofs.Initial.StrictKernel
public import QD.Proofs.Initial.StrictAux
public import QD.Defs.M2.ItoIntegral

/-!
# Proposition 10.3: the strict bound on `X⁺` along one path

Along one path `u ↦ H_u` with trace field `gp`, at a time `s` up to which `Re X⁺ ≤ C_pos f` holds, with the row bounds of
Lemma 10.11, the forcing identity of Lemma 10.6 from `0`, the reference bounds and the start `G_0 = msc·Id`:
`Re X⁺_s(x,y) < C_pos f_s(x,y)` (Steps 1–2 through `norm_lt_of_steps`).
-/

@[expose] public section

namespace QD.Initial

open QD.Lib.BlockRun MeasureTheory Set
open scoped Matrix ComplexConjugate NNReal

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma toNNReal_mem {s : ℝ≥0} {u : ℝ} (hu : u ∈ Icc 0 (s : ℝ)) : ((u.toNNReal : ℝ≥0) : ℝ) = u ∧ u.toNNReal ≤ s :=
  ⟨Real.coe_toNNReal u hu.1, Real.toNNReal_le_iff_le_coe.2 hu.2⟩

/-- **Steps 1–2 along one path: `Re X⁺_s(x,y) < C_pos f_s(x,y)`.** -/
theorem re_twoRes_lt (S : Matrix Λ Λ ℝ) (hS0 : ∀ w v, 0 ≤ S w v) (hS1 : ∀ w, ∑ v, S w v = 1)
    (hSsym : ∀ w v, S w v = S v w) (hSloc : ∀ w v, S w v ≠ 0 → supDist w.1 v.1 ≤ 1)
    (hMono : QD.M6MonotoneClaim.Stmt) (hProf : QD.M6Profiles.Stmt)
    {Cpr q η Cpos Cref C Cc ε e a : ℝ} {z m : ℂ} (hM : 0 < M) (hm : m ≠ 0)
    (hCpr : 1 ≤ Cpr) (hq : 40 ≤ q) (hη : 0 ≤ η) (hη1 : η ≤ 1) (hCpos : 0 ≤ Cpos) (hCref : 0 ≤ Cref) (hC : 0 ≤ C)
    (hCc : 0 ≤ Cc) (hε : 0 ≤ ε) (ha1 : 1 ≤ a)
    (hPsum : ∀ h : ℝ, 1 / √2 ≤ h → ∀ x, ∑ y ∈ Λ, M6.sqProfile Cpr q h x y ^ 2 ≤ C * h)
    (hPconv : ∀ h : ℝ, 1 / √2 ≤ h → ∀ x y, ∑ u ∈ Λ, M6.sqProfile Cpr q h x u * M6.sqProfile Cpr q h u y ≤
      Cc * min h (h ^ 2 * M6.sqProfile Cpr q h x y))
    (hPfar : ∀ h : ℝ, 1 / √2 ≤ h → ∀ x y, Cpr * q ^ 2 * h ≤ supDist x y →
      ∑ u ∈ Λ, M6.sqProfile Cpr q h x u * M6.sqProfile Cpr q h u y ≤ C * h ^ 2 * M6.sqProfile Cpr q h x y)
    (Hp : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (gp : ℝ≥0 → Λ → ℂ) (s : ℝ≥0) (hs : 0 < 1 - (s : ℝ) + η)
    (hKu : ∀ u ∈ Icc 0 (s : ℝ), IsUnit (walkLambda m (conj m) • (1 : Matrix Λ Λ ℂ) - (u : ℂ) • cplx S))
    (hKb : ∀ u ∈ Icc 0 (s : ℝ), ∀ a b : Λ, ‖walkKernel S u m (conj m) a b‖ ≤ Cref * profAt Cpr q η a.1 b.1 u)
    (hpos : ∀ u : ℝ≥0, u ≤ s → ∀ a b : Λ,
      (twoRes (shiftedResolvent (Hp u) S u z (gp u)) (shiftedResolvent (Hp u) S u z (gp u))ᴴ a b).re ≤
        Cpos * M6.sqProfile Cpr q (heightLength (1 - u) η) a.1 b.1)
    (hrows : ∀ u : ℝ≥0, u ≤ s → ∀ a b : Λ,
      let Z := twoRes (shiftedResolvent (Hp u) S u z (gp u)) (shiftedResolvent (Hp u) S u z (gp u))ᴴ -
        walkKernel S u m (conj m)
      √(∑ w, ‖Z a w‖ ^ 2) + √(∑ w, ‖Z w b‖ ^ 2) ≤ ε * √(heightLength (1 - u) η))
    (x y : Λ)
    (hrepI : IntervalIntegrable (fun u : ℝ =>
      (twoRes (shiftedResolvent (Hp u.toNNReal) S u.toNNReal z (gp u.toNNReal))
        (shiftedResolvent (Hp u.toNNReal) S u.toNNReal z (gp u.toNNReal))ᴴ * cplx S *
       twoRes (shiftedResolvent (Hp u.toNNReal) S u.toNNReal z (gp u.toNNReal))
        (shiftedResolvent (Hp u.toNNReal) S u.toNNReal z (gp u.toNNReal))ᴴ) x y) volume 0 s)
    (hrep : ‖(twoRes (shiftedResolvent (Hp s) S s z (gp s)) (shiftedResolvent (Hp s) S s z (gp s))ᴴ -
        twoRes (shiftedResolvent (Hp 0) S (0 : ℝ≥0) z (gp 0)) (shiftedResolvent (Hp 0) S (0 : ℝ≥0) z (gp 0))ᴴ) x y -
        timeIntegral (fun u => (twoRes (shiftedResolvent (Hp u) S u z (gp u)) (shiftedResolvent (Hp u) S u z (gp u))ᴴ *
          cplx S * twoRes (shiftedResolvent (Hp u) S u z (gp u)) (shiftedResolvent (Hp u) S u z (gp u))ᴴ) x y) 0 s‖ ≤
      e * M6.sqProfile Cpr q (heightLength (1 - s) η) x.1 y.1)
    (hstart : shiftedResolvent (Hp 0) S (0 : ℝ≥0) z (gp 0) = m • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))
    (hfarC : 4 * C * (2 * Real.exp (√2 / Cpr)) * Cpos ^ 2 / q + e < Cpos)
    (hnearC : Cref + (e + (1 + q) ^ q * (4 * ε * ((Cref + Cpos) * √C) * (a + 1) +
      (Cpos + Cref) ^ 2 * (2 * Real.exp (√2 / Cpr)) * Cc * (2 / q * (2 * Cpr * q / a) ^ q))) < Cpos) :
    (twoRes (shiftedResolvent (Hp s) S s z (gp s)) (shiftedResolvent (Hp s) S s z (gp s))ᴴ x y).re <
      Cpos * M6.sqProfile Cpr q (heightLength (1 - s) η) x.1 y.1 := by
  set X : ℝ → Matrix Λ Λ ℂ := fun u => twoRes (shiftedResolvent (Hp u.toNNReal) S u.toNNReal z (gp u.toNNReal))
    (shiftedResolvent (Hp u.toNNReal) S u.toNNReal z (gp u.toNNReal))ᴴ with hXdef
  set K : ℝ → Matrix Λ Λ ℂ := fun u => walkKernel S u m (conj m) with hKdef
  have hs0 : (0 : ℝ) ≤ s := s.2
  have hb : ∀ u ∈ Icc 0 (s : ℝ), 0 < 1 - u + η := fun u hu => by linarith [hu.2]
  have hh : ∀ u ∈ Icc 0 (s : ℝ), 1 / √2 ≤ heightLength (1 - u) η := fun u hu =>
    inv_sqrt_two_le hu.1 hη1 (hb u hu)
  have hXs : X s = twoRes (shiftedResolvent (Hp s) S s z (gp s)) (shiftedResolvent (Hp s) S s z (gp s))ᴴ := by
    simp only [hXdef, Real.toNNReal_coe]
  have hX0e : X 0 = twoRes (shiftedResolvent (Hp 0) S (0 : ℝ≥0) z (gp 0))
      (shiftedResolvent (Hp 0) S (0 : ℝ≥0) z (gp 0))ᴴ := by
    simp only [hXdef, Real.toNNReal_zero]
  -- the entries of `X⁺` along the path
  have hX : ∀ u ∈ Icc 0 (s : ℝ), ∀ a b : Λ, ‖X u a b‖ ≤ Cpos * profAt Cpr q η a.1 b.1 u := by
    intro u hu a b
    obtain ⟨e1, e2⟩ := toNNReal_mem hu
    have := hpos _ e2 a b
    have hh' : heightLength (1 - ((u.toNNReal : ℝ≥0) : ℝ)) η = heightLength (1 - u) η := by rw [e1]
    rw [hh'] at this
    simp only [hXdef, profAt]
    rw [QD.Lib.InitialShared.norm_twoRes_conjTranspose]
    exact this
  have hrowsR : ∀ u ∈ Icc 0 (s : ℝ),
      √(∑ w, ‖(X u - K u) x w‖ ^ 2) + √(∑ w, ‖(X u - K u) w y‖ ^ 2) ≤ ε * √(heightLength (1 - u) η) := by
    intro u hu
    obtain ⟨e1, e2⟩ := toNNReal_mem hu
    have := hrows _ e2 x y
    have hh' : heightLength (1 - ((u.toNNReal : ℝ≥0) : ℝ)) η = heightLength (1 - u) η := by rw [e1]
    have hK' : walkKernel S ((u.toNNReal : ℝ≥0) : ℝ) m (conj m) = walkKernel S u m (conj m) := by rw [e1]
    simp only [hh', hK'] at this
    exact this
  have hrowZ : ∀ u ∈ Icc 0 (s : ℝ), √(∑ w, ‖(X u - K u) x w‖ ^ 2) ≤ ε * √(heightLength (1 - u) η) :=
    fun u hu => le_trans (le_add_of_nonneg_right (Real.sqrt_nonneg _)) (hrowsR u hu)
  have hcolZ : ∀ u ∈ Icc 0 (s : ℝ), √(∑ w, ‖(X u - K u) w y‖ ^ 2) ≤ ε * √(heightLength (1 - u) η) :=
    fun u hu => le_trans (le_add_of_nonneg_left (Real.sqrt_nonneg _)) (hrowsR u hu)
  have hR : 0 ≤ (Cref + Cpos) * √C := by positivity
  have hrowK : ∀ u ∈ Icc 0 (s : ℝ), √(∑ w, ‖K u x w‖ ^ 2) ≤ (Cref + Cpos) * √C * √(heightLength (1 - u) η) := by
    intro u hu
    have h1 := sqrt_sum_le_of_le (F := fun w => K u x w) (f := fun w => profAt Cpr q η x.1 w.1 u) hCref
      hC (fun w => hKb u hu x w) (by
        have := (sum_sq_profile_le_of hPsum (hh u hu)).1 x
        exact this)
    calc _ ≤ Cref * √C * √(heightLength (1 - u) η) := h1
      _ ≤ (Cref + Cpos) * √C * √(heightLength (1 - u) η) := by gcongr; linarith
  have hcolX : ∀ u ∈ Icc 0 (s : ℝ), √(∑ w, ‖X u w y‖ ^ 2) ≤ (Cref + Cpos) * √C * √(heightLength (1 - u) η) := by
    intro u hu
    have h1 := sqrt_sum_le_of_le (F := fun w => X u w y) (f := fun w => profAt Cpr q η w.1 y.1 u) hCpos
      hC (fun w => hX u hu w y) ((sum_sq_profile_le_of hPsum (hh u hu)).2 y)
    calc _ ≤ Cpos * √C * √(heightLength (1 - u) η) := h1
      _ ≤ (Cref + Cpos) * √C * √(heightLength (1 - u) η) := by gcongr; linarith
  have hshift : ∀ u ∈ Icc 0 (s : ℝ), ∀ w v b : Λ, supDist w.1 v.1 ≤ 1 →
      profAt Cpr q η v.1 b.1 u ≤ 2 * Real.exp (√2 / Cpr) * profAt Cpr q η w.1 b.1 u :=
    fun u hu w v b hwv => profAt_shift hMono hCpr (by linarith) hu.1 hη1 (hb u hu) w v b hwv
  have hconv : ∀ u ∈ Icc 0 (s : ℝ), ∑ w : Λ, profAt Cpr q η x.1 w.1 u * profAt Cpr q η w.1 y.1 u ≤
      Cc * heightLength (1 - u) η ^ 2 * profAt Cpr q η x.1 y.1 u := by
    intro u hu
    rw [sum_profAt_eq, mul_assoc]
    exact (hPconv _ (hh u hu) x.1 y.1).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hCc)
  have hconvFar : ∀ u ∈ Icc 0 (s : ℝ), M6.IsFarTime Cpr q η x.1 y.1 u →
      ∑ w : Λ, profAt Cpr q η x.1 w.1 u * profAt Cpr q η w.1 y.1 u ≤
        C * heightLength (1 - u) η ^ 2 * profAt Cpr q η x.1 y.1 u := by
    intro u hu hfar
    rw [sum_profAt_eq]
    exact hPfar _ (hh u hu) x.1 y.1 hfar
  obtain ⟨hKint, hKforce⟩ := walkKernel_forcing hs0 hKu x y
  have hX0 : X 0 x y = K 0 x y := by
    rw [hX0e, hstart, twoRes_smul_one hM]
    exact (walkKernel_zero S hm x y).symm
  have hX0off : x ≠ y → X 0 x y = 0 := fun hxy => by
    rw [hX0e, hstart, twoRes_smul_one hM, ite_eq_right_iff.2 (fun h => absurd h hxy)]
  have hforce : ‖(X s - X 0) x y - ∫ u in (0 : ℝ)..s, (X u * cplx S * X u) x y‖ ≤ e * profAt Cpr q η x.1 y.1 s := by
    rw [hXs, hX0e]
    exact hrep
  have hlt := norm_lt_of_steps hProf S hS0 hS1 hSsym hSloc hCpr hq hη hη1 hs0 hs hCpos hCref
    (by positivity : (0 : ℝ) ≤ 2 * Real.exp (√2 / Cpr)) hC hCc hε hR ha1 X K x y hX hKb hshift hconvFar hconv
    hrowZ hcolZ hrowK hcolX hrepI hKint hforce hKforce hX0 hX0off hfarC hnearC
  rw [hXs, QD.Lib.InitialShared.norm_twoRes_conjTranspose] at hlt
  exact hlt

end QD.Initial
