module

public import QD.Proofs.Initial.NearEntry
public import QD.Lib.MomentDuhamel

/-!
# Proposition 10.3, Steps 1–2 combined: the strict bound on `X⁺`

At a time `s` and a pair `(x, y)`: in the near interval Step 1 (`near_entry_le`) and the reference bound give
`|X_s(x,y)| ≤ (C_ref + small) f_s(x,y)`; in the far interval Step 2 (`far_entry_le`) gives
`|X_s(x,y)| ≤ (4CκC_pos²/q + e) f_s(x,y)`. With the constants chosen so that both factors are below `C_pos`, the bound is strict.
-/

@[expose] public section

namespace QD.Initial

open QD.Lib.BlockRun MeasureTheory Set
open scoped Matrix

variable {Λ : Finset (Fin 3 → ℤ)}

/-- The far condition at `s` holds at every earlier time (the length increases with the time). -/
lemma isFarTime_of_le {Cpr q η u s : ℝ} (hCq : 0 ≤ Cpr * q ^ 2) (hus : u ≤ s) (hs : 0 < 1 - s + η)
    {x y : Fin 3 → ℤ} (hfar : M6.IsFarTime Cpr q η x y s) : M6.IsFarTime Cpr q η x y u :=
  le_trans (mul_le_mul_of_nonneg_left (QD.Lib.Moment.heightLength_mono hus hs) hCq) hfar

/-- **Steps 1–2 (proof of Proposition 10.3): the strict bound on `X⁺`.** -/
lemma norm_lt_of_steps (hProf : QD.M6Profiles.Stmt) (S : Matrix Λ Λ ℝ) (hS0 : ∀ w v, 0 ≤ S w v)
    (hS1 : ∀ w, ∑ v, S w v = 1) (hSsym : ∀ w v, S w v = S v w) (hSloc : ∀ w v, S w v ≠ 0 → supDist w.1 v.1 ≤ 1)
    {Cpr q η s Cpos Cref κ C Cc ε R e a : ℝ} (hCpr : 1 ≤ Cpr) (hq : 40 ≤ q) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hs0 : 0 ≤ s) (hs : 0 < 1 - s + η) (hCpos : 0 ≤ Cpos) (hCref : 0 ≤ Cref) (hκ : 0 ≤ κ) (hC : 0 ≤ C)
    (hCc : 0 ≤ Cc) (hε : 0 ≤ ε) (hR : 0 ≤ R) (ha1 : 1 ≤ a)
    (X K : ℝ → Matrix Λ Λ ℂ) (x y : Λ)
    (hX : ∀ u ∈ Icc 0 s, ∀ a b : Λ, ‖X u a b‖ ≤ Cpos * profAt Cpr q η a.1 b.1 u)
    (hK : ∀ u ∈ Icc 0 s, ∀ a b : Λ, ‖K u a b‖ ≤ Cref * profAt Cpr q η a.1 b.1 u)
    (hshift : ∀ u ∈ Icc 0 s, ∀ w v b : Λ, supDist w.1 v.1 ≤ 1 →
      profAt Cpr q η v.1 b.1 u ≤ κ * profAt Cpr q η w.1 b.1 u)
    (hconvFar : ∀ u ∈ Icc 0 s, M6.IsFarTime Cpr q η x.1 y.1 u →
      ∑ w : Λ, profAt Cpr q η x.1 w.1 u * profAt Cpr q η w.1 y.1 u ≤
        C * heightLength (1 - u) η ^ 2 * profAt Cpr q η x.1 y.1 u)
    (hconv : ∀ u ∈ Icc 0 s, ∑ w : Λ, profAt Cpr q η x.1 w.1 u * profAt Cpr q η w.1 y.1 u ≤
      Cc * heightLength (1 - u) η ^ 2 * profAt Cpr q η x.1 y.1 u)
    (hrowZ : ∀ u ∈ Icc 0 s, √(∑ w, ‖(X u - K u) x w‖ ^ 2) ≤ ε * √(heightLength (1 - u) η))
    (hcolZ : ∀ u ∈ Icc 0 s, √(∑ w, ‖(X u - K u) w y‖ ^ 2) ≤ ε * √(heightLength (1 - u) η))
    (hrowK : ∀ u ∈ Icc 0 s, √(∑ w, ‖K u x w‖ ^ 2) ≤ R * √(heightLength (1 - u) η))
    (hcolX : ∀ u ∈ Icc 0 s, √(∑ w, ‖X u w y‖ ^ 2) ≤ R * √(heightLength (1 - u) η))
    (hXint : IntervalIntegrable (fun u => (X u * cplx S * X u) x y) volume 0 s)
    (hKint : IntervalIntegrable (fun u => (K u * cplx S * K u) x y) volume 0 s)
    (hforce : ‖(X s - X 0) x y - ∫ u in (0 : ℝ)..s, (X u * cplx S * X u) x y‖ ≤ e * profAt Cpr q η x.1 y.1 s)
    (hKforce : (K s - K 0) x y = ∫ u in (0 : ℝ)..s, (K u * cplx S * K u) x y)
    (hX0 : X 0 x y = K 0 x y) (hX0off : x ≠ y → X 0 x y = 0)
    (hfarC : 4 * C * κ * Cpos ^ 2 / q + e < Cpos)
    (hnearC : Cref + (e + (1 + q) ^ q * (4 * ε * R * (a + 1) +
      (Cpos + Cref) ^ 2 * κ * Cc * (2 / q * (2 * Cpr * q / a) ^ q))) < Cpos) :
    ‖X s x y‖ < Cpos * profAt Cpr q η x.1 y.1 s := by
  have hq0 : 0 < q := by linarith
  have hf : 0 < profAt Cpr q η x.1 y.1 s := by
    have hh := heightLength_pos' hs
    unfold profAt M6.sqProfile
    have h2 : 0 < 1 + (supDist x.1 y.1 : ℝ) / (Cpr * q * heightLength (1 - s) η) := by positivity
    exact mul_pos (inv_pos.2 (by positivity)) (Real.rpow_pos_of_pos h2 _)
  by_cases hfar : M6.IsFarTime Cpr q η x.1 y.1 s
  · have hCq : 0 ≤ Cpr * q ^ 2 := by positivity
    have hxy : x ≠ y := by
      rintro rfl
      have h0 : (supDist x.1 x.1 : ℝ) = 0 := by simp [supDist]
      have := heightLength_pos' hs
      unfold M6.IsFarTime at hfar
      rw [h0] at hfar
      have : 0 < Cpr * q ^ 2 * heightLength (1 - s) η := by positivity
      linarith
    have hb := far_entry_le hProf S hS0 hS1 hSloc hCpr hq hη hs0 hs hCpos hκ hC X x y hX hshift
      (fun u hu => hconvFar u hu (isFarTime_of_le hCq hu.2 hs hfar)) hforce (hX0off hxy) hfar
    calc ‖X s x y‖ ≤ (4 * C * κ * Cpos ^ 2 / q + e) * profAt Cpr q η x.1 y.1 s := hb
      _ < Cpos * profAt Cpr q η x.1 y.1 s := mul_lt_mul_of_pos_right hfarC hf
  · have hnear : (supDist x.1 y.1 : ℝ) < Cpr * q ^ 2 * heightLength (1 - s) η := by
      unfold M6.IsFarTime at hfar
      push Not at hfar
      exact hfar
    have hb := near_entry_le S hS0 hS1 hSsym hSloc (by linarith) (by linarith) hη1 hs0 hs hCpos hCref hκ hCc hε hR
      ha1 X K x y hX hK hshift hconv hrowZ hcolZ hrowK hcolX hXint hKint hforce hKforce hX0 hnear
    have hKs := hK s ⟨hs0, le_rfl⟩ x y
    have e1 : X s x y = K s x y + (X s - K s) x y := by simp
    calc ‖X s x y‖ ≤ ‖K s x y‖ + ‖(X s - K s) x y‖ := by rw [e1]; exact norm_add_le _ _
      _ ≤ Cref * profAt Cpr q η x.1 y.1 s + (e + (1 + q) ^ q * (4 * ε * R * (a + 1) +
          (Cpos + Cref) ^ 2 * κ * Cc * (2 / q * (2 * Cpr * q / a) ^ q))) * profAt Cpr q η x.1 y.1 s :=
        add_le_add hKs hb
      _ = (Cref + (e + (1 + q) ^ q * (4 * ε * R * (a + 1) +
          (Cpos + Cref) ^ 2 * κ * Cc * (2 / q * (2 * Cpr * q / a) ^ q)))) * profAt Cpr q η x.1 y.1 s := by ring
      _ < Cpos * profAt Cpr q η x.1 y.1 s := mul_lt_mul_of_pos_right hnearC hf

end QD.Initial
