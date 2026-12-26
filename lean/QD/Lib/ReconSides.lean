module

public import QD.Lib.ReconBoxes

/-!
# Library: the lengths of the merged intervals of a cube (§16.3)

An interval of the merged partition of a side has at most `3 L` sites, and at least `L` sites if the side has at least `L`.
-/

@[expose] public section

namespace QD.Lib.ReconSides

open QD.Lib.ReconBoxes

lemma interval_le (a t : ℤ) (n L : ℕ) (hL : 0 < L) (m : ℤ) :
    upp a t n L m + 1 - low a t n L m ≤ 3 * L := by
  have hf : t + L * sideFirstIndex a t L ≤ a + 1 ∧ a + 1 < t + L * sideFirstIndex a t L + L :=
    ediv_bounds t L hL (a + 1)
  have hl : t + L * sideLastIndex a t n L ≤ a + n ∧ a + n < t + L * sideLastIndex a t n L + L :=
    ediv_bounds t L hL (a + n)
  have hlo : sideLo a t n L = sideFirstIndex a t L ∨ sideLo a t n L = sideFirstIndex a t L + 1 := by
    unfold sideLo
    split_ifs
    exacts [Or.inr rfl, Or.inl rfl]
  have hhi : sideHi a t n L = sideLastIndex a t n L ∨ sideHi a t n L = sideLastIndex a t n L - 1 := by
    unfold sideHi
    split_ifs
    exacts [Or.inr rfl, Or.inl rfl]
  have h1 : t + L * sideLo a t n L ≤ a + 1 + L := by
    rcases hlo with h | h <;> rw [h]
    · omega
    · rw [mul_add, mul_one]
      omega
  have h2 : a + n + 1 ≤ t + L * sideHi a t n L + 2 * L := by
    rcases hhi with h | h <;> rw [h]
    · omega
    · rw [mul_sub, mul_one]
      omega
  unfold upp low
  split_ifs with ha hb hb
  · rw [← ha] at h2
    rw [← hb] at h1
    omega
  · rw [← ha] at h2
    omega
  · rw [← hb] at h1
    omega
  · omega

lemma interval_ends (a t : ℤ) (n L : ℕ) (hL : 0 < L) (h : sideLo a t n L < sideHi a t n L) :
    a + 1 ≤ t + L * sideLo a t n L ∧ t + L * sideHi a t n L + L ≤ a + n + 1 := by
  have hf : t + L * sideFirstIndex a t L ≤ a + 1 ∧ a + 1 < t + L * sideFirstIndex a t L + L :=
    ediv_bounds t L hL (a + 1)
  have hl : t + L * sideLastIndex a t n L ≤ a + n ∧ a + n < t + L * sideLastIndex a t n L + L :=
    ediv_bounds t L hL (a + n)
  have hlo : sideLo a t n L =
      if t + L * sideFirstIndex a t L < a + 1 ∧ sideFirstIndex a t L < sideLastIndex a t n L then
        sideFirstIndex a t L + 1
      else sideFirstIndex a t L := rfl
  have hhi : sideHi a t n L =
      if a + n < t + L * sideLastIndex a t n L + L - 1 ∧ sideLo a t n L < sideLastIndex a t n L then
        sideLastIndex a t n L - 1
      else sideLastIndex a t n L := rfl
  constructor
  · split_ifs at hlo with h1
    · rw [hlo, mul_add, mul_one]
      omega
    · rw [hlo]
      by_contra h2
      have h3 : ¬sideFirstIndex a t L < sideLastIndex a t n L := fun h4 => h1 ⟨by omega, h4⟩
      split_ifs at hhi with h5 <;> omega
  · split_ifs at hhi with h1
    · rw [hhi, mul_sub, mul_one]
      omega
    · rw [hhi]
      by_contra h2
      have h3 : ¬sideLo a t n L < sideLastIndex a t n L := fun h4 => h1 ⟨by omega, h4⟩
      omega

lemma le_interval (a t : ℤ) (n L : ℕ) (hL : 0 < L) (hn : L ≤ n) {m : ℤ} (hm : sideLo a t n L ≤ m)
    (hm' : m ≤ sideHi a t n L) : (L : ℤ) ≤ upp a t n L m + 1 - low a t n L m := by
  unfold upp low
  rcases (hm.trans hm').lt_or_eq with h | h
  · have he := interval_ends a t n L hL h
    split_ifs with h1 h2 h2
    · omega
    · rw [← h1] at he
      omega
    · rw [← h2] at he
      omega
    · omega
  · rw [ite_eq_left (by omega : m = sideHi a t n L), ite_eq_left (by omega : m = sideLo a t n L)]
    omega

end QD.Lib.ReconSides
