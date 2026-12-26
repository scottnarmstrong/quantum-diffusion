module

public import QD.Proofs.Schatten.Mart
public import QD.Lib.Box

/-!
# The enlargement of a box and its 27 covering boxes (Step 2)

Step 2 of the proof of Lemma 8.18: a box `Λ'` of side `d` in the cube `Λ` of side `n ≥ d` is surrounded by
27 boxes of side `d` in `Λ` (the box and its neighbours, pushed into `Λ`), whose union `𝒜` contains every site of `Λ` within
`ℓ^∞` distance `d` of `Λ'`; and `‖Φ P_𝒜‖_{2q}² ≤ ∑_e ‖Φ P_{Λ_e}‖_{2q}²`.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace QD.Schatten

open QD.Lib (orbProjSet_conjTranspose)

open QD.Lib.SchattenNorm QD.Lib.SchattenSum

/-- The start of the covering interval `e ∈ {0, 1, 2}` in one coordinate: the interval `[lo - d, lo)`, `[lo, lo + d)`,
`[lo + d, lo + 2d)` pushed into `[a + 1, a + n]`. -/
def cstart (a lo : ℤ) (n d : ℕ) (e : Fin 3) : ℤ :=
  if e = 0 then max (lo - d) (a + 1) else if e = 1 then lo else min (lo + d) (a + n - d + 1)

/-- The covering box with index `e`. -/
def cbox (a lo : Fin 3 → ℤ) (n d : ℕ) (e : Fin 3 → Fin 3) : Finset (Fin 3 → ℤ) :=
  box (fun i => cstart (a i) (lo i) n d (e i)) (fun i => cstart (a i) (lo i) n d (e i) + d - 1)

/-- The union of the covering boxes. -/
def cunion (a lo : Fin 3 → ℤ) (n d : ℕ) : Finset (Fin 3 → ℤ) :=
  Finset.univ.biUnion (cbox a lo n d)

lemma cstart_bounds {a lo : ℤ} {n d : ℕ} (hd : d ≤ n) (hlo1 : a + 1 ≤ lo) (hlo2 : lo + d - 1 ≤ a + n) (e : Fin 3) :
    a + 1 ≤ cstart a lo n d e ∧ cstart a lo n d e + d - 1 ≤ a + n := by
  unfold cstart
  split_ifs <;> constructor <;> omega

lemma cbox_subset {a lo : Fin 3 → ℤ} {n d : ℕ} (hd : d ≤ n) (hlo1 : ∀ i, a i + 1 ≤ lo i)
    (hlo2 : ∀ i, lo i + d - 1 ≤ a i + n) (e : Fin 3 → Fin 3) : cbox a lo n d e ⊆ cube a n := by
  intro y hy
  rw [cbox, QD.Lib.Box.mem_box_iff] at hy
  rw [cube, QD.Lib.Box.mem_box_iff]
  intro i
  have := cstart_bounds hd (hlo1 i) (hlo2 i) (e i)
  have := hy i
  constructor <;> omega

/-- A site of `Λ` outside the union of the covering boxes is at distance more than `d` from `Λ'`. -/
lemma lt_supDist_of_not_mem_cunion {a lo : Fin 3 → ℤ} {n d : ℕ} (x y : Fin 3 → ℤ)
    (hx : ∀ i, lo i ≤ x i ∧ x i ≤ lo i + d - 1) (hy : y ∈ cube a n) (hyA : y ∉ cunion a lo n d) :
    d < supDist x y := by
  rw [cube, QD.Lib.Box.mem_box_iff] at hy
  have hcoord : ∃ i, ∀ e : Fin 3, ¬ (cstart (a i) (lo i) n d e ≤ y i ∧ y i ≤ cstart (a i) (lo i) n d e + d - 1) := by
    by_contra hcon
    push Not at hcon
    choose e he using hcon
    exact hyA (Finset.mem_biUnion.2 ⟨e, Finset.mem_univ _, by
      rw [cbox, QD.Lib.Box.mem_box_iff]
      exact fun i => he i⟩)
  obtain ⟨i, hi⟩ := hcoord
  have h0 := hi 0
  have h1 := hi 1
  have h2 := hi 2
  have c0 : cstart (a i) (lo i) n d 0 = max (lo i - d) (a i + 1) := by simp [cstart]
  have c1 : cstart (a i) (lo i) n d 1 = lo i := by simp [cstart]
  have c2 : cstart (a i) (lo i) n d 2 = min (lo i + d) (a i + n - d + 1) := by simp [cstart]
  rw [c0] at h0
  rw [c1] at h1
  rw [c2] at h2
  have m1 := le_max_left (lo i - d) (a i + 1)
  have m2 := le_max_right (lo i - d) (a i + 1)
  have m3 := max_choice (lo i - d) (a i + 1)
  have n1 := min_le_left (lo i + d) (a i + n - d + 1)
  have n2 := min_le_right (lo i + d) (a i + n - d + 1)
  have n3 := min_choice (lo i + d) (a i + n - d + 1)
  generalize max (lo i - d) (a i + 1) = mx at h0 m1 m2 m3
  generalize min (lo i + d) (a i + n - d + 1) = mn at h2 n1 n2 n3
  have hyi := hy i
  have hxi := hx i
  have key : (d : ℤ) < |x i - y i| := by
    rw [lt_abs]
    by_cases hlt : y i < lo i
    · left
      by_contra hc
      apply h0
      constructor <;> omega
    · right
      by_contra hc
      by_cases hle : y i ≤ lo i + d - 1
      · exact h1 ⟨by omega, hle⟩
      · apply h2
        constructor <;> omega
  have hsd : (x i - y i).natAbs ≤ supDist x y :=
    Finset.le_sup (f := fun j => (x j - y j).natAbs) (Finset.mem_univ i)
  have : (d : ℤ) < ((x i - y i).natAbs : ℤ) := by rwa [Int.natCast_natAbs]
  omega

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma orbProjSet_mul_self (Q : Finset (Fin 3 → ℤ)) :
    (orbProjSet M Q : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) * orbProjSet M Q = orbProjSet M Q := by
  rw [orbProjSet, diagonal_mul_diagonal]
  congr 1
  funext p
  split_ifs <;> simp

/-- **The covering bound**: `‖Φ P_𝒜‖_{2q}² ≤ ∑_e ‖Φ P_{Q_e}‖_{2q}²` when `𝒜` is the union of the `Q_e`. -/
lemma schattenNorm_mul_orbProjSet_biUnion_sq (hSI : QD.SchattenInequalities.Stmt) {q : ℝ} (hq : 1 ≤ q)
    {E : Type} [Fintype E] (Q : E → Finset (Fin 3 → ℤ)) (Φ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    schattenNorm (2 * q) (Φ * orbProjSet M (Finset.univ.biUnion Q)) ^ 2 ≤
      ∑ e, schattenNorm (2 * q) (Φ * orbProjSet M (Q e)) ^ 2 := by
  have hq0 : 0 < q := by linarith
  have hsq : ∀ P : Finset (Fin 3 → ℤ), schattenNorm (2 * q) (Φ * orbProjSet M P) ^ 2 =
      schattenNorm q (Φ * orbProjSet M P * Φᴴ) := by
    intro P
    rw [← schattenNorm_mul_conjTranspose hq0, conjTranspose_mul, orbProjSet_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (orbProjSet M P), orbProjSet_mul_self, Matrix.mul_assoc]
  simp only [hsq]
  have hpsd : ∀ P : Finset (Fin 3 → ℤ), (Φ * orbProjSet M P * Φᴴ).PosSemidef := by
    intro P
    have := posSemidef_self_mul_conjTranspose (Φ * orbProjSet M P)
    rwa [conjTranspose_mul, orbProjSet_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc (orbProjSet M P),
      orbProjSet_mul_self, ← Matrix.mul_assoc] at this
  have hdiag : (∑ e, (orbProjSet M (Q e) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) -
      orbProjSet M (Finset.univ.biUnion Q)).PosSemidef := by
    have hsum : ∀ (d : E → Λ × Fin M → ℂ), ∑ e, diagonal (d e) = diagonal (∑ e, d e) := by
      intro d
      ext i j
      rw [Matrix.sum_apply]
      by_cases h : i = j
      · subst h
        simp [diagonal_apply_eq, Finset.sum_apply]
      · simp [diagonal_apply_ne _ h]
    simp only [orbProjSet]
    rw [hsum, diagonal_sub]
    refine PosSemidef.diagonal fun p => ?_
    change (0 : ℂ) ≤ (∑ e, fun p : Λ × Fin M => if p.1.1 ∈ Q e then (1 : ℂ) else 0) p -
      if p.1.1 ∈ Finset.univ.biUnion Q then 1 else 0
    classical
    rw [Finset.sum_apply]
    by_cases hmem : p.1.1 ∈ Finset.univ.biUnion Q
    · obtain ⟨e, -, he⟩ := Finset.mem_biUnion.1 hmem
      simp only [hmem, ite_true]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e)]
      simp only [he, ite_true, add_sub_cancel_left]
      have : ∀ e', (0 : ℂ) ≤ if p.1.1 ∈ Q e' then 1 else 0 := fun e' => by split_ifs <;> simp
      exact Finset.sum_nonneg fun e' _ => this e'
    · simp only [hmem, ite_false, sub_zero]
      have : ∀ e', (0 : ℂ) ≤ if p.1.1 ∈ Q e' then 1 else 0 := fun e' => by split_ifs <;> simp
      exact Finset.sum_nonneg fun e' _ => this e'
  have hmono := schattenNorm_le_of_posSemidef_sub hq0 (hpsd (Finset.univ.biUnion Q))
    (B := ∑ e, Φ * orbProjSet M (Q e) * Φᴴ) (by
      have := hdiag.mul_mul_conjTranspose_same Φ
      convert this using 1
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sum, Matrix.sum_mul])
  exact hmono.trans (schattenNorm_sum_le hSI hq _ _)

end QD.Schatten
