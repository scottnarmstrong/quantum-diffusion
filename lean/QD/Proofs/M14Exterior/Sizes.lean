module

public import QD.Proofs.M14Exterior.CountUnion
public import QD.Defs.M10.Coupling

/-!
# Lemma 19.6: the sizes of the sets of the assembly

The ball and the shell have at most `(2l+1)³` and `(2l+3)³` sites; a cube centred
within one site of `x₀` contains the sites near `x₀` (`mem_of_near`); the family of candidate sets (nonempty sets of at most
`N` sites within `R` of `x₀`) has at most `(N+1)((2R+1)³+1)^N` members (`card_candidates_le`, "There are at most polynomially
many possible sets in `1 + log J`"); the candidate regions have at most `K(1 + R)` sites (`card_candOf_le`).
-/

@[expose] public section

namespace QD.M14Exterior

open QD.Lib.PathRegion QD.Lib.RegionPaths QD.Lib.L1Shells

/-- A set of sites within `r` of `x₀` in each coordinate has at most `(2r+1)³` sites. -/
lemma card_le_of_near {S : Finset Site} {x₀ : Site} {r : ℕ} (h : ∀ y ∈ S, ∀ i, |y i - x₀ i| ≤ r) :
    S.card ≤ (2 * r + 1) ^ 3 := by
  classical
  have hsub : S ⊆ Finset.Icc (x₀ - fun _ => (r : ℤ)) (x₀ + fun _ => (r : ℤ)) := by
    intro y hy
    rw [Finset.mem_Icc]
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have := abs_le.1 (h y hy i)
      simp only [Pi.sub_apply]
      linarith
    · have := abs_le.1 (h y hy i)
      simp only [Pi.add_apply]
      linarith
  refine (Finset.card_le_card hsub).trans_eq ?_
  have e : ∀ i : Fin 3, (Finset.Icc ((x₀ - fun _ => (r : ℤ) : Site) i) ((x₀ + fun _ => (r : ℤ) : Site) i)).card =
      2 * r + 1 := by
    intro i
    simp only [Pi.sub_apply, Pi.add_apply, Int.card_Icc]
    omega
  rw [Pi.card_Icc, Fin.prod_univ_three, e, e, e]
  ring

lemma card_shellBall_le (x₀ : Site) (l : ℕ) : (shellBall x₀ l).card ≤ (2 * l + 1) ^ 3 :=
  card_le_of_near fun y hy i => (abs_sub_le_norm1 y x₀ i).trans (mem_shellBall.1 hy)

lemma card_shellSet_le (x₀ : Site) (l : ℕ) : (shellSet x₀ (l + 1)).card ≤ (2 * l + 3) ^ 3 := by
  refine (card_le_of_near (r := l + 1) fun y hy i => (abs_sub_le_norm1 y x₀ i).trans ?_).trans_eq (by ring_nf)
  rw [mem_shellSet.1 hy]

lemma shellSet_nonempty (x₀ : Site) (k : ℕ) : (shellSet x₀ k).Nonempty := by
  refine ⟨x₀ + Pi.single 0 (k : ℤ), mem_shellSet.2 ?_⟩
  simp [Site.norm1, Fin.sum_univ_three]

lemma card_orbitalsOf' {σ : Type*} (M : ℕ) (S : Finset σ) : (orbitalsOf M S).card = S.card * M := by
  rw [orbitalsOf, Finset.card_product, Finset.card_univ, Fintype.card_fin]

lemma card_ballSites_le {Λ' : Finset Site} (x₀ : Site) (l : ℕ) : (ballSites Λ' x₀ l).card ≤ (2 * l + 1) ^ 3 := by
  refine le_trans ?_ (card_shellBall_le x₀ l)
  refine Finset.card_le_card_of_injOn Subtype.val (fun x hx => ?_) Subtype.val_injective.injOn
  exact (Finset.mem_filter.1 hx).2

/-- A cube centred within one site of `x₀` contains the sites within `R` of `x₀`, if its side is at least `2R + 3`. -/
lemma mem_of_near {x₀ y : Site} {n R : ℕ} {Λ : Finset Site} (hΛ : IsCubeCenteredNear x₀ n Λ) (hR : 2 * R + 3 ≤ n)
    (hy : ∀ i, |y i - x₀ i| ≤ R) : y ∈ Λ := by
  obtain ⟨a, rfl, ha⟩ := hΛ
  have hn : (2 * R + 3 : ℝ) ≤ n := by exact_mod_cast hR
  have bounds : ∀ i, a i + 1 ≤ y i ∧ y i ≤ a i + n := fun i => by
    obtain ⟨h1, h2⟩ := abs_le.1 (ha i)
    obtain ⟨h3, h4⟩ := abs_le.1 (hy i)
    have h3' : -(R : ℝ) ≤ (y i : ℝ) - x₀ i := by exact_mod_cast h3
    have h4' : (y i : ℝ) - x₀ i ≤ R := by exact_mod_cast h4
    constructor
    · have : (a i : ℝ) + 1 ≤ y i := by linarith
      exact_mod_cast this
    · have : (y i : ℝ) ≤ a i + n := by linarith
      exact_mod_cast this
  exact Finset.mem_Icc.2 ⟨fun i => (bounds i).1, fun i => (bounds i).2⟩

/-- The candidate sets: nonempty sets of at most `N` sites of `Λ'` within `R` of `x₀`. -/
def candidates (Λ' : Finset Site) (x₀ : Site) (N R : ℕ) : Finset (Finset Λ') :=
  ((Λ'.attach.filter fun x => supDist x₀ x.1 ≤ R).powerset).filter fun A => A.card ≤ N

lemma abs_le_of_supDist {x₀ y : Site} {R : ℕ} (h : supDist x₀ y ≤ R) (i : Fin 3) : |y i - x₀ i| ≤ R := by
  have h1 : (x₀ i - y i).natAbs ≤ supDist x₀ y :=
    Finset.le_sup (f := fun i => (x₀ i - y i).natAbs) (Finset.mem_univ i)
  rw [abs_sub_comm, Int.abs_eq_natAbs]
  exact_mod_cast h1.trans h

lemma mem_candidates {Λ' : Finset Site} {x₀ : Site} {N R : ℕ} {A : Finset Λ'} (hN : A.card ≤ N)
    (hR : ∀ x ∈ A, supDist x₀ x.1 ≤ R) : A ∈ candidates Λ' x₀ N R :=
  Finset.mem_filter.2 ⟨Finset.mem_powerset.2 fun x hx => Finset.mem_filter.2 ⟨Finset.mem_attach _ _, hR x hx⟩, hN⟩

lemma near_of_mem_candidates {Λ' : Finset Site} {x₀ : Site} {N R : ℕ} {A : Finset Λ'}
    (hA : A ∈ candidates Λ' x₀ N R) : ∀ a ∈ A, ∀ i, |a.1 i - x₀ i| ≤ R := fun _ ha i =>
  abs_le_of_supDist (Finset.mem_filter.1 (Finset.mem_powerset.1 (Finset.mem_filter.1 hA).1 ha)).2 i

lemma card_le_of_mem_candidates {Λ' : Finset Site} {x₀ : Site} {N R : ℕ} {A : Finset Λ'}
    (hA : A ∈ candidates Λ' x₀ N R) : A.card ≤ N :=
  (Finset.mem_filter.1 hA).2

/-- **The number of candidate sets.** -/
lemma card_candidates_le (Λ' : Finset Site) (x₀ : Site) (N R : ℕ) :
    (candidates Λ' x₀ N R).card ≤ (N + 1) * ((2 * R + 1) ^ 3 + 1) ^ N := by
  classical
  set S := Λ'.attach.filter fun x => supDist x₀ x.1 ≤ R with hS
  have hSc : S.card ≤ (2 * R + 1) ^ 3 := by
    rw [← Finset.card_image_of_injective S Subtype.val_injective]
    refine card_le_of_near (x₀ := x₀) fun y hy i => ?_
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    exact abs_le_of_supDist (Finset.mem_filter.1 hx).2 i
  have hsub : candidates Λ' x₀ N R ⊆ (Finset.range (N + 1)).biUnion fun k => S.powersetCard k := by
    intro A hA
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hA
    exact Finset.mem_biUnion.2 ⟨A.card, Finset.mem_range.2 (by omega),
      Finset.mem_powersetCard.2 ⟨Finset.mem_powerset.1 h1, rfl⟩⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  have hk : ∀ k ∈ Finset.range (N + 1), (S.powersetCard k).card ≤ ((2 * R + 1) ^ 3 + 1) ^ N := by
    intro k hk
    rw [Finset.card_powersetCard]
    refine (Nat.choose_le_pow _ _).trans ?_
    calc S.card ^ k ≤ ((2 * R + 1) ^ 3 + 1) ^ k := Nat.pow_le_pow_left (by omega) k
      _ ≤ ((2 * R + 1) ^ 3 + 1) ^ N :=
        Nat.pow_le_pow_right (by omega) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
  refine (Finset.sum_le_card_nsmul _ _ _ hk).trans_eq ?_
  rw [Finset.card_range, smul_eq_mul]

/-- The constant of the size of the candidate regions. -/
def regionConst (N r₀ : ℕ) : ℕ := (2 * r₀ + 1) ^ 3 * ((N + 1) * (3 * (4 * r₀ + 3)))

/-- **The size of the candidate regions.** -/
lemma card_candOf_le {Λ' : Finset Site} {x₀ : Site} {l Rc r₀ N : ℕ} {A : Finset Λ'} (hN : A.card ≤ N)
    (hA : ∀ a ∈ A, ∀ i, |a.1 i - x₀ i| ≤ Rc) :
    (candOf Λ' x₀ l Rc r₀ A).card ≤ regionConst N r₀ * (1 + Rc) := by
  have hA' : ∀ a ∈ A.image Subtype.val, ∀ i, |a i - x₀ i| ≤ Rc := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
    exact hA b hb
  have h1 : (candOf Λ' x₀ l Rc r₀ A).card ≤ (regionOf x₀ Rc r₀ (A.image Subtype.val)).card :=
    (Finset.card_filter_le _ _).trans (card_regionSites_le _ _ _)
  refine (h1.trans (card_regionOf_le hA')).trans ?_
  have h2 : (A.image Subtype.val).card ≤ N := Finset.card_image_le.trans hN
  rw [regionConst, mul_assoc]
  refine Nat.mul_le_mul_left _ ?_
  rw [sideOf]
  have h3 : (A.image Subtype.val).card + 1 ≤ N + 1 := by omega
  calc 1 + ((A.image Subtype.val).card + 1) * (3 * (2 * (Rc + r₀) + (2 * r₀ + 1) + 1))
      ≤ 1 + (N + 1) * (3 * (2 * (Rc + r₀) + (2 * r₀ + 1) + 1)) := by gcongr
    _ ≤ (N + 1) * (3 * (4 * r₀ + 3)) * (1 + Rc) := by
        nlinarith [Nat.zero_le (N * Rc * r₀), Nat.zero_le (N * Rc), Nat.zero_le (Rc * r₀), Nat.zero_le (N * r₀)]

end QD.M14Exterior
