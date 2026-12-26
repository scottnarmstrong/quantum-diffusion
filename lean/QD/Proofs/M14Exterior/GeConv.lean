module

public import QD.Proofs.M14Exterior.Glue
public import QD.Proofs.M14Exterior.EntryNorm
public import QD.Defs.M14.Shells

/-!
# Lemma 19.6: the matrix `G^e` of the statement

§19.2. The statement writes `G^e` as a matrix on `Site × Fin M` whose entries on the orbitals off
the ball `𝓑` are those of the deleted resolvent (`geOf`, `geOf_apply`). Its compressions to sets `S` of sites off the ball
are relabellings of compressions of the resolvent of the matrix `decouple 𝓑 H` (`eigCountAtLeast_ge`, `matOpNorm_ge_le`).
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace QD.M14Exterior

variable {M : ℕ} {Λ' : Finset Site}

/-- The matrix of the statement built from a matrix `R` on the orbitals off `𝓑`. -/
noncomputable def geOf (𝓑 : Finset (Λ' × Fin M)) (R : Matrix (𝓑ᶜ : Finset (Λ' × Fin M)) (𝓑ᶜ : Finset (Λ' × Fin M)) ℂ) :
    Mat M := fun a b => ∑ a' : (𝓑ᶜ : Finset (Λ' × Fin M)), ∑ b' : (𝓑ᶜ : Finset (Λ' × Fin M)),
  if a'.1.1.1 = a.1 ∧ a'.1.2 = a.2 ∧ b'.1.1.1 = b.1 ∧ b'.1.2 = b.2 then R a' b' else 0

lemma geOf_apply (𝓑 : Finset (Λ' × Fin M)) (R : Matrix (𝓑ᶜ : Finset (Λ' × Fin M)) (𝓑ᶜ : Finset (Λ' × Fin M)) ℂ)
    (a b : (𝓑ᶜ : Finset (Λ' × Fin M))) : geOf 𝓑 R (a.1.1.1, a.1.2) (b.1.1.1, b.1.2) = R a b := by
  have key : ∀ a' a : (𝓑ᶜ : Finset (Λ' × Fin M)), a'.1.1.1 = a.1.1.1 → a'.1.2 = a.1.2 → a' = a := by
    intro a' a h1 h2
    exact Subtype.ext (Prod.ext (Subtype.ext h1) h2)
  unfold geOf
  rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
  · simp
  · intro b' _ hb
    exact ite_eq_right_iff.2 fun h => absurd (key b' b h.2.2.1 h.2.2.2) hb
  · simp
  · intro a' _ ha
    refine Finset.sum_eq_zero fun b' _ => ?_
    exact ite_eq_right_iff.2 fun h => absurd (key a' a h.1 h.2.1) ha
  · simp

/-- The orbitals of the sites `S`, as orbitals of `Λ'`. -/
def orbEmb (S : Finset Site) (hS : ∀ x ∈ S, x ∈ Λ') : S × Fin M ↪ Λ' × Fin M where
  toFun a := (⟨a.1.1, hS _ a.1.2⟩, a.2)
  inj' a b h := by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have h3 : (a.1 : Site) = b.1 := by simpa using h1
    exact Prod.ext (Subtype.ext h3) h2

lemma mem_map_orbEmb {S : Finset Site} (hS : ∀ x ∈ S, x ∈ Λ') (p : Λ' × Fin M) :
    p ∈ (Finset.univ : Finset (S × Fin M)).map (orbEmb S hS) ↔ p.1.1 ∈ S := by
  constructor
  · intro h
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 h
    exact a.1.2
  · intro h
    exact Finset.mem_map.2 ⟨(⟨p.1.1, h⟩, p.2), Finset.mem_univ _, rfl⟩

lemma matCompress_eq {Ge : Mat M} {A : Matrix (Λ' × Fin M) (Λ' × Fin M) ℂ} {S : Finset Site} (hS : ∀ x ∈ S, x ∈ Λ')
    (hGe : ∀ a b : S × Fin M, Ge (a.1.1, a.2) (b.1.1, b.2) = A (orbEmb S hS a) (orbEmb S hS b)) :
    matCompress Ge S S = A.submatrix (orbEmb S hS) (orbEmb S hS) := by
  ext a b
  exact hGe a b

/-- **Counts of the compressions of `G^e`.** -/
lemma eigCountAtLeast_ge {Ge : Mat M} {A : Matrix (Λ' × Fin M) (Λ' × Fin M) ℂ} {S : Finset Site}
    (hS : ∀ x ∈ S, x ∈ Λ')
    (hGe : ∀ a b : S × Fin M, Ge (a.1.1, a.2) (b.1.1, b.2) = A (orbEmb S hS a) (orbEmb S hS b)) (t : ℝ) :
    eigCountAtLeast (matImPart (matCompress Ge S S)) t =
      eigCountAtLeast (compress (matImPart A) ((Finset.univ : Finset (S × Fin M)).map (orbEmb S hS))) t := by
  rw [matCompress_eq hS hGe, matImPart_submatrix]
  have hB : ((matImPart A).submatrix (orbEmb S hS) (orbEmb S hS)).IsHermitian :=
    (QD.Lib.ImaginaryTools.isHermitian_matImPart A).submatrix _
  rw [← eigCountAtLeast_compress_map (QD.Lib.ImaginaryTools.isHermitian_matImPart A) (orbEmb S hS)
    ((matImPart A).submatrix (orbEmb S hS) (orbEmb S hS)) (fun _ _ => rfl) Finset.univ t]
  exact (eigCountAtLeast_submatrix_equiv hB (Equiv.subtypeUnivEquiv Finset.mem_univ) t).symm

/-- **The norm of a compression of `G^e`.** -/
lemma matOpNorm_ge_le {Ge : Mat M} {A : Matrix (Λ' × Fin M) (Λ' × Fin M) ℂ} {S : Finset Site} (hS : ∀ x ∈ S, x ∈ Λ')
    (hGe : ∀ a b : S × Fin M, Ge (a.1.1, a.2) (b.1.1, b.2) = A (orbEmb S hS a) (orbEmb S hS b)) {L : ℝ}
    (hL : ∀ a b : S × Fin M, ‖A (orbEmb S hS a) (orbEmb S hS b)‖ ≤ L) :
    matOpNorm (matCompress Ge S S) ≤ ((S.card * M : ℕ) : ℝ) ^ 2 * L := by
  have h := matOpNorm_le_of_entries (matCompress Ge S S) (L := L) fun a b => by
    rw [matCompress_eq hS hGe]
    exact hL a b
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] at h
  exact_mod_cast h

end QD.M14Exterior
