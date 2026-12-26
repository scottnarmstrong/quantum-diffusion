module

public import QD.Proofs.M14Exterior.GeConv
public import QD.Proofs.M14Exterior.Setting
public import QD.Lib.RegionPaths

/-!
# Lemma 19.6: the compressions of `G^e` through the cut matrix

For `G^e = geOf 𝓑 (deletedResolvent H z 𝓑)`, `𝓑` the orbitals of the sites `Bs`, the entries on orbitals off `𝓑` are those of
the resolvent `R̃` of `decouple 𝓑 H` (`ge_entry`). Hence the counts of the compressions of `G^e` to sets `𝒜` of sites of a
region `Ω` off the ball are the counts of `(Im Y)_{II}`, `Y = R̃_{ΩΩ}`, `I` the orbitals of `𝒜` (`count_ge_eq`).
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace QD.M14Exterior

open QD.Lib.RegionPaths

variable {M : ℕ} {Λ' : Finset Site}

lemma ge_entry {H : Matrix (Λ' × Fin M) (Λ' × Fin M) ℂ} (hH : H.IsHermitian) {z : ℂ} (hz : 0 < z.im) (Bs : Finset Λ')
    {S : Finset Site} (hS : ∀ x ∈ S, x ∈ Λ') (hSB : ∀ x (hx : x ∈ S), (⟨x, hS x hx⟩ : Λ') ∉ Bs) (a b : S × Fin M) :
    geOf (orbitalsOf M Bs) (deletedResolvent H z (orbitalsOf M Bs)) (a.1.1, a.2) (b.1.1, b.2) =
      matResolvent (decouple (orbitalsOf M Bs) H) z (orbEmb S hS a) (orbEmb S hS b) := by
  have hn : ∀ c : S × Fin M, orbEmb S hS c ∈ ((orbitalsOf M Bs)ᶜ : Finset (Λ' × Fin M)) := fun c => by
    rw [Finset.mem_compl, mem_orbitalsOf]
    exact hSB c.1.1 c.1.2
  have h := geOf_apply (orbitalsOf M Bs) (deletedResolvent H z (orbitalsOf M Bs)) ⟨_, hn a⟩ ⟨_, hn b⟩
  have h2 := resolvent_decouple (orbitalsOf M Bs) hH hz ⟨_, hn a⟩ ⟨_, hn b⟩
  rw [← h2] at h
  exact h

/-- **The counts of `G^e` on the sites `𝒜` of `Ω`.** -/
lemma count_ge_eq {H : Matrix (Λ' × Fin M) (Λ' × Fin M) ℂ} (hH : H.IsHermitian) {z : ℂ} (hz : 0 < z.im)
    (Bs Ω : Finset Λ') (hΩ : ∀ x ∈ Ω, x ∉ Bs) (𝒜 : Finset Site) (h𝒜 : ∀ a ∈ 𝒜, ∃ x ∈ Ω, x.1 = a) (t : ℝ) :
    eigCountAtLeast (matImPart (matCompress (geOf (orbitalsOf M Bs) (deletedResolvent H z (orbitalsOf M Bs))) 𝒜 𝒜)) t =
      eigCountAtLeast (compress (matImPart (compressedResolvent (decouple (orbitalsOf M Bs) H) z (orbitalsOf M Ω)))
        (presOrbitals Ω 𝒜)) t := by
  classical
  have hS : ∀ x ∈ 𝒜, x ∈ Λ' := fun x hx => by
    obtain ⟨y, -, rfl⟩ := h𝒜 x hx
    exact y.2
  have hSB : ∀ x (hx : x ∈ 𝒜), (⟨x, hS x hx⟩ : Λ') ∉ Bs := fun x hx => by
    obtain ⟨y, hy, e⟩ := h𝒜 x hx
    have : (⟨x, hS x hx⟩ : Λ') = y := Subtype.ext e.symm
    rw [this]
    exact hΩ y hy
  have hRh : (matImPart (matResolvent (decouple (orbitalsOf M Bs) H) z)).IsHermitian :=
    QD.Lib.ImaginaryTools.isHermitian_matImPart _
  have h1 := eigCountAtLeast_ge hS (ge_entry hH hz Bs hS hSB) t
  have e1 : matImPart (compressedResolvent (decouple (orbitalsOf M Bs) H) z (orbitalsOf M Ω)) =
      compress (matImPart (matResolvent (decouple (orbitalsOf M Bs) H) z)) (orbitalsOf M Ω) :=
    matImPart_submatrix _ _
  have h2 := eigCountAtLeast_compress_compress hRh (orbitalsOf M Ω) (presOrbitals Ω 𝒜) t
  have hset : (presOrbitals (M := M) Ω 𝒜).map (Function.Embedding.subtype _) =
      (Finset.univ : Finset (𝒜 × Fin M)).map (orbEmb 𝒜 hS) := by
    ext p
    rw [mem_map_orbEmb, Finset.mem_map]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact mem_presOrbitals.1 hv
    · intro hp
      obtain ⟨y, hy, e⟩ := h𝒜 _ hp
      have hpy : p.1 = y := Subtype.ext e.symm
      exact ⟨⟨p, mem_orbitalsOf.2 (hpy ▸ hy)⟩, mem_presOrbitals.2 hp, rfl⟩
  rw [h1, e1, h2, hset]

end QD.M14Exterior
