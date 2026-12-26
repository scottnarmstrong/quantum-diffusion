module

public import QD.Proofs.M14Exterior.NormBound
public import QD.Proofs.M14Exterior.Link

/-!
# Lemma 19.6, Step 4 for `G^e`

Outside the event `EntryBad` of `measure_entry_bad_le` for the cut matrix, the counts of
`G^e` on the single sites of the shell `Sh` bound every entry of `G^e` on `Sh` by `L`, hence its norm by `(M|Sh|)² L`
(`norm_step`).
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexOrder ENNReal

namespace QD.M14Exterior

open QD.Lib.RegionPaths

variable {M : ℕ} {Λ' : Finset Site}

/-- The orbitals of the site of `a`. -/
def siteOrb (a : Λ' × Fin M) : Finset (Λ' × Fin M) := orbitalsOf M {a.1}

/-- **Step 4.** -/
theorem norm_step (Bs : Finset Λ') (Sh : Finset Site) (hSh : ∀ x ∈ Sh, x ∈ Λ')
    (hShB : ∀ x (hx : x ∈ Sh), (⟨x, hSh x hx⟩ : Λ') ∉ Bs) {z : ℂ} (hz : 0 < z.im) {τ L : ℝ} {q : ℕ}
    (H : Matrix (Λ' × Fin M) (Λ' × Fin M) ℂ) (hH : H.IsHermitian)
    (hnot : decouple (orbitalsOf M Bs) H ∉
      EntryBad ((Finset.univ : Finset (Sh × Fin M)).map (orbEmb Sh hSh)) siteOrb z τ L q)
    (hcnt : ∀ x ∈ Sh, q ≤ eigCountAtLeast (matImPart (matCompress (geOf (orbitalsOf M Bs)
      (deletedResolvent H z (orbitalsOf M Bs))) {x} {x})) τ) :
    matOpNorm (matCompress (geOf (orbitalsOf M Bs) (deletedResolvent H z (orbitalsOf M Bs))) Sh Sh) ≤
      ((Sh.card * M : ℕ) : ℝ) ^ 2 * L := by
  classical
  refine matOpNorm_ge_le hSh (ge_entry hH hz Bs hSh hShB) fun a b => ?_
  by_contra hcon
  push Not at hcon
  refine hnot ⟨isHermitian_decouple _ hH, fun a' ha' => ?_, _, Finset.mem_map_of_mem _ (Finset.mem_univ a), _,
    Finset.mem_map_of_mem _ (Finset.mem_univ b), hcon⟩
  obtain ⟨c, -, rfl⟩ := Finset.mem_map.1 ha'
  have hx1 : ∀ x ∈ ({c.1.1} : Finset Site), x ∈ Λ' := fun x hx => by
    rw [Finset.mem_singleton.1 hx]
    exact hSh _ c.1.2
  have hx2 : ∀ x (hx : x ∈ ({c.1.1} : Finset Site)), (⟨x, hx1 x hx⟩ : Λ') ∉ Bs := fun x hx => by
    have e : x = c.1.1 := Finset.mem_singleton.1 hx
    subst e
    exact hShB _ c.1.2
  have h := hcnt c.1.1 c.1.2
  rw [eigCountAtLeast_ge hx1 (ge_entry hH hz Bs hx1 hx2) τ] at h
  refine h.trans_eq (congrArg (fun X => eigCountAtLeast (compress _ X) τ) ?_)
  ext p
  rw [mem_map_orbEmb, siteOrb, mem_orbitalsOf, Finset.mem_singleton, Finset.mem_singleton]
  constructor
  · intro hp
    exact Subtype.ext hp
  · intro hp
    rw [hp]
    rfl

end QD.M14Exterior
