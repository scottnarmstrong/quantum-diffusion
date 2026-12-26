module

public import QD.Defs.M8.Setup
public import QD.Lib.M8Path

/-!
# Step 4 of Lemma 13.9: the deterministic mesh

"Use (13.24) on a deterministic mesh of spacing at most `ℓ_in^{-10C_vol-300}`, including both sides of each correction and
the endpoints of the range."

* `corrSuper ℓ ℓin`: a finite set containing every correction time (`mem_corrSuper`);
* `meshSet ℓ ℓin δ`: the points `s₀ + kδ` and the correction times, inside `[s₀, s_fin]`;
* `mesh_prev`: every `t ∈ (s₀, s_fin]` has a mesh point `t_k < t` with `t ≤ t_k + δ` and no correction time in `(t_k, t)`;
* `card_meshSet_le`: `|mesh| ≤ ⌈(s_fin - s₀)/δ⌉ + ⌈ℓ⌉ + 4`.
-/

@[expose] public section

namespace QD.M8Tail

/-- A finite set containing the correction times. -/
noncomputable def corrSuper (ℓ ℓin : ℝ) : Finset ℝ :=
  {M8.startTime ℓin, M8.finTime ℓ} ∪ (Finset.range (⌈ℓ⌉₊ + 1)).image fun i : ℕ => 1 - (2 ^ i * ℓin) ^ (-2 : ℝ)

lemma mem_corrSuper {ℓ ℓin s : ℝ} (hL : 1 ≤ ℓin) (h : M8.IsCorrectionTime ℓ ℓin s) : s ∈ corrSuper ℓ ℓin := by
  rw [corrSuper, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image]
  rcases h with h | ⟨i, -, hi, h⟩ | h
  · exact Or.inl (Or.inl h)
  · refine Or.inr ⟨i, Finset.mem_range.2 ?_, h.symm⟩
    have h1 : (i : ℝ) < 2 ^ i := by exact_mod_cast Nat.lt_two_pow_self
    have h2 : (2 : ℝ) ^ i ≤ 2 ^ i * ℓin := le_mul_of_one_le_right (by positivity) hL
    have h3 : (i : ℝ) < (⌈ℓ⌉₊ : ℝ) := (h1.trans_le h2).trans (hi.trans_le (Nat.le_ceil ℓ))
    exact Nat.lt_succ_of_lt (by exact_mod_cast h3)
  · exact Or.inl (Or.inr h)

lemma card_corrSuper_le (ℓ ℓin : ℝ) : (corrSuper ℓ ℓin).card ≤ ⌈ℓ⌉₊ + 3 := by
  refine (Finset.card_union_le _ _).trans ?_
  have h1 := Finset.card_le_two (a := M8.startTime ℓin) (b := M8.finTime ℓ)
  have h2 := (Finset.card_image_le (s := Finset.range (⌈ℓ⌉₊ + 1))
    (f := fun i : ℕ => 1 - (2 ^ i * ℓin) ^ (-2 : ℝ))).trans (Finset.card_range _).le
  omega

/-- The uniform points `s₀ + kδ`, `k ≤ ⌈(s_fin - s₀)/δ⌉`. -/
noncomputable def meshUniform (ℓ ℓin δ : ℝ) : Finset ℝ :=
  (Finset.range (⌈(M8.finTime ℓ - M8.startTime ℓin) / δ⌉₊ + 1)).image fun k : ℕ => M8.startTime ℓin + k * δ

/-- The mesh of Step 4: the uniform points and the correction times, inside `[s₀, s_fin]`. -/
noncomputable def meshSet (ℓ ℓin δ : ℝ) : Finset ℝ :=
  (meshUniform ℓ ℓin δ ∪ corrSuper ℓ ℓin).filter fun u => M8.startTime ℓin ≤ u ∧ u ≤ M8.finTime ℓ

lemma mem_meshSet_bounds {ℓ ℓin δ u : ℝ} (h : u ∈ meshSet ℓ ℓin δ) :
    M8.startTime ℓin ≤ u ∧ u ≤ M8.finTime ℓ :=
  (Finset.mem_filter.1 h).2

lemma card_meshSet_le (ℓ ℓin δ : ℝ) :
    (meshSet ℓ ℓin δ).card ≤ ⌈(M8.finTime ℓ - M8.startTime ℓin) / δ⌉₊ + ⌈ℓ⌉₊ + 4 := by
  refine (Finset.card_filter_le _ _).trans ((Finset.card_union_le _ _).trans ?_)
  have h1 := (Finset.card_image_le (s := Finset.range (⌈(M8.finTime ℓ - M8.startTime ℓin) / δ⌉₊ + 1))
    (f := fun k : ℕ => M8.startTime ℓin + k * δ)).trans (Finset.card_range _).le
  have h2 := card_corrSuper_le ℓ ℓin
  unfold meshUniform
  omega

/-- **The preceding mesh point**: for `s₀ < t ≤ s_fin` there is a mesh point `t_k < t` with `t ≤ t_k + δ` and no correction
time in `(t_k, t)`. -/
lemma mesh_prev {ℓ ℓin δ t : ℝ} (hL : 1 ≤ ℓin) (hLℓ : ℓin ≤ ℓ) (hδ : 0 < δ) (ht0 : M8.startTime ℓin < t)
    (ht1 : t ≤ M8.finTime ℓ) :
    ∃ tk ∈ meshSet ℓ ℓin δ, tk < t ∧ t ≤ tk + δ ∧ ∀ u, tk < u → u < t → ¬ M8.IsCorrectionTime ℓ ℓin u := by
  set s₀ := M8.startTime ℓin with hs₀
  set A := (meshSet ℓ ℓin δ).filter (· < t) with hA
  -- the uniform point just below `t`
  set c := ⌈(t - s₀) / δ⌉₊ with hc
  have hq : 0 < (t - s₀) / δ := div_pos (by linarith) hδ
  have hc1 : 1 ≤ c := Nat.one_le_iff_ne_zero.2 fun h0 => by
    have := Nat.le_ceil ((t - s₀) / δ)
    rw [← hc, h0, Nat.cast_zero] at this
    linarith
  have hcu : (c : ℝ) < (t - s₀) / δ + 1 := Nat.ceil_lt_add_one hq.le
  have hcl : (t - s₀) / δ ≤ c := Nat.le_ceil _
  have hk : ((c - 1 : ℕ) : ℝ) = (c : ℝ) - 1 := by rw [Nat.cast_sub hc1, Nat.cast_one]
  have hlow : s₀ + ((c - 1 : ℕ) : ℝ) * δ < t := by
    rw [hk]
    have := (lt_div_iff₀ hδ).1 (show (c : ℝ) - 1 < (t - s₀) / δ by linarith)
    linarith
  have hhigh : t ≤ s₀ + ((c - 1 : ℕ) : ℝ) * δ + δ := by
    rw [hk]
    have := (div_le_iff₀ hδ).1 hcl
    nlinarith
  have hmemU : s₀ + ((c - 1 : ℕ) : ℝ) * δ ∈ A := by
    rw [hA, Finset.mem_filter, meshSet, Finset.mem_filter]
    refine ⟨⟨Finset.mem_union_left _ (Finset.mem_image.2 ⟨c - 1, Finset.mem_range.2 ?_, rfl⟩), ?_, by linarith⟩, hlow⟩
    · have : c ≤ ⌈(M8.finTime ℓ - M8.startTime ℓin) / δ⌉₊ :=
        Nat.ceil_mono (div_le_div_of_nonneg_right (by rw [← hs₀]; linarith) hδ.le)
      omega
    · exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hδ.le)
  have hne : A.Nonempty := ⟨_, hmemU⟩
  refine ⟨A.max' hne, (Finset.mem_filter.1 (A.max'_mem hne)).1, (Finset.mem_filter.1 (A.max'_mem hne)).2, ?_, ?_⟩
  · have := A.le_max' _ hmemU
    linarith
  · intro u hu1 hu2 hcorr
    have hu0 : s₀ ≤ u := QD.Lib.M8Path.startTime_le_of_isCorrectionTime hL hLℓ hcorr
    have huA : u ∈ A := by
      rw [hA, Finset.mem_filter, meshSet, Finset.mem_filter]
      exact ⟨⟨Finset.mem_union_right _ (mem_corrSuper hL hcorr), hu0, by linarith⟩, hu2⟩
    have := A.le_max' _ huA
    linarith

end QD.M8Tail
