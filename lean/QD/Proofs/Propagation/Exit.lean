module

public import QD.Lib.RegularStop

/-!
# Proposition 11.1, Step 3: the exit of Proposition 8.11 is not before the common stop

proof of Proposition 11.1 ("The common stop `σ` is no later than the exit time of Definition 8.10 for either upper
parameter, since the bounds of Definition 8.6 and Definition 8.9 hold up to `σ`"). The tests are not among the
conditions of `σ`: they enter through the persistence itself. If, at every time `t < σ` not after the exit, the condition `ok` of
the exit holds at `t` and at all times just after `t` (the bounds of the stop, with the tests at `t` with factor `3/4` from the
persistence and `QD.Propagation.eventually_continuationTests`), then the exit is not before `σ`.
-/

@[expose] public section

open Set Filter Topology

namespace QD.Propagation

open QD.Lib.RegularStop

/-- **The exit is not before `σ`.** -/
theorem le_exitTime_of_step {sIn sF σ : ℝ} {ok : ℝ → Prop} (hs : sIn ≤ sF) (hσ : σ ≤ sF)
    (hstep : ∀ t, sIn ≤ t → t < σ → t ≤ M4.exitTime sIn sF ok → ok t ∧ ∀ᶠ s in 𝓝[>] t, ok s) :
    σ ≤ M4.exitTime sIn sF ok := by
  set e := M4.exitTime sIn sF ok with he
  by_contra hlt
  push Not at hlt
  have heIn : sIn ≤ e := le_exitTime_self hs
  obtain ⟨hok, hev⟩ := hstep e heIn hlt le_rfl
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  set s' := min ((e + u) / 2) σ
  have hs'e : e < s' := lt_min (by linarith [hu.out]) hlt
  have hs'u : s' < u := (min_le_left _ _).trans_lt (by linarith [hu.out])
  have hle : s' ≤ e := by
    refine le_exitTime ((min_le_right _ _).trans hσ) fun t ht1 ht2 => ?_
    rcases lt_trichotomy t e with h | h | h
    · exact ok_of_lt_exitTime ht1 h
    · rw [h]; exact hok
    · exact hsub ⟨h, ht2.trans_lt hs'u⟩
  linarith

end QD.Propagation
