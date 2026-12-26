module

public import QD.Defs.M4.Bounds
public import QD.Lib.RegularStop

/-!
# Persistence: elementary facts on the exit time (Definition 8.10)

Proposition 8.11. The exit time `s_ex = inf ({t ∈ [s_in, s_fin] : ¬ ok t} ∪ {s_fin})` lies in
`[s_in, s_fin]`, and the bounds hold at every time of `[s_in, s_ex)`.
-/

public section

namespace QD.Persist

variable {sIn sFin : ℝ} {ok : ℝ → Prop}

/-- If the bounds fail at a time of `[s_in, s_fin]`, the exit time is at most that time. -/
lemma exitTime_le_of_not_ok {a : ℝ} (ha : sIn ≤ a) (ha' : a ≤ sFin) (hok : ¬ ok a) : M4.exitTime sIn sFin ok ≤ a :=
  csInf_le QD.Lib.RegularStop.exitTime_set_bddBelow (Or.inl ⟨ha, ha', hok⟩)

/-- If the bounds fail at `s_in`, the exit time is `s_in`. -/
lemma exitTime_eq_of_not_ok (h : sIn ≤ sFin) (hok : ¬ ok sIn) : M4.exitTime sIn sFin ok = sIn :=
  le_antisymm (csInf_le QD.Lib.RegularStop.exitTime_set_bddBelow (Or.inl ⟨le_rfl, h, hok⟩))
    (QD.Lib.RegularStop.le_exitTime_self h)

end QD.Persist
