-- Prove2me | Definitions.hex_de.hex_fe.Def_MetricVoting_Upstream_RationalRounding
-- name    : MetricVoting_Upstream_RationalRounding
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T06:03:28.572909+00:00
-- url     : https://prove2.me/theorems/defeb119-34be-5305-9a07-2dddfc9a5b75
-- title:
--   A candidate-independent rational mixing weight
-- statement:
--   The numerical mixing weight is fixed before any election is chosen.  Rational
--   density therefore supplies one numerator and denominator that work uniformly
--   for every voter and candidate type.  This is sufficient for an absolute list
--   length; no profile-dependent rounding is used.

import Definitions.hex_42.hex_93.Def_MetricVoting_Upstream_Mixing
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Rat.Cast.Lemmas

/-!
# A candidate-independent rational mixing weight

The numerical mixing weight is fixed before any election is chosen.  Rational
density therefore supplies one numerator and denominator that work uniformly
for every voter and candidate type.  This is sufficient for an absolute list
length; no profile-dependent rounding is used.
-/

set_option autoImplicit false

namespace MetricVoting.Upstream

noncomputable section

/-- The fixed Appendix-B mixing weight is positive. -/
theorem boundedRandomnessMu_pos :
    0 < boundedRandomnessMu boundedRandomnessL := by
  have hL := boundedRandomnessL_mem
  unfold boundedRandomnessMu
  norm_num at hL ⊢
  nlinarith [sq_nonneg boundedRandomnessL]

/-- The fixed Appendix-B mixing weight is strictly below one. -/
theorem boundedRandomnessMu_lt_one :
    boundedRandomnessMu boundedRandomnessL < 1 := by
  have hL := boundedRandomnessL_mem
  have hLpos : 0 < boundedRandomnessL := by
    norm_num at hL ⊢
    linarith
  have hLsq : 0 < boundedRandomnessL ^ 2 := sq_pos_of_pos hLpos
  unfold boundedRandomnessMu
  nlinarith

/-- There is one rational mixing probability, chosen independently of the
election, within the manuscript's rounding budget.  Its numerator is at most
its positive denominator, so it can be realized by list concatenation. -/
theorem exists_absolute_rational_rounding :
    ∃ r q : Nat,
      r ≤ q ∧ 0 < q ∧
        |(r : Real) / q - boundedRandomnessMu boundedRandomnessL| ≤
          boundedRandomnessFixedGap / 32 := by
  let mu : Real := boundedRandomnessMu boundedRandomnessL
  let delta : Real := min (boundedRandomnessFixedGap / 32)
    (min (mu / 2) ((1 - mu) / 2))
  have hmu0 : 0 < mu := by
    simpa [mu] using boundedRandomnessMu_pos
  have hmu1 : mu < 1 := by
    simpa [mu] using boundedRandomnessMu_lt_one
  have hdelta0 : 0 < delta := by
    dsimp [delta]
    exact lt_min
      (div_pos boundedRandomnessFixedGap_pos (by norm_num))
      (lt_min (div_pos hmu0 (by norm_num))
        (div_pos (sub_pos.mpr hmu1) (by norm_num)))
  obtain ⟨z, hz⟩ := exists_rat_near mu hdelta0
  have hdeltaGap : delta ≤ boundedRandomnessFixedGap / 32 := by
    exact min_le_left _ _
  have hdeltaMu : delta ≤ mu / 2 := by
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hdeltaComp : delta ≤ (1 - mu) / 2 := by
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hzBounds := (abs_lt.mp hz)
  have hzRealPos : (0 : Real) < (z : Real) := by
    nlinarith
  have hzRealLtOne : (z : Real) < 1 := by
    nlinarith
  have hzRatPos : (0 : Rat) < z := by
    exact_mod_cast hzRealPos
  let w : NNRat := ⟨z, hzRatPos.le⟩
  let r : Nat := w.num
  let q : Nat := w.den
  have hq : 0 < q := by
    simpa [q] using w.den_pos
  have hratio : (r : Real) / q = (z : Real) := by
    calc
      (r : Real) / q = (w : Real) := by
        simpa [r, q] using (NNRat.cast_def w).symm
      _ = (z : Real) := by simp [w]
  have hrq : r ≤ q := by
    have hqReal : (0 : Real) < q := by exact_mod_cast hq
    have hdiv : (r : Real) / q ≤ 1 := by
      rw [hratio]
      exact hzRealLtOne.le
    have hcast : (r : Real) ≤ q := (div_le_one hqReal).mp hdiv
    exact_mod_cast hcast
  refine ⟨r, q, hrq, hq, ?_⟩
  rw [hratio]
  calc
    |(z : Real) - boundedRandomnessMu boundedRandomnessL| =
        |mu - (z : Real)| := by simp [mu, abs_sub_comm]
    _ ≤ delta := hz.le
    _ ≤ boundedRandomnessFixedGap / 32 := hdeltaGap

end

end MetricVoting.Upstream


