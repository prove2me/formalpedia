-- Prove2me | Theorems.hex_ff.hex_c4.Thm_PositivityTheory_RgHe3_KIrreducibleExistence_main
-- name    : PositivityTheory.RgHe3.KIrreducibleExistence.main
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:34:32.434793+00:00
-- url     : https://prove2.me/theorems/ffc4aec8-943e-5d38-967a-f7a6a88c00e8
-- title:
--   KIrreducible Existence: main
-- statement:
--   The KIrreducible Existence construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/IrreducibleKTypes/KIrreducibleExistenceHolds.lean#L24-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/IrreducibleKTypes/KIrreducibleExistenceHolds.lean#L24-L59

import Definitions.hex_15.hex_70.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Descent
import Definitions.hex_03.hex_5f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_IsKUnitaryOfIsInfUnitary
import Definitions.hex_95.hex_4d.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_IrreducibleKTypes_KIrreducibleExistenceHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgHe3
open ReciprocityTheory.ChartRestriction.DS
open PositivityTheory.RgHe3.KIrreducibleExistence
variable {n : ℕ} {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M] {ε : Fin n → Bool}
  {E : Fin n → Fin n → Module.End ℂ M}

theorem PositivityTheory.RgHe3.KIrreducibleExistence.main (hU : IsInfUnitary ε E) (F : Submodule ℂ M) (hF : FiniteDimensional ℂ F)
    (hFk : IsKStableSub ε E F) (L : Fin n → ℝ) (y : M) (hyF : y ∈ F) (hy0 : y ≠ 0) (hy : IsKHWVec ε E L y) :
    ∃ V : Submodule ℂ M, V ≤ F ∧ IsKIrrHW ε E L V := by sorry
