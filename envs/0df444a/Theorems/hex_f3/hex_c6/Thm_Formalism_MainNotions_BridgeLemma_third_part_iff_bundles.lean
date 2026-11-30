-- Prove2me | Theorems.hex_f3.hex_c6.Thm_Formalism_MainNotions_BridgeLemma_third_part_iff_bundles
-- name    : Formalism.MainNotions.BridgeLemma.third_part_iff_bundles
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:01:59.167608+00:00
-- url     : https://prove2.me/theorems/f3c6fbc7-fcbe-541f-9f1a-2152a00ec53f
-- title:
--   Bridge Lemma: third part iff bundles
-- statement:
--   The Bridge Lemma construction uses the third part iff bundles property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SphericalFunctionIntegrableOfLocal.lean#L113-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SphericalFunctionIntegrableOfLocal.lean#L113-L121

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_d5.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData
attribute [instance] CData.hN CData.hI CData.hC CData.sN CData.sI CData.sC CData.sf

theorem Formalism.MainNotions.BridgeLemma.third_part_iff_bundles (D : Formalism.BasicNotions.D7) (n₀ : ℕ) (A C c cb : ℝ) :
    PointsLemma D n₀ A C c cb ↔ ∀ X : CData, X.HypC n₀ A C cb → X.ConC c := by sorry
