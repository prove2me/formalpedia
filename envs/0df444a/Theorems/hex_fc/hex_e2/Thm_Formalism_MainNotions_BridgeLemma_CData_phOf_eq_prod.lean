-- Prove2me | Theorems.hex_fc.hex_e2.Thm_Formalism_MainNotions_BridgeLemma_CData_phOf_eq_prod
-- name    : Formalism.MainNotions.BridgeLemma.CData.phOf_eq_prod
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T06:03:04.970527+00:00
-- url     : https://prove2.me/theorems/fce2fed5-200b-4390-b229-5b3bedda4984
-- title:
--   CData: ph Of eq prod
-- statement:
--   The CData construction uses the ph Of eq prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SphericalFunctionIntegrableOfLocal.lean#L136-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SphericalFunctionIntegrableOfLocal.lean#L136-L142

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_d5.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal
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
open Formalism.MainNotions.BridgeLemma.CData
variable (X : CData)

theorem Formalism.MainNotions.BridgeLemma.CData.phOf_eq_prod (g : X.I.Ginf) :
    phOf X.I X.σ X.w g = ∏ v, phLoc (X.I.ε v) (X.σ v) (X.w v) (g v) := by sorry
