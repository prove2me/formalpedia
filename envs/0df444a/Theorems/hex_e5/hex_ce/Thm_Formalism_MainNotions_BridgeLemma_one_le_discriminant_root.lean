-- Prove2me | Theorems.hex_e5.hex_ce.Thm_Formalism_MainNotions_BridgeLemma_one_le_discriminant_root
-- name    : Formalism.MainNotions.BridgeLemma.one_le_discriminant_root
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T06:02:00.912148+00:00
-- url     : https://prove2.me/theorems/e5ce6027-d84f-4e04-8872-8d7959de1b6f
-- title:
--   Bridge Lemma: one le discriminant root
-- statement:
--   The Bridge Lemma construction uses the one le discriminant root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SphericalFunctionIntegrableOfLocal.lean#L18-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SphericalFunctionIntegrableOfLocal.lean#L18-L24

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

theorem Formalism.MainNotions.BridgeLemma.one_le_discriminant_root (I : AutInst) : 1 ≤ I.rd := by sorry
