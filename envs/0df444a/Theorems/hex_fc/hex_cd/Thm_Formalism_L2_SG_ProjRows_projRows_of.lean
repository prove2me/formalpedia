-- Prove2me | Theorems.hex_fc.hex_cd.Thm_Formalism_L2_SG_ProjRows_projRows_of
-- name    : Formalism.L2.SG.ProjRows.projRows_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:47:55.488594+00:00
-- url     : https://prove2.me/theorems/fccdd9c8-e32a-59d2-8a05-17d12a93bdaf
-- title:
--   Proj Rows: proj Rows of
-- statement:
--   The Proj Rows construction uses the proj Rows of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/ProjRows.lean#L74-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/ProjRows.lean#L74-L76

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_2b.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ProjRows
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField
open scoped InnerProductSpace
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.ProjRows

theorem Formalism.L2.SG.ProjRows.projRows_of (hS : SchurConv) (hC : ConvProj) : ProjRows := by sorry
