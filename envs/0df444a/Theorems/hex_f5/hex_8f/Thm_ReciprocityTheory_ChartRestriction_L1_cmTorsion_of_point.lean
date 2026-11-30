-- Prove2me | Theorems.hex_f5.hex_8f.Thm_ReciprocityTheory_ChartRestriction_L1_cmTorsion_of_point
-- name    : ReciprocityTheory.ChartRestriction.L1.cmTorsion_of_point
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:08:36.547558+00:00
-- url     : https://prove2.me/theorems/f58f2f89-372a-513f-95cc-eecb4a2e1fe4
-- title:
--   L1: cm Torsion of point
-- statement:
--   The L1 construction uses the cm Torsion of point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/UnramifiedIntegrals/TorStatus.lean#L15-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/UnramifiedIntegrals/TorStatus.lean#L15-L34

import Mathlib
import Definitions.hex_6b.hex_e6.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_TorMain
import Definitions.hex_67.hex_e6.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_ScaledTorsionPointNonsingular
import Definitions.hex_e6.hex_7a.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_ExistsFinitePartOneIdeleSplitCongruenceQuotient
import Definitions.hex_4e.hex_02.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_TorStatus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.L1
open Formalism.L2.Th1.CM Formalism.ELL WeierstrassCurve
open Formalism.L2.Th1.E (px py IntCurve)
open Formalism.L2.Th1.A (shortW)

theorem ReciprocityTheory.ChartRestriction.L1.cmTorsion_of_point (hpt : TorPt) : CM4 := by sorry
