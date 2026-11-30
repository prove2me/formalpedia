-- Prove2me | Theorems.hex_fc.hex_c3.Thm_ReciprocityTheory_ChartRestriction_L1_not_mem_formalGroup_sub
-- name    : ReciprocityTheory.ChartRestriction.L1.not_mem_formalGroup_sub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:08:38.351613+00:00
-- url     : https://prove2.me/theorems/fcc3429e-82bb-5016-a84d-be40e467d33b
-- title:
--   L1: not mem formal Group sub
-- statement:
--   The L1 construction uses the not mem formal Group sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/UnramifiedIntegrals/TorBasic.lean#L105-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/UnramifiedIntegrals/TorBasic.lean#L105-L109

import Mathlib
import Definitions.hex_65.hex_64.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_TorDefs
import Definitions.hex_9a.hex_d1.Def_Formalism_EllipticTorsion_FormalGroupPointsNoTorsion
import Definitions.hex_4e.hex_26.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_NonsingularNorm
import Definitions.hex_56.hex_21.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_CubeThreeR
import Definitions.hex_65.hex_7e.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_NormNatCastClOfNotDvd
import Definitions.hex_2d.hex_bc.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_TorBasic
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
variable {l : ℕ} [Fact l.Prime] {g2 g3 : ℂ_[l]}

theorem ReciprocityTheory.ChartRestriction.L1.not_mem_formalGroup_sub (h : GoodPair l g2 g3) (P D : (shortW g2 g3).toAffine.Point) (hP : ¬ InFormalGroupPoints P)
    (hD : InFormalGroupPoints D) : ¬ InFormalGroupPoints (P - D) := by sorry
