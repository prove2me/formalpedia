-- Prove2me | Theorems.hex_e1.hex_3b.Thm_BaseChangeColon_BC_le_colon
-- name    : BaseChangeColon.BC.le_colon
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:29:47.10089+00:00
-- url     : https://prove2.me/theorems/e13bf8a8-41bb-5b11-9080-355509932c4b
-- title:
--   BC: le colon
-- statement:
--   The BC construction uses the le colon property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/IdealCycleValues/OfIdealCycleNe.lean#L123-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/IdealCycleValues/OfIdealCycleNe.lean#L123-L125

import Mathlib
import Definitions.hex_04.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_AssemblyCN
import Definitions.hex_fa.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSpecialQuotDim
import Definitions.hex_f2.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PMinimalPrimeMultiHomog
import Definitions.hex_96.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSupSpanMultiHomog
import Definitions.hex_5f.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PLocCyclePos
import Definitions.hex_b1.hex_f0.Def_Development_WeilBound_CoreStatements_IdealCycleValues_OfIdealCycleNe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BaseChangeColon BaseChangeColon.BC
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR
noncomputable section
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O}

theorem BaseChangeColon.BC.le_colon {A : Type} [CommRing A] (J : Ideal A) (x : A) : J ≤ J.colon {x} := by sorry
