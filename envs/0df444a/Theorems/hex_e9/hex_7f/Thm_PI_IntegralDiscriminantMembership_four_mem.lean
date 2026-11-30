-- Prove2me | Theorems.hex_e9.hex_7f.Thm_PI_IntegralDiscriminantMembership_four_mem
-- name    : PI.IntegralDiscriminantMembership.four_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:40:20.099117+00:00
-- url     : https://prove2.me/theorems/e97f419f-f8d6-57e7-bde0-fe95dfa79bb7
-- title:
--   Integral Discriminant Membership: four mem
-- statement:
--   The Integral Discriminant Membership construction uses the four mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IntegralityUnderRingMap/MemIntegerOfIsIntegralMap.lean#L183-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IntegralityUnderRingMap/MemIntegerOfIsIntegralMap.lean#L183-L185

import Mathlib
import Definitions.hex_53.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGDict
import Definitions.hex_0e.hex_64.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityUnderRingMap_MemIntegerOfIsIntegralMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel
open PI PI.IntegralDiscriminantMembership
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG

theorem PI.IntegralDiscriminantMembership.four_mem {F : Type} [Field F] [ValuativeRel F] : (4 : F) ∈ 𝒪[F] := by sorry
