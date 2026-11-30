-- Prove2me | Theorems.hex_f5.hex_30.Thm_GlobalTheory_depthZeroJacquetInjective_of_admissible
-- name    : GlobalTheory.depthZeroJacquetInjective_of_admissible
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:33:20.49113+00:00
-- url     : https://prove2.me/theorems/f530fd29-4450-5939-88ba-cbbc5626dfe1
-- title:
--   Global Theory: depth Zero Jacquet Injective of admissible
-- statement:
--   The Global Theory construction uses the depth Zero Jacquet Injective of admissible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DepthZeroJacquetInjectiveOfAdmissible.lean#L10-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DepthZeroJacquetInjectiveOfAdmissible.lean#L10-L21

import Mathlib
import Definitions.hex_e7.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__MoyPrasadJacquetIsoTrivial_8a2e65f5b74627b5
import Definitions.hex_49.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__DepthZeroJacquetInjective_c3bc9a59fdc232f4
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_29.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DepthZeroJacquetInjectiveOfAdmissible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SplitRead

theorem GlobalTheory.depthZeroJacquetInjective_of_admissible :
    GlobalTheory.Published.BernsteinZelevinskyFiniteness → GlobalTheory.Published.MoyPrasadJacquetIso →
      GlobalTheory.Published.DepthZeroJacquetInjective := by sorry
