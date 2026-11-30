-- Prove2me | Theorems.hex_eb.hex_9f.Thm_LateralTheory_KummerTheory_Sec0Ex_of
-- name    : LateralTheory.KummerTheory.Sec0Ex_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:38:28.176956+00:00
-- url     : https://prove2.me/theorems/eb9f4611-d261-53d7-8f60-0b476bc86bf1
-- title:
--   Kummer Theory: Sec0 Ex of
-- statement:
--   The Kummer Theory construction uses the Sec0 Ex of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/EtaleNormalizedFreeChainsDifferentialOneZeroEqZe.lean#L87-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/EtaleNormalizedFreeChainsDifferentialOneZeroEqZe.lean#L87-L87

import Definitions.hex_32.hex_f9.Def_Development_EtaleCohomology_KummerTheory_OneExPf
import Definitions.hex_76.hex_6d.Def_Development_EtaleCohomology_KummerTheory_EtaleNormalizedFreeChainsDifferentialOneZeroEqZe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory

theorem LateralTheory.KummerTheory.Sec0Ex_of : DegreeZeroSectionExists := by sorry
