-- Prove2me | Theorems.hex_ff.hex_7c.Thm_GlobalTheory_HodgeCoh_algTrace_apply
-- name    : GlobalTheory.HodgeCoh.algTrace_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T05:22:04.600236+00:00
-- url     : https://prove2.me/theorems/ff7c8bf0-efad-5bb6-9aca-c5129ea9dd74
-- title:
--   Hodge Coh: alg Trace apply
-- statement:
--   The Hodge Coh construction uses the alg Trace apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/SurjectiveOfLocallySurjective.lean#L83-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/SurjectiveOfLocallySurjective.lean#L83-L83

import Mathlib
import Definitions.hex_68.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_CoeEqAlgebraMapZeroEquiv
import Definitions.hex_02.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsAlgHomOfIsBaseChange
import Definitions.hex_7d.hex_93.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SurjectiveOfLocallySurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.HodgeCoh
open GlobalTheory.CechDR
variable (B B' : Type*) [CommRing B] [CommRing B'] [Algebra B B'] [Module.Finite B B']
  [Module.Projective B B']
variable {B B'}

theorem GlobalTheory.HodgeCoh.algTrace_apply (b : B') : algTrace B B' b = projTrace B B' (LinearMap.mul B B' b) := by sorry
