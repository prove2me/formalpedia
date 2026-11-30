-- Prove2me | Theorems.hex_f0.hex_3d.Thm_CrystallineSemistableComparison_Pb_EtaleIntegralityFacts_isIntegral_of_mul_self_eq
-- name    : CrystallineSemistableComparison.Pb.EtaleIntegralityFacts.isIntegral_of_mul_self_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:16:12.877898+00:00
-- url     : https://prove2.me/theorems/f03dd959-8526-4b3a-80c7-11f835789195
-- title:
--   Etale Integrality Facts: is Integral of mul self eq
-- statement:
--   The Etale Integrality Facts construction uses the is Integral of mul self eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/ConeSectionRestriction/ExistsTmulOneEqOfIsIntegral.lean#L11-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/ConeSectionRestriction/ExistsTmulOneEqOfIsIntegral.lean#L11-L15

import Mathlib
import Definitions.hex_39.hex_fb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_ExistsTmulOneEqOfIsIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open TensorProduct
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.EtaleIntegralityFacts

theorem CrystallineSemistableComparison.Pb.EtaleIntegralityFacts.isIntegral_of_mul_self_eq {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {e : S}
    (he : e * e = e) : IsIntegral R e := by sorry
