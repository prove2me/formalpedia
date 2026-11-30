-- Prove2me | Theorems.hex_ec.hex_21.Thm_CrystallineSemistableComparison_Pb_EtaleIntegralityFacts_exists_tmul_one_eq_of_isIntegral
-- name    : CrystallineSemistableComparison.Pb.EtaleIntegralityFacts.exists_tmul_one_eq_of_isIntegral
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:15:54.983328+00:00
-- url     : https://prove2.me/theorems/ec210600-fb31-58d7-a5a4-927079074c87
-- title:
--   Etale Integrality Facts: exists tmul one eq of is Integral
-- statement:
--   The Etale Integrality Facts construction uses the exists tmul one eq of is Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/ConeSectionRestriction/ExistsTmulOneEqOfIsIntegral.lean#L17-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/ConeSectionRestriction/ExistsTmulOneEqOfIsIntegral.lean#L17-L38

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

theorem CrystallineSemistableComparison.Pb.EtaleIntegralityFacts.exists_tmul_one_eq_of_isIntegral {P A : Type} [CommRing P] [IsDomain P] [IsIntegrallyClosed P]
    [CommRing A] [Algebra P A] [Algebra.Smooth P A] (t : A ⊗[P] FractionRing P)
    (ht : IsIntegral A t) : ∃ a : A, a ⊗ₜ[P] (1 : FractionRing P) = t := by sorry
