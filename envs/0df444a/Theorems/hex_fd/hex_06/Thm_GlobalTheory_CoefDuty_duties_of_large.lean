-- Prove2me | Theorems.hex_fd.hex_06.Thm_GlobalTheory_CoefDuty_duties_of_large
-- name    : GlobalTheory.CoefDuty.duties_of_large
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T04:18:54.460483+00:00
-- url     : https://prove2.me/theorems/fd069445-849a-5d78-b798-60b10e378777
-- title:
--   Coef Duty: duties of large
-- statement:
--   The Coef Duty construction uses the duties of large property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DutiesOfLarge.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DutiesOfLarge.lean#L14-L18

import Mathlib
import Definitions.hex_99.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWildInertiaCyclotomicElement
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_88.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimpleOfInjective
import Definitions.hex_68.hex_ff.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStd
import Definitions.hex_e6.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsIrreducibleDistinctConstituents
import Definitions.hex_89.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RowFiveOneOfCoefRingTakenAtLiveLocalisationsStatement
import Definitions.hex_d3.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RowFiveOneTypePrimeOfCoefRingTakenAtLiveStatement
import Definitions.hex_d1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DutiesOfLarge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.EtaJoin GlobalTheory.CoefDuty
open GlobalTheory GlobalTheory.CoefDuty

theorem GlobalTheory.CoefDuty.duties_of_large : GlobalTheory.TwSys.Cheb → ∀ D : D7, Large D → SumRepresentations.Conclusion41 D → AutomorphicSideWildInertia.ResidualIrreducibleGood D → Duties D := by sorry
