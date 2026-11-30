-- Prove2me | Theorems.hex_ea.hex_31.Thm_GlobalTheory_CompanionTheory_GoodCoeff_isCompact_ball
-- name    : GlobalTheory.CompanionTheory.GoodCoeff.isCompact_ball
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:21:07.361055+00:00
-- url     : https://prove2.me/theorems/ea3199b2-b412-5c66-ac3d-9b4f1388d6db
-- title:
--   Good Coeff: is Compact ball
-- statement:
--   The Good Coeff construction uses the is Compact ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/NonGaloisProofs/GoodOAdicCompleteCompactBasis.lean#L41-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/NonGaloisProofs/GoodOAdicCompleteCompactBasis.lean#L41-L44

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d3.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ChainRows
import Definitions.hex_f9.hex_33.Def_Development_AutomorphicSpectrum_Definitions_NonGaloisLines_TopLine
import Definitions.hex_2f.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TateH2IffAllFiniteExtensions
import Definitions.hex_1e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_H2EquivOfTorsionCharacter
import Definitions.hex_37.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_GoodOAdicCompleteCompactBasis
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module GlobalTheory.CompanionTheory.LocDual
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GoodCoeff
variable {O LL : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field LL]
  [Algebra O LL] [IsFractionRing O LL] [TopologicalSpace LL] [T2Space LL] [IsTopologicalRing LL]

theorem GlobalTheory.CompanionTheory.GoodCoeff.isCompact_ball (hc : IsCompact (Set.range (algebraMap O LL))) (ϖ : O) (n : ℕ) :
    IsCompact (ball ϖ n : Set LL) := by sorry
