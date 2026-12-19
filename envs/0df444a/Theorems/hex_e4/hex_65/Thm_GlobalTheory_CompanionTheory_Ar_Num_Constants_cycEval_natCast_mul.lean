-- Prove2me | Theorems.hex_e4.hex_65.Thm_GlobalTheory_CompanionTheory_Ar_Num_Constants_cycEval_natCast_mul
-- name    : GlobalTheory.CompanionTheory.Ar.Num.Constants.cycEval_natCast_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T04:12:29.987488+00:00
-- url     : https://prove2.me/theorems/e46555e9-e046-5bfa-bc5d-dc5bbca7ff9c
-- title:
--   Constants: cyc Eval nat Cast mul
-- statement:
--   The Constants construction uses the cyc Eval nat Cast mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DvrBundleStatementD.lean#L20-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DvrBundleStatementD.lean#L20-L30

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_64.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_PluckerCoord
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_0c.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ClassListMapDomainPerm
import Definitions.hex_12.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PScalarQuotient
import Definitions.hex_5e.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SameGenericFlagDifferenceStatement
import Definitions.hex_9b.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SameGenericBundleChainStatement
import Definitions.hex_c3.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SameGenericFlagComparisonStatement
import Definitions.hex_ea.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChartBundleBaseExtensionUniqueStatement
import Definitions.hex_ff.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ScalarQuotientStatementStatement
import Definitions.hex_20.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DvrBundleStatementD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg liftVar fnField ck rootNum SameGeneric LatLE IsPull IsPullBC IsSubQuot QuotIso IsFrobPres FlagModel modelDeg)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.Constants

theorem GlobalTheory.CompanionTheory.Ar.Num.Constants.cycEval_natCast_mul {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (F : Ideal (MRing ι O) → ℤ) (P : Ideal (MRing ι O)) (c : MRing ι O) (n : ℕ) :
    cycEval F (fun W => (n : ℤ) * divCycle P c W) = (n : ℤ) * cycEval F (divCycle P c) := by sorry
