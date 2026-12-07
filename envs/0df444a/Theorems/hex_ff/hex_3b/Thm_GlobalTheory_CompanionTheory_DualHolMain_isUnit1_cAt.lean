-- Prove2me | Theorems.hex_ff.hex_3b.Thm_GlobalTheory_CompanionTheory_DualHolMain_isUnit1_cAt
-- name    : GlobalTheory.CompanionTheory.DualHolMain.isUnit1_cAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:29:34.360301+00:00
-- url     : https://prove2.me/theorems/ff3bc657-022e-56df-9b5c-becfd51db968
-- title:
--   Dual Hol Main: is Unit1 c At
-- statement:
--   The Dual Hol Main construction uses the is Unit1 c At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HolomorphyGlobal.lean#L37-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HolomorphyGlobal.lean#L37-L43

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_57.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperedBoundGL2
import Definitions.hex_89.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalRankinSelbergBasicFacts
import Definitions.hex_8a.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableOnZetaGL3GL2DualStatement
import Definitions.hex_01.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FunctionalEquationGenericStatement
import Definitions.hex_47.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerInducedOfFunctionalEquationStatement
import Definitions.hex_95.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperedBoundGL3LiftedWhittakerStatement
import Definitions.hex_cc.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperedBoundGL2OfInducedStatement
import Definitions.hex_bd.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactWhittakerEqGodementLocalStatement
import Definitions.hex_f9.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperedBoundGL2QuadraticWhittakerStatement
import Definitions.hex_02.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NontrivialGaloisPlaceDegreeTwoStatement
import Definitions.hex_cf.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HolomorphyGlobal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
open GlobalTheory.CompanionTheory.DualHol
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DualHolMain

theorem GlobalTheory.CompanionTheory.DualHolMain.isUnit1_cAt {K : Type} [Field K] [NumberField K] (c : HeckeCharacter K) (v : Pl) (w : PlK K)
    [w.asIdeal.LiesOver v.asIdeal] : IsUnit1 (cAt c v w) := by sorry
