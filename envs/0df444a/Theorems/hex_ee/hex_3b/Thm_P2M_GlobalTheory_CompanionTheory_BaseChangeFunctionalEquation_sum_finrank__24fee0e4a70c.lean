-- Prove2me | Theorems.hex_ee.hex_3b.Thm_P2M_GlobalTheory_CompanionTheory_BaseChangeFunctionalEquation_sum_finrank__24fee0e4a70c
-- name    : P2M_GlobalTheory_CompanionTheory_BaseChangeFunctionalEquation_sum_finrank__24fee0e4a70c
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:52:07.537486+00:00
-- url     : https://prove2.me/theorems/ee3b5586-c96d-5b7f-98c0-833a5ebcb049
-- title:
--   P2 M Global Theory Companion Theory Base Change Functional Equation sum finrank  24fee0e4a70c: P2 M Global Theory Companion Theory Base Change Functional Equation sum finrank  24fee0e4a70c
-- statement:
--   The P2 M Global Theory Companion Theory Base Change Functional Equation sum finrank  24fee0e4a70c construction uses the P2 M Global Theory Companion Theory Base Change Functional Equation sum finrank  24fee0e4a70c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LFunctionEquationGlobal.lean#L36-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LFunctionEquationGlobal.lean#L36-L38

import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_89.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalRankinSelbergBasicFacts
import Mathlib
import Definitions.hex_65.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GammaFactorTransportRingEquiv
import Definitions.hex_2a.hex_2b.Def_GroundTheory_GlobalFields_Adele_BaseChange_FiniteCoord
import Definitions.hex_0f.hex_09.Def_GroundTheory_GlobalFields_SemilocalAlgebras_NormTrace
import Definitions.hex_1d.hex_d4.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Finite
import Definitions.hex_99.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LFunctionEquationGlobal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BaseChangeFunctionalEquation
variable {K : Type} [Field K] [NumberField K]

theorem P2M_GlobalTheory_CompanionTheory_BaseChangeFunctionalEquation_sum_finrank__24fee0e4a70c (h2 : Module.finrank ℚ K = 2) (v : Pl) :
    ∑ u : SemiLocal.PlacesOver K v, Module.finrank (Qv v) (Kv K u.1) = 2 := by sorry

alias «GlobalTheory».«CompanionTheory».«BaseChangeFunctionalEquation».«sum_finrank'» := P2M_GlobalTheory_CompanionTheory_BaseChangeFunctionalEquation_sum_finrank__24fee0e4a70c
