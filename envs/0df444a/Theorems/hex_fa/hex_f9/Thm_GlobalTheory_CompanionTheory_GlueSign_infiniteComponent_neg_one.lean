-- Prove2me | Theorems.hex_fa.hex_f9.Thm_GlobalTheory_CompanionTheory_GlueSign_infiniteComponent_neg_one
-- name    : GlobalTheory.CompanionTheory.GlueSign.infiniteComponent_neg_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:53:52.018385+00:00
-- url     : https://prove2.me/theorems/faf9e77e-d8bc-5ab2-bfbf-86d017888e5a
-- title:
--   Glue Sign: infinite Component neg one
-- statement:
--   The Glue Sign construction uses the infinite Component neg one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GluePlaces.lean#L113-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GluePlaces.lean#L113-L115

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_0d.hex_43.Def_GroundTheory_GlobalFields_AnalyticClassNumber_Quadratic
import Definitions.hex_06.hex_57.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsRealisesNeOne
import Definitions.hex_fb.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableCpowDiscr
import Definitions.hex_c3.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentIdealRat
import Definitions.hex_f5.hex_f5.Def_GroundTheory_GlobalFields_ClassFieldConsequences_TrivialModulus
import Definitions.hex_7a.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GluePlaces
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
open scoped ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GlueSign
variable (K : Type) [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]

theorem GlobalTheory.CompanionTheory.GlueSign.infiniteComponent_neg_one [IsTotallyComplex K] (w : InfinitePlace ℚ) :
    (((Quadratic.heckeChar K).infiniteComponent w (-1) : Circle) : ℂ) = -1 := by sorry
