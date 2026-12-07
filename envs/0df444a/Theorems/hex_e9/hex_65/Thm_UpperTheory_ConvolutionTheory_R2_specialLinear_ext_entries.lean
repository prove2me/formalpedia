-- Prove2me | Theorems.hex_e9.hex_65.Thm_UpperTheory_ConvolutionTheory_R2_specialLinear_ext_entries
-- name    : UpperTheory.ConvolutionTheory.R2.specialLinear_ext_entries
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T19:59:54.732749+00:00
-- url     : https://prove2.me/theorems/e965062e-d7fb-59ee-a9dc-225a17d7f084
-- title:
--   R2: special Linear ext entries
-- statement:
--   The R2 construction uses the special Linear ext entries property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/UnitaryActions/ContinuousAdelicGL2OfContinuousEntries.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/UnitaryActions/ContinuousAdelicGL2OfContinuousEntries.lean#L15-L16

import Definitions.hex_ac.hex_f4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ThetaLiftTrivialOrbitTermsVanish
import Definitions.hex_03.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnitaryActions_ContinuousAdelicGL2OfContinuousEntries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open scoped Classical
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.R2
variable {F : Type} [Field F] [NumberField F]

theorem UpperTheory.ConvolutionTheory.R2.specialLinear_ext_entries {g h : G1 F} (h00 : g 0 0 = h 0 0) (h01 : g 0 1 = h 0 1) (h10 : g 1 0 = h 1 0) (h11 : g 1 1 = h 1 1) : g = h := by sorry
