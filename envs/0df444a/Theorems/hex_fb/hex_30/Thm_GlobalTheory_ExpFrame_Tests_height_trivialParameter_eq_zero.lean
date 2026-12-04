-- Prove2me | Theorems.hex_fb.hex_30.Thm_GlobalTheory_ExpFrame_Tests_height_trivialParameter_eq_zero
-- name    : GlobalTheory.ExpFrame.Tests.height_trivialParameter_eq_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T20:24:55.062243+00:00
-- url     : https://prove2.me/theorems/fb30654b-8429-59e2-af07-b4dd61c1938a
-- title:
--   Tests: height trivial Parameter eq zero
-- statement:
--   The Tests construction uses the height trivial Parameter eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/HeightTrivialParameterEqZero.lean#L113-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/HeightTrivialParameterEqZero.lean#L113-L115

import Mathlib
import Definitions.hex_65.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwoClassFrameHasLevelSetting
import Definitions.hex_74.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BlockPairCycPow
import Definitions.hex_d1.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockDataOfCongruentHeckeSystem
import Definitions.hex_0e.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalPrimeAinf
import Definitions.hex_fc.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DenseRangeOfIsAlgClosed
import Definitions.hex_c2.hex_96.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HeightTrivialParameterEqZero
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
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.Published.CharAboveModel
open Formalism.CohomologicalDescent.DepthNonnegative Formalism.CohomologicalDescent.LogSmallConstantBounds Formalism.CohomologicalDescent.ShortWeightBounds Formalism.CohomologicalDescent.LD
open GlobalTheory GlobalTheory.ExpFrame GlobalTheory.ExpFrame.Tests
variable (l : ℕ) [Fact l.Prime]

theorem GlobalTheory.ExpFrame.Tests.height_trivialParameter_eq_zero : Formalism.CohomologicalDescent.ShortWeightBounds.h0 parOne = 0 := by sorry
