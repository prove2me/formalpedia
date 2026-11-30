-- Prove2me | Theorems.hex_ee.hex_02.Thm_GlobalTheory_T_heckeChar_inf_trivial_of_trivAt_degOne
-- name    : GlobalTheory.T.heckeChar_inf_trivial_of_trivAt_degOne
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:37:36.565949+00:00
-- url     : https://prove2.me/theorems/ee02a8cb-88b8-5728-a414-a6b85f1eb20f
-- title:
--   T: hecke Char inf trivial of triv At deg One
-- statement:
--   The T construction uses the hecke Char inf trivial of triv At deg One property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HeckeCharInfTrivialOfTrivAtDegOneStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HeckeCharInfTrivialOfTrivAtDegOneStatement.lean#L6-L7

import Mathlib
import Definitions.hex_47.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeCharInfTrivialOfTrivAtDegOne
import Definitions.hex_c5.hex_78.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DegOneIffSurjective
import Definitions.hex_c9.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeCharInfTrivialOfTrivAtDegOneStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain HeckeValGen GlobalTheory.HeckeSplit
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.heckeChar_inf_trivial_of_trivAt_degOne : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsTotallyReal F] [IsTotallyComplex E] [Algebra.IsQuadraticExtension F E] (χ : Ideles E →* ℂˣ), IsHeckeChar E χ → (∀ᶠ w in Filter.cofinite, DegOne F w → TrivAt χ w) → ∀ x : (InfiniteAdeleRing E)ˣ, χ (infIdele E x) = 1 := by sorry
