-- Prove2me | Theorems.hex_dc.hex_f5.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_slope_formula_of_character_finite
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.slope_formula_of_character_finite
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:00:27.682175+00:00
-- url     : https://prove2.me/theorems/dcf5253f-5653-5f9f-be7d-7a5562064c2e
-- title:
--   S0: slope formula of character finite
-- statement:
--   The S0 construction uses the slope formula of character finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/SlopeFormulaOfCharacterFinite.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/SlopeFormulaOfCharacterFinite.lean#L17-L19

import Definitions.hex_e9.hex_ef.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_SlopeRamifiedInducedPrimeField
import Definitions.hex_f5.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_CharacterFiniteLevelZeroOfForms
import Definitions.hex_fb.hex_c8.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_MetricDisjointSupportOrthogonal
import Definitions.hex_ee.hex_e9.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_PolynomialFunctionFrameTranslate
import Definitions.hex_b6.hex_71.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_PSplitT
import Definitions.hex_da.hex_4f.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_SlopeFormulaOfCharacterFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
open Formalism.BasicNotions Formalism.L2.Forms

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.slope_formula_of_character_finite {D : D7} {u : D.what₂.Word} (hS : Formalism.MainNotions.product_first_zeroth_parts.HidaSetting D u) (Tf : Forms0 D u) (hC : ChiFin0 Tf)
    (hA : Formalism.MainNotions.product_first_zeroth_parts.admS D u) : RamifiedSlopeFormula D u := by sorry
