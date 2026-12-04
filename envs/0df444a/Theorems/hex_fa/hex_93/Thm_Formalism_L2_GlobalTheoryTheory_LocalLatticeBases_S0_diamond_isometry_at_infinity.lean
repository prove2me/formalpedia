-- Prove2me | Theorems.hex_fa.hex_93.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_diamond_isometry_at_infinity
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.diamond_isometry_at_infinity
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:00:02.05895+00:00
-- url     : https://prove2.me/theorems/fa939993-ecf1-55ee-9825-d1f8b6e9aca3
-- title:
--   S0: diamond isometry at infinity
-- statement:
--   The S0 construction uses the diamond isometry at infinity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/PolynomialFunctionFrameTranslate.lean#L301-L314
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/PolynomialFunctionFrameTranslate.lean#L301-L314

import Definitions.hex_fb.hex_c8.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_MetricDisjointSupportOrthogonal
import Definitions.hex_f5.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_CharacterFiniteLevelZeroOfForms
import Definitions.hex_b6.hex_71.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_PSplitT
import Definitions.hex_b2.hex_48.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LatticeInclusionFamilyOf
import Definitions.hex_15.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_BwAValIntegralNonneg
import Definitions.hex_ee.hex_e9.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_PolynomialFunctionFrameTranslate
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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.L2.Forms NumberField Classical Formalism.UG IsDedekindDomain
variable {D : D7} {u : D.what₂.Word}
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.diamond_isometry_at_infinity (Tf : Forms0 D u) (hC : ChiFin0 Tf) (hS : Formalism.MainNotions.product_first_zeroth_parts.admS D u) : DiamondIsometry D u := by sorry
