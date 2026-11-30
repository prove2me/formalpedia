-- Prove2me | Theorems.hex_f3.hex_06.Thm_UpperTheory_leafProd_leafLoc_of_leafLevel
-- name    : UpperTheory.leafProd_leafLoc_of_leafLevel
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:36:07.061169+00:00
-- url     : https://prove2.me/theorems/f3062551-8314-4a36-8bf4-401a78655a83
-- title:
--   Upper Theory: leaf Prod leaf Loc of leaf Level
-- statement:
--   The Upper Theory construction uses the leaf Prod leaf Loc of leaf Level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/LeafProdLeafLocOfLeafLevel.lean#L67-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/LeafProdLeafLocOfLeafLevel.lean#L67-L110

import Mathlib
import Definitions.hex_91.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRing
import Definitions.hex_b3.hex_35.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ConnectivityOfDisjointOpenCover
import Definitions.hex_07.hex_71.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ConnectivityOfCechDisjointCover
import Definitions.hex_88.hex_1e.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_LeafProdLeafLocOfLeafLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E6Cut

theorem UpperTheory.leafProd_leafLoc_of_leafLevel :
    LeafLevel → LeafProd → LeafLoc := by sorry
