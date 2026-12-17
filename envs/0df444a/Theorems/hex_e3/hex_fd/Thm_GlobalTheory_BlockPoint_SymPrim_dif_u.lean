-- Prove2me | Theorems.hex_e3.hex_fd.Thm_GlobalTheory_BlockPoint_SymPrim_dif_u
-- name    : GlobalTheory.BlockPoint.SymPrim.dif_u
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:40:35.878278+00:00
-- url     : https://prove2.me/theorems/e3fd7bd1-dea2-518d-b5a0-592ad0ea3e81
-- title:
--   Sym Prim: dif u
-- statement:
--   The Sym Prim construction uses the dif u property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SwapPolynomialHomogeneous.lean#L61-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SwapPolynomialHomogeneous.lean#L61-L63

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_16.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OddHarmZero
import Definitions.hex_2c.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapPolynomialHomogeneous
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
open MvPolynomial GlobalTheory.CovTest GlobalTheory.ArInt GlobalTheory.BlockPoint
open GlobalTheory GlobalTheory.BlockPoint GlobalTheory.BlockPoint.SymPrim
variable {κ : Type} [DecidableEq κ]

theorem GlobalTheory.BlockPoint.SymPrim.dif_u (x y : κ) (hxy : x ≠ y) : dif x y (X y - X x) = 2 := by sorry
