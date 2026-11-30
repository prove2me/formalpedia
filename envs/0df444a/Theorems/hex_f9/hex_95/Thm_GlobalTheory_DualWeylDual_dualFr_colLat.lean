-- Prove2me | Theorems.hex_f9.hex_95.Thm_GlobalTheory_DualWeylDual_dualFr_colLat
-- name    : GlobalTheory.DualWeylDual.dualFr_colLat
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:55:53.723937+00:00
-- url     : https://prove2.me/theorems/f9950301-25dd-5fcd-9173-0fc834aee3d4
-- title:
--   Dual Weyl Dual: dual Fr col Lat
-- statement:
--   The Dual Weyl Dual construction uses the dual Fr col Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsSmulMemOfLeLocP.lean#L39-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsSmulMemOfLeLocP.lean#L39-L60

import Mathlib
import Definitions.hex_5d.hex_55.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsUnitaryMulTriangular
import Definitions.hex_51.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSmulMemOfLeLocP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.DualWeyl MvPolynomial NumberField IsDedekindDomain
open Formalism.L2.DIV (colLat IsBasisAt dualFr)
open Formalism.HermitianLatticesTheory (localization₂)
open scoped Matrix
open GlobalTheory GlobalTheory.DualWeylDual
variable {K : Type} [Field K] {N : ℕ}

theorem GlobalTheory.DualWeylDual.dualFr_colLat (B : GL (Fin N) K) : dualFr (colLat B) = colLat (Formalism.BasicNotions.inside₂ K N B) := by sorry
