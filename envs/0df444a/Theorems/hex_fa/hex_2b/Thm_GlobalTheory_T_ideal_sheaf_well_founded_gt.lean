-- Prove2me | Theorems.hex_fa.hex_2b.Thm_GlobalTheory_T_ideal_sheaf_well_founded_gt
-- name    : GlobalTheory.T.ideal_sheaf_well_founded_gt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T23:12:17.475489+00:00
-- url     : https://prove2.me/theorems/fa2bf094-4b68-5885-82b7-c97717912b2b
-- title:
--   T: ideal sheaf well founded gt
-- statement:
--   The T construction uses the ideal sheaf well founded gt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IdealSheafWellFoundedGtStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IdealSheafWellFoundedGtStatement.lean#L6-L7

import Mathlib
import Definitions.hex_03.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdealSheafWellFoundedGt
import Definitions.hex_b2.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowSubSuccLe
import Definitions.hex_62.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdealSheafWellFoundedGtStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.ideal_sheaf_well_founded_gt : ∀ {X : Scheme.{0}} [IsNoetherian X], WellFoundedGT X.IdealSheafData := by sorry
