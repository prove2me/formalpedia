-- Prove2me | Theorems.hex_ef.hex_03.Thm_GlobalTheory_CompanionTheory_GE_Unit_statement_top
-- name    : GlobalTheory.CompanionTheory.GE.Unit.statement_top
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T21:00:57.479763+00:00
-- url     : https://prove2.me/theorems/ef03d8e4-6c09-5c0d-b608-d4534dc46d33
-- title:
--   Unit: statement top
-- statement:
--   The Unit construction uses the statement top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormalExistenceTopIdeal.lean#L17-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormalExistenceTopIdeal.lean#L17-L24

import Mathlib
import Definitions.hex_b2.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowSubSuccLe
import Definitions.hex_1b.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectLeIffAffineSections
import Definitions.hex_48.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalExistenceTopIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.Unit

theorem GlobalTheory.CompanionTheory.GE.Unit.statement_top {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A) {X : Scheme.{0}}
    [X.Over (Spec (.of A))] : Statement I (⊤ : X.IdealSheafData) := by sorry
