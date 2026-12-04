-- Prove2me | Theorems.hex_ea.hex_a5.Thm_GlobalTheory_CompanionTheory_MoveCell_finite_bad_scalar
-- name    : GlobalTheory.CompanionTheory.MoveCell.finite_bad_scalar
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T17:01:29.922924+00:00
-- url     : https://prove2.me/theorems/eaa5b0ef-69df-5ac9-9af6-2b118cd1d43e
-- title:
--   Move Cell: finite bad scalar
-- statement:
--   The Move Cell construction uses the finite bad scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteBadScalar.lean#L35-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteBadScalar.lean#L35-L43

import Mathlib
import Definitions.hex_29.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_HermitianCellMeasures_CellDefs
import Definitions.hex_75.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOfComps
import Definitions.hex_ef.hex_a9.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_NormOne
import Definitions.hex_32.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteBadScalar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MoveCell
open Matrix Polynomial
variable {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.CompanionTheory.MoveCell.finite_bad_scalar {Ω : Type} [Field Ω] (a : Matrix n n Ω) :
    {x : Ω | (a + x • (1 : Matrix n n Ω)).det = 0}.Finite := by sorry
