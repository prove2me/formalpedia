-- Prove2me | Theorems.hex_e9.hex_95.Thm_GlobalTheory_CompanionTheory_TransposeInverse_ti_mul
-- name    : GlobalTheory.CompanionTheory.TransposeInverse.ti_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:16:23.46865+00:00
-- url     : https://prove2.me/theorems/e995ec07-b7a3-5138-ae64-9fdae20be4bc
-- title:
--   Transpose Inverse: ti mul
-- statement:
--   The Transpose Inverse construction uses the ti mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TransposeInverseLocal.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TransposeInverseLocal.lean#L15-L19

import Mathlib
import Definitions.hex_ca.hex_2e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_BaseChangeAssembly
import Definitions.hex_75.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TransposeInverseLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TransposeInverse
open Ad3.R (G2 dia2 LInv)

theorem GlobalTheory.CompanionTheory.TransposeInverse.ti_mul {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n] (a b : GL n R) :
    ti (a * b) = ti a * ti b := by sorry
