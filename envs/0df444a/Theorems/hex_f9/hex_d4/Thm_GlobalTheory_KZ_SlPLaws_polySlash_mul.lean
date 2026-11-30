-- Prove2me | Theorems.hex_f9.hex_d4.Thm_GlobalTheory_KZ_SlPLaws_polySlash_mul
-- name    : GlobalTheory.KZ.SlPLaws.polySlash_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:41:24.429296+00:00
-- url     : https://prove2.me/theorems/f9d4593e-cd61-4bb2-b7f9-37589543e03b
-- title:
--   Sl PLaws: poly Slash mul
-- statement:
--   The Sl PLaws construction uses the poly Slash mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TwoVarPolySubstMatrixBasicLaws.lean#L16-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TwoVarPolySubstMatrixBasicLaws.lean#L16-L25

import Mathlib
import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_dd.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TwoVarPolySubstMatrixBasicLaws
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.KZ.H3 Matrix
open scoped MatrixGroups TensorProduct
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.SlPLaws
open MvPolynomial
variable {R : Type} [CommRing R]

theorem GlobalTheory.KZ.SlPLaws.polySlash_mul (m m' : Matrix (Fin 2) (Fin 2) ℤ) (p : MvPolynomial (Fin 2) R) :
    slP (m * m') p = slP m' (slP m p) := by sorry
