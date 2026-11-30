-- Prove2me | Theorems.hex_fd.hex_51.Thm_GlobalTheory_KZ_SlPLaws_eval_slP
-- name    : GlobalTheory.KZ.SlPLaws.eval_slP
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:40:13.64623+00:00
-- url     : https://prove2.me/theorems/fd51213f-1a6e-461f-a634-7ba03a29566e
-- title:
--   Sl PLaws: eval sl P
-- statement:
--   The Sl PLaws construction uses the eval sl P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TwoVarPolySubstMatrixBasicLaws.lean#L43-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TwoVarPolySubstMatrixBasicLaws.lean#L43-L50

import Mathlib
import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_dd.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TwoVarPolySubstMatrixBasicLaws
import Theorems.hex_39.hex_ec.Thm_GlobalTheory_KZ_Betti_eval_slP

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

theorem GlobalTheory.KZ.SlPLaws.eval_slP (m : Matrix (Fin 2) (Fin 2) ℤ) (u : Fin 2 → R) (p : MvPolynomial (Fin 2) R) :
    eval u (slP m p) = eval (m.map (Int.castRingHom R) *ᵥ u) p := by sorry
