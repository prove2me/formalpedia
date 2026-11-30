-- Prove2me | Theorems.hex_e3.hex_59.Thm_GlobalTheory_HermitianSignatureForms_eig_ne
-- name    : GlobalTheory.HermitianSignatureForms.eig_ne
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:08:28.775119+00:00
-- url     : https://prove2.me/theorems/e35948a2-2b3b-583f-b7ad-ac2868df8b94
-- title:
--   Hermitian Signature Forms: eig ne
-- statement:
--   The Hermitian Signature Forms construction uses the eig ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NegDefiniteHyperplaneOfSignatureOne.lean#L198-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NegDefiniteHyperplaneOfSignatureOne.lean#L198-L201

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_10.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegDefiniteHyperplaneOfSignatureOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.LKCx
open scoped TensorProduct
open GlobalTheory GlobalTheory.HermitianSignatureForms
variable {n : ℕ}

theorem GlobalTheory.HermitianSignatureForms.eig_ne {h : Matrix (Fin n) (Fin n) ℂ} (hh : h.IsHermitian) (hd : h.det ≠ 0) (i : Fin n) :
    hh.eigenvalues i ≠ 0 := by sorry
