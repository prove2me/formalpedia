-- Prove2me | Theorems.hex_e6.hex_2e.Thm_GlobalTheory_HermitianSignatureForms_herm_eq
-- name    : GlobalTheory.HermitianSignatureForms.herm_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:09:27.86119+00:00
-- url     : https://prove2.me/theorems/e62e5c53-1054-568e-91a1-6b673ce3bd51
-- title:
--   Hermitian Signature Forms: herm eq
-- statement:
--   The Hermitian Signature Forms construction uses the herm eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NegDefiniteHyperplaneOfSignatureOne.lean#L280-L290
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NegDefiniteHyperplaneOfSignatureOne.lean#L280-L290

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
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.HermitianSignatureForms.herm_eq (G : HTGroup p) (w : InfinitePlace G.F) (β : G.Cˣ) (z : (ℝ ⊗[ℚ] G.C)ˣ) (hz : Triv G ℝ β z 1) :
    herm G w β = (G.psiR w z)ᴴ * G.gram w * G.psiR w z := by sorry
