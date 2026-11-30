-- Prove2me | Theorems.hex_eb.hex_df.Thm_GlobalTheory_ChowHt_Associativity_ringKrullDim_quotient_mono
-- name    : GlobalTheory.ChowHt.Associativity.ringKrullDim_quotient_mono
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:03:51.362584+00:00
-- url     : https://prove2.me/theorems/ebdf0d95-7571-4796-a507-9893eed2a6c6
-- title:
--   Associativity: ring Krull Dim quotient mono
-- statement:
--   The Associativity construction uses the ring Krull Dim quotient mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HilbertDegreeEqSumOverComponents.lean#L156-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HilbertDegreeEqSumOverComponents.lean#L156-L158

import Mathlib
import Definitions.hex_bb.hex_20.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsMultiHomogeneousFixFirstBlock_b3ed944b577456bc
import Definitions.hex_c3.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertDegreeEqSumOverComponents
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open MvPolynomial GlobalTheory.ChowHt
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.ChowHt GlobalTheory.ChowHt.Associativity
variable {k : Type} [Field k] {N : ℕ}
local notation "S" => MvPolynomial (Fin N) k

theorem GlobalTheory.ChowHt.Associativity.ringKrullDim_quotient_mono {I J : Ideal S} (h : I ≤ J) :
    ringKrullDim (S ⧸ J) ≤ ringKrullDim (S ⧸ I) := by sorry
