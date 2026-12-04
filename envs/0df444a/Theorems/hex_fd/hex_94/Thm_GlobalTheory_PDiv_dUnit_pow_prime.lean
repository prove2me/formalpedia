-- Prove2me | Theorems.hex_fd.hex_94.Thm_GlobalTheory_PDiv_dUnit_pow_prime
-- name    : GlobalTheory.PDiv.dUnit_pow_prime
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T11:07:08.433901+00:00
-- url     : https://prove2.me/theorems/fd9404b5-fba4-50a2-a2ae-ff66c44e89ee
-- title:
--   PDiv: d Unit pow prime
-- statement:
--   The PDiv construction uses the d Unit pow prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RigExtMapRelFrobCompRigOfOmega.lean#L27-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RigExtMapRelFrobCompRigOfOmega.lean#L27-L39

import Mathlib
import Definitions.hex_f6.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobTwistBaseChangeHomApp
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open TensorProduct Coalgebra Bialgebra WithConv CategoryTheory
open GlobalTheory
open GlobalTheory.PDiv
variable {p : ℕ} [hp : Fact p.Prime] {R A : Type} [CommRing R] [CommRing A]
variable [Bialgebra R A]

theorem GlobalTheory.PDiv.dUnit_pow_prime (h : (p : R) = 0) (a : A) : dUnit R (a ^ p) = 0 := by sorry
