-- Prove2me | Theorems.hex_ff.hex_af.Thm_GlobalTheory_PDiv_map_multDiag
-- name    : GlobalTheory.PDiv.map_multDiag
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T10:10:28.045428+00:00
-- url     : https://prove2.me/theorems/ffaf8b5b-b00c-5560-b42d-cee461e95655
-- title:
--   PDiv: map mult Diag
-- statement:
--   The PDiv construction uses the map mult Diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsConnectingSumMultDiag.lean#L28-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsConnectingSumMultDiag.lean#L28-L33

import Mathlib
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDatNeZero
import Definitions.hex_84.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BialgebraPullbackTwoConvMulSymmetricCocycle
import Definitions.hex_96.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsConnectingSumMultDiag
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
open TensorProduct Coalgebra Bialgebra CategoryTheory WithConv
open GlobalTheory
open GlobalTheory.PDiv
variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] [Bialgebra R A] [Bialgebra R B]
  [IsCocomm R A] [IsCocomm R B]

theorem GlobalTheory.PDiv.map_multDiag (f : A →ₐc[R] B) (i : ℕ) (c : A ⊗[R] A) :
    f (multDiag R A i c) = multDiag R B i (pullbackTwo f c) := by sorry
