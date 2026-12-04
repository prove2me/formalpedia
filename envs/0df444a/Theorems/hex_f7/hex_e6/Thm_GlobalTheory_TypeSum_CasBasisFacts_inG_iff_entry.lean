-- Prove2me | Theorems.hex_f7.hex_e6.Thm_GlobalTheory_TypeSum_CasBasisFacts_inG_iff_entry
-- name    : GlobalTheory.TypeSum.CasBasisFacts.inG_iff_entry
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:04:21.937985+00:00
-- url     : https://prove2.me/theorems/f7e6c042-785e-55bb-b032-caa5e11d11d6
-- title:
--   Cas Basis Facts: in G iff entry
-- statement:
--   The Cas Basis Facts construction uses the in G iff entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/IndefiniteUnitaryLieOrthonormalBasesProps.lean#L10-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/IndefiniteUnitaryLieOrthonormalBasesProps.lean#L10-L20

import Mathlib
import Definitions.hex_2d.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_InvSqrtTwo
import Definitions.hex_42.hex_60.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IndefiniteUnitaryLieOrthonormalBasesProps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum GlobalTheory.TypeSum.CasBasis GlobalTheory.LowTypeDetermined
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.TypeSum GlobalTheory.TypeSum.CasBasisFacts
variable {n : ℕ}

theorem GlobalTheory.TypeSum.CasBasisFacts.inG_iff_entry (ε : Fin n → Bool) (X : Matrix (Fin n) (Fin n) ℂ) :
    inG ε X ↔ ∀ i j, star (X j i) * (if ε j = true then (1:ℂ) else -1) +
      (if ε i = true then (1:ℂ) else -1) * X i j = 0 := by sorry
