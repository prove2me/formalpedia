-- Prove2me | Theorems.hex_fe.hex_84.Thm_GlobalTheory_TorCls_AtP_exists_idem
-- name    : GlobalTheory.TorCls.AtP.exists_idem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:25:17.803155+00:00
-- url     : https://prove2.me/theorems/fe846101-2b3b-5383-be7d-98be6bcf3074
-- title:
--   At P: exists idem
-- statement:
--   The At P construction uses the exists idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgebraMapQrOneBijective.lean#L189-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgebraMapQrOneBijective.lean#L189-L238

import Mathlib
import Definitions.hex_2b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormGroupToPadicPointsDegreeOneEqUnitaryPoints
import Definitions.hex_65.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapQrOneBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx GlobalTheory.TorCls
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.TorCls GlobalTheory.TorCls.AtP
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.TorCls.AtP.exists_idem (G : HTGroup p) : ∃ e : ℚ_[p] ⊗[ℚ] G.C, (∀ z, e * z = z * e) ∧ e * e = e ∧
    (starT G.star ℚ_[p] e).unop = 1 - e := by sorry
