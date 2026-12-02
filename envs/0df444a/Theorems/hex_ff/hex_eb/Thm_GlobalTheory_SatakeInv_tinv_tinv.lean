-- Prove2me | Theorems.hex_ff.hex_eb.Thm_GlobalTheory_SatakeInv_tinv_tinv
-- name    : GlobalTheory.SatakeInv.tinv_tinv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T09:37:49.536795+00:00
-- url     : https://prove2.me/theorems/ffebfa4d-7aca-5b8a-a5e6-4707bc4eef27
-- title:
--   Satake Inv: tinv tinv
-- statement:
--   The Satake Inv construction uses the tinv tinv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/EsymmInvMulEsymmCard.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/EsymmInvMulEsymmCard.lean#L27-L29

import Mathlib
import Definitions.hex_fb.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RpowNegLeNormOfComponent
import Definitions.hex_51.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EsymmInvMulEsymmCard
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SatakeInv
open Matrix
variable {K : Type} [Field K] {r : ℕ}

theorem GlobalTheory.SatakeInv.tinv_tinv (g : GL (Fin r) K) : tinv (tinv g) = g := by sorry
