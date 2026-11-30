-- Prove2me | Theorems.hex_ed.hex_e4.Thm_GlobalTheory_Col_Interp_cyc_succ
-- name    : GlobalTheory.Col.Interp.cyc_succ
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:36:20.693694+00:00
-- url     : https://prove2.me/theorems/ede45ce8-3df4-5a58-af6d-c5860d7e3bb0
-- title:
--   Interp: cyc succ
-- statement:
--   The Interp construction uses the cyc succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/XMulMemSpanOfColemanLevels.lean#L23-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/XMulMemSpanOfColemanLevels.lean#L23-L27

import Definitions.hex_c2.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CyclotomicDvdExpandOfCoprime
import Definitions.hex_3c.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_XMulMemSpanOfColemanLevels
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.Col PowerSeries
open GlobalTheory GlobalTheory.Col GlobalTheory.Col.Interp
variable {R : Type} [CommRing R]

theorem GlobalTheory.Col.Interp.cyc_succ (p n : ℕ) (hp : p.Prime) :
    cyc R p (n + 1) = ∑ i ∈ Finset.range p, ((1 + X : PowerSeries R) ^ (p ^ n)) ^ i := by sorry
