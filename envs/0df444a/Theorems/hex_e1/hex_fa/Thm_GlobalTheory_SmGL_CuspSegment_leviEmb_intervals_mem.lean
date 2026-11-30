-- Prove2me | Theorems.hex_e1.hex_fa.Thm_GlobalTheory_SmGL_CuspSegment_leviEmb_intervals_mem
-- name    : GlobalTheory.SmGL.CuspSegment.leviEmb_intervals_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:23:39.882496+00:00
-- url     : https://prove2.me/theorems/e1fabbe0-2e16-55bb-a0eb-34799d19ae47
-- title:
--   Cusp Segment: levi Emb intervals mem
-- statement:
--   The Cusp Segment construction uses the levi Emb intervals mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SubsingletonBorelJacquetOfCuspidalSegmentJacquet.lean#L45-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SubsingletonBorelJacquetOfCuspidalSegmentJacquet.lean#L45-L57

import Mathlib
import Definitions.hex_e8.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InstAddCommGroupTwo
import Definitions.hex_11.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubsingletonJacquetOfPerm
import Definitions.hex_85.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubsingletonBorelJacquetOfCuspidalSegmentJacquet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SmGL.Exponents ValuativeRel
open scoped TensorProduct
open GlobalTheory GlobalTheory.SmGL GlobalTheory.SmGL.CuspSegment
variable {R : Type} [CommRing R]

theorem GlobalTheory.SmGL.CuspSegment.leviEmb_intervals_mem {l d : ℕ} (g : Levi R fun _ : Fin l => Fin d)
    (hg : ∀ a, g a ∈ unipB R (Fin d)) : leviEmb R (intervals l d) g ∈ unipB R (Fin (l * d)) := by sorry
