-- Prove2me | Theorems.hex_fb.hex_8e.Thm_GlobalTheory_HypPair_slU_val
-- name    : GlobalTheory.HypPair.slU_val
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T00:33:28.670349+00:00
-- url     : https://prove2.me/theorems/fb8e87f1-b789-558e-8630-25416e24c09e
-- title:
--   Hyp Pair: sl U val
-- statement:
--   The Hyp Pair construction uses the sl U val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsLocallyConstantLinOm.lean#L86-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsLocallyConstantLinOm.lean#L86-L87

import Mathlib
import Definitions.hex_48.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecMapApply
import Definitions.hex_5d.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCoinvQuotEmpty
import Definitions.hex_4e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocallyConstantSplitOm
import Definitions.hex_9c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagCoIsotropic
import Definitions.hex_0a.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StoneVonNeumannSchwartzBruhatAnyCharacter
import Definitions.hex_e3.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantLinOm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.WeilM GlobalTheory.LinPair MeasureTheory Matrix ValuativeRel Filter
open scoped Topology
open GlobalTheory GlobalTheory.HypPair
variable {k E : Type} [Field k] [Field E] [Algebra k E] {c : E →ₐ[k] E}

theorem GlobalTheory.HypPair.slU_val (x y z t : E) (hx : c x = x) (hy : c y = y) (hz : c z = z) (ht : c t = t) (h : x * t - y * z = 1) :
    ((slU x y z t hx hy hz ht h : GL (Fin 2) E) : Matrix (Fin 2) (Fin 2) E) = !![x, y; z, t] := by sorry
