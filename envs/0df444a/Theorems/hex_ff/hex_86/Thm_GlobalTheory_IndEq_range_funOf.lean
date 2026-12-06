-- Prove2me | Theorems.hex_ff.hex_86.Thm_GlobalTheory_IndEq_range_funOf
-- name    : GlobalTheory.IndEq.range_funOf
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:03:48.7824+00:00
-- url     : https://prove2.me/theorems/ff86fa0d-8837-5b52-8695-4ea847cd213c
-- title:
--   Ind Eq: range fun Of
-- statement:
--   The Ind Eq construction uses the range fun Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InducedTwoBlockEquiv.lean#L44-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InducedTwoBlockEquiv.lean#L44-L83

import Mathlib
import Definitions.hex_b1.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinePlace
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_e8.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedTwoBlockEquiv
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.LeviBlockExponent GlobalTheory.CuspBlock GlobalTheory.JacLineSplit GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.KSplit
open GlobalTheory GlobalTheory.IndEq
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.IndEq.range_funOf (b : Fin 2 → ℕ) (χ : Fin 2 → kˣ →* ℂˣ) :
    LinearMap.range (funOf b χ) = indSp (b 0) (b 1) (χ 0) (χ 1) := by sorry
