-- Prove2me | Theorems.hex_ea.hex_73.Thm_Formalism_L2_Col_ocbS_sum_pi_fiber
-- name    : Formalism.L2.Col.ocbS_sum_pi_fiber
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:33:21.521062+00:00
-- url     : https://prove2.me/theorems/ea73a9b9-6a71-5821-845b-26b5c3dc97d7
-- title:
--   Col: ocb S sum pi fiber
-- statement:
--   The Col construction uses the ocb S sum pi fiber property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FirstUnfoldingEqZeroOfNotIntegral.lean#L184-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FirstUnfoldingEqZeroOfNotIntegral.lean#L184-L206

import Definitions.hex_9d.hex_90.Def_Formalism_LocalToGlobal_Columns_OcbBEntEntB
import Definitions.hex_b1.hex_ff.Def_Formalism_LocalToGlobal_Columns_FirstUnfoldingEqZeroOfNotIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV

theorem Formalism.L2.Col.ocbS_sum_pi_fiber {ι α β M : Type} [Fintype ι] [DecidableEq ι] [DecidableEq α] [Fintype β] [DecidableEq β]
    [CommSemiring M] (V : ι → Finset α) (r : ι → α → β) (W : (ι → β) → M) :
    ∑ t ∈ Fintype.piFinset V, W (fun i => r i (t i)) =
      ∑ ω : ι → β, W ω * ∏ i, (((V i).filter (fun a => r i a = ω i)).card : M) := by sorry
