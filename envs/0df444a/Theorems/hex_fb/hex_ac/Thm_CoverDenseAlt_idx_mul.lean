-- Prove2me | Theorems.hex_fb.hex_ac.Thm_CoverDenseAlt_idx_mul
-- name    : CoverDenseAlt.idx_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:42:27.568784+00:00
-- url     : https://prove2.me/theorems/fbacf0ab-da83-5b35-98a8-694faeff3b7d
-- title:
--   Cover Dense Alt: idx mul
-- statement:
--   The Cover Dense Alt construction uses the idx mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/SpanLeOfMem.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/SpanLeOfMem.lean#L18-L19

import Definitions.hex_6d.hex_51.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsOrthFull
import Definitions.hex_00.hex_eb.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_SpanLeOfMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.Heights₂.Heights NumberField TensorProduct ComplexAt GlobalTheory.CompanionTheory.Ar Matrix
open scoped BigOperators ComplexOrder
open CoverDenseAlt
variable {K : Type} [Field K] [NumberField K]
variable {R M : Type} [Ring R] [AddCommGroup M] [Module R M]

theorem CoverDenseAlt.idx_mul {N F G : Submodule R M} (h1 : N ≤ F) (h2 : F ≤ G) : idx N F * idx F G = idx N G := by sorry
