-- Prove2me | Theorems.hex_e7.hex_61.Thm_DiscreteGroups_sglob_LConv_separableSpace_GL
-- name    : DiscreteGroups.sglob.LConv.separableSpace_GL
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:20:03.036432+00:00
-- url     : https://prove2.me/theorems/e761f1cb-15de-5da3-bd82-cdd685765067
-- title:
--   LConv: separable Space GL
-- statement:
--   The LConv construction uses the separable Space GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvUnitOf.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvUnitOf.lean#L20-L23

import Mathlib
import Definitions.hex_48.hex_35.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvCut
import Definitions.hex_cc.hex_fb.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvUnitOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConv

theorem DiscreteGroups.sglob.LConv.separableSpace_GL (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (m : ℕ) : TopologicalSpace.SeparableSpace (GL (Fin m) k) := by sorry
