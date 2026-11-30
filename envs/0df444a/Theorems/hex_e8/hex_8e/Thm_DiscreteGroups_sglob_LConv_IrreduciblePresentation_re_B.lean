-- Prove2me | Theorems.hex_e8.hex_8e.Thm_DiscreteGroups_sglob_LConv_IrreduciblePresentation_re_B
-- name    : DiscreteGroups.sglob.LConv.IrreduciblePresentation.re_B
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:19:44.094791+00:00
-- url     : https://prove2.me/theorems/e88e995e-d5d1-546f-a437-ac2ffbfb7762
-- title:
--   Irreducible Presentation: re B
-- statement:
--   The Irreducible Presentation construction uses the re B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvIrrPre.lean#L40-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvIrrPre.lean#L40-L43

import Definitions.hex_48.hex_35.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvCut
import Definitions.hex_ce.hex_58.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvIrrPre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
open UniformSpace
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConv DiscreteGroups.sglob.LConv.IrreduciblePresentation
variable {M : Type} [AddCommGroup M] [Module ℂ M]
variable (B : M →ₗ⋆[ℂ] M →ₗ[ℂ] ℂ) (hB : IsPsd B)

theorem DiscreteGroups.sglob.LConv.IrreduciblePresentation.re_B (x : M) : (B x x).re = ‖iota B hB x‖ ^ 2 := by sorry
