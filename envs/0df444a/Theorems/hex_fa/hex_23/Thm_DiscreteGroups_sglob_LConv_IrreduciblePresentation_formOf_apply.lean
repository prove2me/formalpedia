-- Prove2me | Theorems.hex_fa.hex_23.Thm_DiscreteGroups_sglob_LConv_IrreduciblePresentation_formOf_apply
-- name    : DiscreteGroups.sglob.LConv.IrreduciblePresentation.formOf_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:27:46.616425+00:00
-- url     : https://prove2.me/theorems/fa234ec9-6549-5abb-8b6e-a9b68b7f9d96
-- title:
--   Irreducible Presentation: form Of apply
-- statement:
--   The Irreducible Presentation construction uses the form Of apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvIrrComm.lean#L24-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvIrrComm.lean#L24-L25

import Definitions.hex_ce.hex_58.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvIrrPre
import Definitions.hex_84.hex_f5.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvIrrComm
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
variable {M : Type} [AddCommGroup M] [Module ℂ M] (B : M →ₗ⋆[ℂ] M →ₗ[ℂ] ℂ) (hB : IsPsd B)

theorem DiscreteGroups.sglob.LConv.IrreduciblePresentation.formOf_apply (S : Hs B hB →L[ℂ] Hs B hB) (x y : M) :
    formOf B hB S x y = ⟪iota B hB x, S (iota B hB y)⟫_ℂ := by sorry
