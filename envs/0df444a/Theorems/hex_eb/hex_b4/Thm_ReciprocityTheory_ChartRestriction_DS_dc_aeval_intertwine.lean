-- Prove2me | Theorems.hex_eb.hex_b4.Thm_ReciprocityTheory_ChartRestriction_DS_dc_aeval_intertwine
-- name    : ReciprocityTheory.ChartRestriction.DS.dc_aeval_intertwine
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T15:30:45.44462+00:00
-- url     : https://prove2.me/theorems/ebb44961-47e1-526f-8167-1c3ce2ad51c9
-- title:
--   DS: dc aeval intertwine
-- statement:
--   The DS construction uses the dc aeval intertwine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/DecompC.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/DecompC.lean#L12-L15

import Definitions.hex_73.hex_b6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_DecompB
import Definitions.hex_d4.hex_d7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DcAevalIntertwine
import Definitions.hex_5d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_DecompC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool}

theorem ReciprocityTheory.ChartRestriction.DS.dc_aeval_intertwine {Y Z : Type*} [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]
    (ψ : Y →ₗ[ℂ] Z) (A : Module.End ℂ Y) (B : Module.End ℂ Z) (h : ∀ y, ψ (A y) = B (ψ y)) (p : ℂ[X])
    (y : Y) : ψ (aeval A p y) = aeval B p (ψ y) := by sorry
