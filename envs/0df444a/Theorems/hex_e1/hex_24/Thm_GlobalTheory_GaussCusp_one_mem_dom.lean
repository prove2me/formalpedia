-- Prove2me | Theorems.hex_e1.hex_24.Thm_GlobalTheory_GaussCusp_one_mem_dom
-- name    : GlobalTheory.GaussCusp.one_mem_dom
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-24T13:51:18.706564+00:00
-- url     : https://prove2.me/theorems/e124d330-c126-44b4-9879-2f9c1543c2fd
-- title:
--   Gauss Cusp: one mem dom
-- statement:
--   The Gauss Cusp construction uses the one mem dom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/FirstRaisingMemEquivariant.lean#L379-L388
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/FirstRaisingMemEquivariant.lean#L379-L388

import Mathlib
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_56.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_IsIntegralCc
import Definitions.hex_5d.hex_16.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TiledBoundaries_NstatementHypsConsistent
import Definitions.hex_90.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FirstRaisingMemEquivariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD
open ReciprocityTheory.ChartRestriction.G.I2.TiledBoundaries (E4)
open GlobalTheory
open GlobalTheory.GaussCusp
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {ζ : E}

theorem GlobalTheory.GaussCusp.one_mem_dom (hζ : IsPrimitiveRoot ζ 4) :
    (fun _ _ _ => 1 : Frame (data hζ).Ψ 1) ∈ (data hζ).dom := by sorry
