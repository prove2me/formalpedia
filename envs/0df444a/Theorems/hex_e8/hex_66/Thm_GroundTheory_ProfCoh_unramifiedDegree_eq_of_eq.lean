-- Prove2me | Theorems.hex_e8.hex_66.Thm_GroundTheory_ProfCoh_unramifiedDegree_eq_of_eq
-- name    : GroundTheory.ProfCoh.unramifiedDegree_eq_of_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T18:22:11.647695+00:00
-- url     : https://prove2.me/theorems/e866f935-54f8-55e4-973f-9b0d2037df28
-- title:
--   Prof Coh: unramified Degree eq of eq
-- statement:
--   The Prof Coh construction uses the unramified Degree eq of eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/CupSymbolPrime.lean#L107-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/CupSymbolPrime.lean#L107-L112

import Mathlib
import Definitions.hex_2d.hex_df.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_CupSymbolUnramified
import Definitions.hex_d8.hex_f3.Def_GroundTheory_LocalFields_LocalArtinBaseChange
import Definitions.hex_5d.hex_32.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_CupSymbolPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory IntermediateField GroundTheory.LocalField ValuativeRel
open GroundTheory.LocalField.Abstract GroundTheory.LocalField.Abstract.ProfiniteInteger
attribute [local instance 2000] Rep.hV2 Submodule.module Submodule.Quotient.module
variable {K Ω : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
  [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω] [ValuativeExtension K Ω]

theorem GroundTheory.ProfCoh.unramifiedDegree_eq_of_eq {E₁ E₂ : IntermediateField K Ω} [FiniteDimensional K E₁]
    [FiniteDimensional K E₂] (h : E₁ = E₂) (g₁ : Gal(Ω/E₁)) (g₂ : Gal(Ω/E₂)) (hg : ∀ y, g₁ y = g₂ y) :
    unramifiedDegree E₁ Ω g₁ = unramifiedDegree E₂ Ω g₂ := by sorry
