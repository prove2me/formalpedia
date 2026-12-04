-- Prove2me | Theorems.hex_ed.hex_b2.Thm_GroundTheory_ProfCoh_unramifiedInv_cupCharClass
-- name    : GroundTheory.ProfCoh.unramifiedInv_cupCharClass
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:59:04.859975+00:00
-- url     : https://prove2.me/theorems/edb23c1d-6590-5f92-acea-d19ad8aa0597
-- title:
--   Prof Coh: unramified Inv cup Char Class
-- statement:
--   The Prof Coh construction uses the unramified Inv cup Char Class property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/CupSymbolUnramified.lean#L31-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/CupSymbolUnramified.lean#L31-L48

import Mathlib
import Definitions.hex_29.hex_e6.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_CupSymbolDefs
import Definitions.hex_e0.hex_da.Def_GroundTheory_ProfiniteCohomology_CyclicCupBrauer
import Definitions.hex_2d.hex_14.Def_GroundTheory_ProfiniteCohomology_CyclicCup
import Definitions.hex_25.hex_56.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_ExistsEqNsmulOfProjEqZero
import Definitions.hex_2d.hex_df.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_CupSymbolUnramified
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
open CategoryTheory IntermediateField GroundTheory.LocalField ValuativeRel groupCohomology
open GroundTheory.LocalField.Abstract GroundTheory.LocalField.Abstract.ProfiniteInteger
attribute [local instance 2000] Rep.hV2 Submodule.module Submodule.Quotient.module
variable (K L : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L] [IsUnramified K L]

theorem GroundTheory.ProfCoh.unramifiedInv_cupCharClass (χ : Additive Gal(L/K) →+ AddCircle (1 : ℚ))
    (a : (galUnitsZ K L).ρ.invariants) :
    unramifiedInv K L ((cupCharClass (galUnitsZ K L) χ).hom a) =
      QZ.toAddCircle.symm (ord ((Additive.toMul (a : Additive Lˣ) : Lˣ) : L) •
        χ (Additive.ofMul (frob K L))) := by sorry
