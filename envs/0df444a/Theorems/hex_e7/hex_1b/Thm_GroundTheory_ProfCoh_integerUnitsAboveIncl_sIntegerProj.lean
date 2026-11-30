-- Prove2me | Theorems.hex_e7.hex_1b.Thm_GroundTheory_ProfCoh_integerUnitsAboveIncl_sIntegerProj
-- name    : GroundTheory.ProfCoh.integerUnitsAboveIncl_sIntegerProj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:01:10.880274+00:00
-- url     : https://prove2.me/theorems/e71b90d4-05d1-5598-861d-81c2b59ca02f
-- title:
--   Prof Coh: integer Units Above Incl s Integer Proj
-- statement:
--   The Prof Coh construction uses the integer Units Above Incl s Integer Proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleCohomology/SDecomposition.lean#L105-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleCohomology/SDecomposition.lean#L105-L109

import Mathlib
import Definitions.hex_cc.hex_8b.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_Decomposition
import Definitions.hex_f4.hex_24.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_Infinite
import Definitions.hex_af.hex_40.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_Integral
import Definitions.hex_32.hex_f8.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_ExistsSIdelesCohomologyEqZero
import Definitions.hex_3d.hex_96.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_SDecomposition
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
open CategoryTheory Limits IsDedekindDomain NumberField GroundTheory.Global GroundTheory.Global.IdeleGroup
  GroundTheory.Global.SemiLocal GroundTheory.Global.AdeleBaseChange
universe u
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  (S : Finset (HeightOneSpectrum (𝓞 K)))

theorem GroundTheory.ProfCoh.integerUnitsAboveIncl_sIntegerProj (v : ↥(S : Set (HeightOneSpectrum (𝓞 K)))ᶜ)
    (a : ↥(sIdelesSubmodule K L S)) :
    integerUnitsAboveIncl v.1 (fun w => ((sIntegerProj S v).hom a w).toMul) =
      finiteProjAbove v.1 a.1.toMul := by sorry
