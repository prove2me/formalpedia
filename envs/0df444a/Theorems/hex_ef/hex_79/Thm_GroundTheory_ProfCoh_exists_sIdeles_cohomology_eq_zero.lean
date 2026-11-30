-- Prove2me | Theorems.hex_ef.hex_79.Thm_GroundTheory_ProfCoh_exists_sIdeles_cohomology_eq_zero
-- name    : GroundTheory.ProfCoh.exists_sIdeles_cohomology_eq_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:29:44.294975+00:00
-- url     : https://prove2.me/theorems/ef79fc3b-84e9-4aa1-b4c7-6d9bbdd02788
-- title:
--   Prof Coh: exists s Ideles cohomology eq zero
-- statement:
--   The Prof Coh construction uses the exists s Ideles cohomology eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleCohomology/ExistsSIdelesCohomologyEqZero.lean#L70-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleCohomology/ExistsSIdelesCohomologyEqZero.lean#L70-L80

import Mathlib
import Definitions.hex_f2.hex_11.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_Galois
import Definitions.hex_82.hex_5c.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Action
import Definitions.hex_74.hex_30.Def_GroundTheory_ProfiniteCohomology_ColimitUnion
import Definitions.hex_32.hex_f8.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_ExistsSIdelesCohomologyEqZero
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
open CategoryTheory IsDedekindDomain NumberField GroundTheory.Global GroundTheory.Global.IdeleGroup
  GroundTheory.Global.AdeleBaseChange
variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
variable [IsGalois K L]

theorem GroundTheory.ProfCoh.exists_sIdeles_cohomology_eq_zero (n : ℕ) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (y : cohomology ((ideleRep K L).subrepresentation (sIdelesSubmodule K L S)
      (sIdelesSubmodule_stable K L S)) n)
    (hy : (cohomologyMap (Rep.subtype (ideleRep K L) (sIdelesSubmodule K L S)
      (sIdelesSubmodule_stable K L S)) n).hom y = 0) :
    ∃ (T : Finset (HeightOneSpectrum (𝓞 K))) (h : S ≤ T),
      (cohomologyMap (subrepInclusion (ideleRep K L) (sIdelesSubmodule K L)
        (sIdelesSubmodule_mono K L) (sIdelesSubmodule_stable K L) h) n).hom y = 0 := by sorry
