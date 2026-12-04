-- Prove2me | Theorems.hex_f8.hex_cf.Thm_GroundTheory_ProfCoh_limitCohomologyEquiv_levelInfl
-- name    : GroundTheory.ProfCoh.limitCohomologyEquiv_levelInfl
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T13:12:17.090479+00:00
-- url     : https://prove2.me/theorems/f8cff722-2258-5fe9-a4e3-32060ac9664b
-- title:
--   Prof Coh: limit Cohomology Equiv level Infl
-- statement:
--   The Prof Coh construction uses the limit Cohomology Equiv level Infl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleLimits/Assembly.lean#L189-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleLimits/Assembly.lean#L189-L194

import Mathlib
import Definitions.hex_84.hex_36.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_LevelsColimit
import Definitions.hex_e5.hex_c9.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_LevelsTrans
import Definitions.hex_63.hex_f2.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_Assembly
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
open CategoryTheory NumberField GroundTheory.Global FiniteSubfield IdeleLimit DirectSum
noncomputable section
variable {K : FiniteSubfield} (n : ℕ)
attribute [instance] LevelDecomposition.grp
attribute [instance] LocalLimit.grp
variable {n} (D : LevelDecomposition K n) (T : LocalLimit D) (hn : 1 ≤ n)

theorem GroundTheory.ProfCoh.limitCohomologyEquiv_levelInfl (p : GLevel K) (y : cohomology (ideleRep K.1 p.1.1) n)
    (v : Place K.1) :
    limitCohomologyEquiv D T hn ((levelInfl K p.1 n).hom y) v =
      T.infl v p (D.e v p ((cohomologyMap (placeProj v) n).hom y)) := by sorry
