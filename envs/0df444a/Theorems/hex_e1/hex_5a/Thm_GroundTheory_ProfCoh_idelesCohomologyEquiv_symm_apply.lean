-- Prove2me | Theorems.hex_e1.hex_5a.Thm_GroundTheory_ProfCoh_idelesCohomologyEquiv_symm_apply
-- name    : GroundTheory.ProfCoh.idelesCohomologyEquiv_symm_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T17:28:48.863963+00:00
-- url     : https://prove2.me/theorems/e15afac2-6cf3-5ad9-b809-b7929c630d35
-- title:
--   Prof Coh: ideles Cohomology Equiv symm apply
-- statement:
--   The Prof Coh construction uses the ideles Cohomology Equiv symm apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleCohomology.lean#L203-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleCohomology.lean#L203-L207

import Mathlib
import Definitions.hex_3d.hex_96.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_SDecomposition
import Definitions.hex_f8.hex_59.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_Decompose
import Definitions.hex_25.hex_8f.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_Ramified
import Definitions.hex_f0.hex_89.Def_GroundTheory_GlobalFields_KummerTheory_Splitting
import Definitions.hex_ad.hex_77.Def_GroundTheory_GlobalFields_KummerTheory_SplittingInfinite
import Definitions.hex_01.hex_80.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_LongExactSequence
import Definitions.hex_3e.hex_91.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology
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
  GroundTheory.Global.SemiLocal DirectSum
open scoped Pointwise
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
variable [IsGalois K L]

theorem GroundTheory.ProfCoh.idelesCohomologyEquiv_symm_apply {n : ℕ} (hn : 1 ≤ n) (x : cohomology (ideleRep K L) n)
    (v : Place K) :
    (idelesCohomologyEquiv hn).symm x v = (cohomologyMap (placeProj v) n).hom x := by sorry
