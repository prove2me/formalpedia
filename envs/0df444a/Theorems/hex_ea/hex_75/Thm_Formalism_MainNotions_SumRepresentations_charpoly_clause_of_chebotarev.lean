-- Prove2me | Theorems.hex_ea.hex_75.Thm_Formalism_MainNotions_SumRepresentations_charpoly_clause_of_chebotarev
-- name    : Formalism.MainNotions.SumRepresentations.charpoly_clause_of_chebotarev
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T17:25:17.223985+00:00
-- url     : https://prove2.me/theorems/ea758e39-15a5-5bf2-b41f-7db0dfec8216
-- title:
--   Sum Representations: charpoly clause of chebotarev
-- statement:
--   The Sum Representations construction uses the charpoly clause of chebotarev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsInertiaCharpolyFactorOfTameType.lean#L146-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsInertiaCharpolyFactorOfTameType.lean#L146-L168

import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_53.hex_f9.Def_Formalism_PadicSubsetSums_StableGradedCounts_CardLtAddCardGtAddCardEq
import Definitions.hex_88.hex_4f.Def_Formalism_PadicSubsetSums_StableGradedCounts_ContinuousCoeffCharpolyRev
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SumRepresentations
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal Topology
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂)

theorem Formalism.MainNotions.SumRepresentations.charpoly_clause_of_chebotarev (hC : Cheb N) (i : N.Loc) (r : N.X i → (G H.E N.Om →* GL (Fin R.nV) (N.O i)))
    (hr : GoodR N i r) : At.G1 N i r := by sorry
