-- Prove2me | Theorems.hex_e8.hex_f7.Thm_Formalism_MainNotions_SumRepresentations_inertiaCharpoly_speh_eq_pow
-- name    : Formalism.MainNotions.SumRepresentations.inertiaCharpoly_speh_eq_pow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T17:34:05.672544+00:00
-- url     : https://prove2.me/theorems/e8f7cc26-bf45-5821-9373-17c965b32dbe
-- title:
--   Sum Representations: inertia Charpoly speh eq pow
-- statement:
--   The Sum Representations construction uses the inertia Charpoly speh eq pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsInertiaCharpolyFactorOfTameType.lean#L476-L489
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsInertiaCharpolyFactorOfTameType.lean#L476-L489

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
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N)

theorem Formalism.MainNotions.SumRepresentations.inertiaCharpoly_speh_eq_pow (hT : At.TieLab N A) (k : Fin 2) (v : N.PlG k) (p : Part A.CG) :
    A.items₂ k (A.plGw k v) (spehLoc N A p (A.plGw k v)) =
      A.items₂ k (A.plGw k v) (A.locG p.π (A.plGw k v)) ^ p.d := by sorry
