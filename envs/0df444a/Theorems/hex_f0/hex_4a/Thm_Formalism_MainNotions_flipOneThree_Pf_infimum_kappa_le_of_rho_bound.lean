-- Prove2me | Theorems.hex_f0.hex_4a.Thm_Formalism_MainNotions_flipOneThree_Pf_infimum_kappa_le_of_rho_bound
-- name    : Formalism.MainNotions.flipOneThree.Pf.infimum_kappa_le_of_rho_bound
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:00:37.595996+00:00
-- url     : https://prove2.me/theorems/f04a4e35-e66f-523c-9715-1b3d5a419e6d
-- title:
--   Pf: infimum kappa le of rho bound
-- statement:
--   The Pf construction uses the infimum kappa le of rho bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/FactorizationBoundMonoLattices.lean#L83-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/FactorizationBoundMonoLattices.lean#L83-L86

import Definitions.hex_46.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MeanDefs
import Definitions.hex_03.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_SgSegUnique
import Definitions.hex_9a.hex_82.Def_Formalism_PolynomialDimension_DigitClassCount
import Definitions.hex_3b.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FactorizationBoundMonoLattices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree

theorem Formalism.MainNotions.flipOneThree.Pf.infimum_kappa_le_of_rho_bound (X : Dat) (K : Cst) (R : RS X.p X.n') (al be : X.TT → ℕ) (κ : ℝ) (h0 : 0 ≤ κ)
    (h : RhoL R (flatW X.m al be) (X.tStar K al be) X.c4 (X.D1 K) ((1 - κ) * dL R (flatW X.m al be))) :
    X.kF K R al be ≤ κ := by sorry
