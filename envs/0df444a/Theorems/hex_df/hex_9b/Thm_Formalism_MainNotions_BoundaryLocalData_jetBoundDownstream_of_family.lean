-- Prove2me | Theorems.hex_df.hex_9b.Thm_Formalism_MainNotions_BoundaryLocalData_jetBoundDownstream_of_family
-- name    : Formalism.MainNotions.BoundaryLocalData.jetBoundDownstream_of_family
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:47:32.244456+00:00
-- url     : https://prove2.me/theorems/df9b24d1-2425-53dc-bbb4-c8fd51bbbe96
-- title:
--   Boundary Local Data: jet Bound Downstream of family
-- statement:
--   The Boundary Local Data construction uses the jet Bound Downstream of family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/BoundaryLocalData.lean#L459-L461
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/BoundaryLocalData.lean#L459-L461

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BoundaryLocalData
open Formalism.BasicNotions NumberField Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition
attribute [instance] LocB.xAdd LocB.xMod LocB.iRr LocB.iRd LocB.iRl LocB.iRn LocB.iRi LocB.iYa LocB.iYm
  LocB.iXa LocB.iXm LocB.iSg LocB.iSk LocB.iSm LocB.iSt LocB.fbAdd LocB.fbMod
variable (D : Formalism.BasicNotions.D7) (X : ModuliIntegralCharts.Prov D)
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)
variable (XF : BaseObjectsAlongFamily Fm) (YF : ProvF Fm XF)

theorem Formalism.MainNotions.BoundaryLocalData.jetBoundDownstream_of_family {ka : ℝ} (h : familyPoincareExtensionAndPointBounds Fm XF YF ka) :
    ∀ x hx (i : Fm.Ix x), IntegralChartJetBound (Fm.D x i) (XF x hx i) := by sorry
