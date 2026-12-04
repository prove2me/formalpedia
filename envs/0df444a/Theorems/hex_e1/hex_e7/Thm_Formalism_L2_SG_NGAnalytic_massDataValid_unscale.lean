-- Prove2me | Theorems.hex_e1.hex_e7.Thm_Formalism_L2_SG_NGAnalytic_massDataValid_unscale
-- name    : Formalism.L2.SG.NGAnalytic.massDataValid_unscale
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T11:36:13.51398+00:00
-- url     : https://prove2.me/theorems/e1e7d23c-ec63-5e30-a52d-7d9edeeed40c
-- title:
--   NGAnalytic: mass Data Valid unscale
-- statement:
--   The NGAnalytic construction uses the mass Data Valid unscale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/NGAnalytic.lean#L62-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/NGAnalytic.lean#L62-L67

import Mathlib
import Definitions.hex_e1.hex_93.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StepHeightOfNormOne
import Definitions.hex_4b.hex_d0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataConc
import Definitions.hex_b6.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGAnalytic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.NGCut
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGAnalytic
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.SG.NGAnalytic.massDataValid_unscale {D : D7} {X : HidaSetting D} {Y : Full X} {u u' : D.what₂.Word} {P : Type} [Fintype P]
    {κ : ℝ} (hκ : 0 < κ) {B : S3.MassData P} {Irat Ire : ℝ} (h : MassDataAdmissible X Y u u' B Irat Ire) :
    MassDataAdmissible X Y u u' (unscale κ B) (Irat * κ) (Ire * κ) := by sorry
