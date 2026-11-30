-- Prove2me | Theorems.hex_e3.hex_45.Thm_Formalism_L2_SG_Pf_NcX_BoxVolPf_box_volume_holds
-- name    : Formalism.L2.SG.Pf.NcX.BoxVolPf.box_volume_holds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:39:39.500431+00:00
-- url     : https://prove2.me/theorems/e345780b-4dfd-57a8-9ae2-5e8ad11f53ba
-- title:
--   Box Vol Pf: box volume holds
-- statement:
--   The Box Vol Pf construction uses the box volume holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcXBoxVolPf.lean#L40-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcXBoxVolPf.lean#L40-L176

import Mathlib
import Definitions.hex_f5.hex_e5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXBoxSteps
import Definitions.hex_72.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXBoxVolPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcX Formalism.L2.SG.Pf.NcX.BoxVolPf
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.Volumes Formalism.L2.SG.LocVol
  NumberField IsDedekindDomain MeasureTheory
open Formalism.L2.SG.Pf.NcX.BoxVolSk Formalism.L2.SG.Pf.NcX.BoxSteps Formalism.L2.SG.Pf.NcX.FinVolSk
open scoped TensorProduct

theorem Formalism.L2.SG.Pf.NcX.BoxVolPf.box_volume_holds : BoxVol := by sorry
