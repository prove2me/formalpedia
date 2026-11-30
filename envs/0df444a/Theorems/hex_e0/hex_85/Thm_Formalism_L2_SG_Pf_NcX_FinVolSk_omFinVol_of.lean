-- Prove2me | Theorems.hex_e0.hex_85.Thm_Formalism_L2_SG_Pf_NcX_FinVolSk_omFinVol_of
-- name    : Formalism.L2.SG.Pf.NcX.FinVolSk.omFinVol_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:38:58.633118+00:00
-- url     : https://prove2.me/theorems/e085e521-d7c9-5ece-a008-778febce388d
-- title:
--   Fin Vol Sk: om Fin Vol of
-- statement:
--   The Fin Vol Sk construction uses the om Fin Vol of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcXFinVolSk.lean#L66-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcXFinVolSk.lean#L66-L92

import Mathlib
import Definitions.hex_67.hex_5a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXSplitSk
import Definitions.hex_bb.hex_73.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXFinVolSk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcX Formalism.L2.SG.Pf.NcX.FinVolSk
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.Volumes Formalism.L2.SG.LocVol
  NumberField IsDedekindDomain MeasureTheory
open scoped TensorProduct

theorem Formalism.L2.SG.Pf.NcX.FinVolSk.omFinVol_of (h1 : KfOrb) (h2 : LocSB) (h3 : BoxVol) : Formalism.L2.SG.Pf.NcX.SplitSk.OmFinVol := by sorry
