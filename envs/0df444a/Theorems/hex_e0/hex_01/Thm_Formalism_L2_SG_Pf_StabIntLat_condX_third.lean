-- Prove2me | Theorems.hex_e0.hex_01.Thm_Formalism_L2_SG_Pf_StabIntLat_condX_third
-- name    : Formalism.L2.SG.Pf.StabIntLat.condX_third
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T07:10:13.078686+00:00
-- url     : https://prove2.me/theorems/e001a375-a052-5189-b091-2bbd9e1db6ed
-- title:
--   Stab Int Lat: cond X third
-- statement:
--   The Stab Int Lat construction uses the cond X third property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SgmPinvEq.lean#L69-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SgmPinvEq.lean#L69-L75

import Mathlib
import Definitions.hex_a5.hex_f9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_UnitCons
import Definitions.hex_8f.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SgmPinvEq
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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.PairVal Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.PtCell Formalism.L2.SG.RealObj
  Formalism.L2.SG.Pf.BlockPermutation Formalism.L2.SG.Pf.StabIntSh
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.StabIntLat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (w : Point D.host.E (D.R.rS + 1))

theorem Formalism.L2.SG.Pf.StabIntLat.condX_third (X : MatR D) (a c : Fin (D.R.rS + 1)) (hs : blkOf w.1 a.val = blkOf w.1 c.val) :
    X (pinv w c) (pinv w a) - D.conjF (bt D X⁻¹ a c) = (X - Psi w X⁻¹) (pinv w c) (pinv w a) := by sorry
