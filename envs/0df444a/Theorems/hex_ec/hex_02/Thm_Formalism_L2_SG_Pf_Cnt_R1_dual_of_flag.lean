-- Prove2me | Theorems.hex_ec.hex_02.Thm_Formalism_L2_SG_Pf_Cnt_R1_dual_of_flag
-- name    : Formalism.L2.SG.Pf.Cnt.R1.dual_of_flag
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T11:17:59.380618+00:00
-- url     : https://prove2.me/theorems/ec0225b4-05ef-5cb2-a397-e927c91ef4c4
-- title:
--   R1: dual of flag
-- statement:
--   The R1 construction uses the dual of flag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/ExistsDualGen.lean#L140-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/ExistsDualGen.lean#L140-L142

import Definitions.hex_83.hex_d0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_SemidefG
import Definitions.hex_fe.hex_20.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsVecOfHermRep
import Definitions.hex_24.hex_62.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_MassLand
import Definitions.hex_b1.hex_3e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_ExistsDualGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.MainNotions.S
open Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt Formalism.L2.SG.Pf.Cnt.R1
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : Formalism.BasicNotions.D7)

theorem Formalism.L2.SG.Pf.Cnt.R1.dual_of_flag {N : ℕ} (hN : 0 < N) (F0 : FlagG (VS D) D.R.rS (N : D.host.E)) :
    ∃ y, Dual F0.e y F0.z N := by sorry
