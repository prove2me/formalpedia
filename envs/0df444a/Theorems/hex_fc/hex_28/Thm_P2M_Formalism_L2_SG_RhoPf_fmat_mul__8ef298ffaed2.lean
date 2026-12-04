-- Prove2me | Theorems.hex_fc.hex_28.Thm_P2M_Formalism_L2_SG_RhoPf_fmat_mul__8ef298ffaed2
-- name    : P2M_Formalism_L2_SG_RhoPf_fmat_mul__8ef298ffaed2
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:42:25.228176+00:00
-- url     : https://prove2.me/theorems/fc283a58-9ffa-5762-bf13-3a92b975b6d5
-- title:
--   P2 M Formalism L2 SG Rho Pf fmat mul  8ef298ffaed2: P2 M Formalism L2 SG Rho Pf fmat mul  8ef298ffaed2
-- statement:
--   The P2 M Formalism L2 SG Rho Pf fmat mul  8ef298ffaed2 construction uses the P2 M Formalism L2 SG Rho Pf fmat mul  8ef298ffaed2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FmatMulInv.lean#L30-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FmatMulInv.lean#L30-L30

import Mathlib
import Definitions.hex_a5.hex_2f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LinearAdelicActionFixedIff
import Definitions.hex_72.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_FullExists
import Definitions.hex_4b.hex_e0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDictK
import Definitions.hex_02.hex_0c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FmatMulInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical TensorProduct
open Matrix NumberField
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RhoPf
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.Pf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (I : Formalism.MainNotions.S.AutInst)

theorem P2M_Formalism_L2_SG_RhoPf_fmat_mul__8ef298ffaed2 (x y : I.Gf) : I.fmat (x * y) = I.fmat x * I.fmat y := by sorry

alias «Formalism».«L2».«SG».«RhoPf».«fmat_mul'» := P2M_Formalism_L2_SG_RhoPf_fmat_mul__8ef298ffaed2
