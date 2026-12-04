-- Prove2me | Theorems.hex_f3.hex_2c.Thm_P2M_Formalism_L2_SG_RhoPf_fmat_inv_mul__ff390facaece
-- name    : P2M_Formalism_L2_SG_RhoPf_fmat_inv_mul__ff390facaece
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T07:29:49.534652+00:00
-- url     : https://prove2.me/theorems/f32c7f6f-1931-54da-864e-55457b5a4c80
-- title:
--   P2 M Formalism L2 SG Rho Pf fmat inv mul  ff390facaece: P2 M Formalism L2 SG Rho Pf fmat inv mul  ff390facaece
-- statement:
--   The P2 M Formalism L2 SG Rho Pf fmat inv mul  ff390facaece construction uses the P2 M Formalism L2 SG Rho Pf fmat inv mul  ff390facaece property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FmatMulInv.lean#L32-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FmatMulInv.lean#L32-L33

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

theorem P2M_Formalism_L2_SG_RhoPf_fmat_inv_mul__ff390facaece (x : I.Gf) : I.fmat x⁻¹ * I.fmat x = 1 := by sorry

alias «Formalism».«L2».«SG».«RhoPf».«fmat_inv_mul'» := P2M_Formalism_L2_SG_RhoPf_fmat_inv_mul__ff390facaece
