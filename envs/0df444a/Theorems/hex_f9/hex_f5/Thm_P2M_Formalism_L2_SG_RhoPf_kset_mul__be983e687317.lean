-- Prove2me | Theorems.hex_f9.hex_f5.Thm_P2M_Formalism_L2_SG_RhoPf_kset_mul__be983e687317
-- name    : P2M_Formalism_L2_SG_RhoPf_kset_mul__be983e687317
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:48:24.224151+00:00
-- url     : https://prove2.me/theorems/f9f5dd16-f65b-54ca-940f-3ca422a85b91
-- title:
--   P2 M Formalism L2 SG Rho Pf kset mul  be983e687317: P2 M Formalism L2 SG Rho Pf kset mul  be983e687317
-- statement:
--   The P2 M Formalism L2 SG Rho Pf kset mul  be983e687317 construction uses the P2 M Formalism L2 SG Rho Pf kset mul  be983e687317 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FmatMulInv.lean#L24-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FmatMulInv.lean#L24-L25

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

theorem P2M_Formalism_L2_SG_RhoPf_kset_mul__be983e687317 {x y : I.Gf} (hx : x ∈ I.Kset) (hy : y ∈ I.Kset) : x * y ∈ I.Kset := by sorry

alias «Formalism».«L2».«SG».«RhoPf».«kset_mul'» := P2M_Formalism_L2_SG_RhoPf_kset_mul__be983e687317
