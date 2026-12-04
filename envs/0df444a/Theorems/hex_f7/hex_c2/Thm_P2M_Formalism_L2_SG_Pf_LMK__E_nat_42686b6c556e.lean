-- Prove2me | Theorems.hex_f7.hex_c2.Thm_P2M_Formalism_L2_SG_Pf_LMK__E_nat_42686b6c556e
-- name    : P2M_Formalism_L2_SG_Pf_LMK__E_nat_42686b6c556e
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T07:31:58.726593+00:00
-- url     : https://prove2.me/theorems/f7c2c6b6-e6d4-5730-8abb-92ed0fdf7fb8
-- title:
--   P2 M Formalism L2 SG Pf LMK  E nat 42686b6c556e: P2 M Formalism L2 SG Pf LMK  E nat 42686b6c556e
-- statement:
--   The P2 M Formalism L2 SG Pf LMK  E nat 42686b6c556e construction uses the P2 M Formalism L2 SG Pf LMK  E nat 42686b6c556e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocModelKSN.lean#L128-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocModelKSN.lean#L128-L130

import Mathlib
import Definitions.hex_cc.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModelKS
import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModelKSN
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.FourierDecayAlt Formalism.L2.SG.DataInst
open Classical ValuativeRel
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LMK
variable {D : Formalism.BasicNotions.D7}

theorem P2M_Formalism_L2_SG_Pf_LMK__E_nat_42686b6c556e (p : PlF D) (n : ℕ) :
    (D.s.atP p).ιE ((n : ℕ) : D.host.E) = algebraMap (D.s.atP p).Fp (D.s.atP p).Ep ((n : ℕ) : (D.s.atP p).Fp) := by sorry

alias «Formalism».«L2».«SG».«Pf».«LMK».«ιE_nat» := P2M_Formalism_L2_SG_Pf_LMK__E_nat_42686b6c556e
