-- Prove2me | Theorems.hex_ef.hex_b1.Thm_P2M_Formalism_L2_SG_TermOp_Vanish_proj_sub__6354caa8f509
-- name    : P2M_Formalism_L2_SG_TermOp_Vanish_proj_sub__6354caa8f509
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T13:01:24.267296+00:00
-- url     : https://prove2.me/theorems/efb120fe-9379-5b44-a6ec-df0b7cf2bc62
-- title:
--   P2 M Formalism L2 SG Term Op Vanish proj sub  6354caa8f509: P2 M Formalism L2 SG Term Op Vanish proj sub  6354caa8f509
-- statement:
--   The P2 M Formalism L2 SG Term Op Vanish proj sub  6354caa8f509 construction uses the P2 M Formalism L2 SG Term Op Vanish proj sub  6354caa8f509 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RCocompactPfApprox.lean#L102-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RCocompactPfApprox.lean#L102-L106

import Definitions.hex_ff.hex_5b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RCocompactPf
import Definitions.hex_58.hex_ec.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RCocompactPfKer
import Definitions.hex_cf.hex_75.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RCocompactPfConj
import Definitions.hex_f7.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipLatPf
import Definitions.hex_0f.hex_f8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RCocompactPfApprox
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
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.UnipB Formalism.L2.SG.Pf.Unip
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.TermOp Formalism.L2.SG.TermOp.Vanish
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [CommRing K] [StarRing K] [Invertible (2 : K)]

theorem P2M_Formalism_L2_SG_TermOp_Vanish_proj_sub__6354caa8f509 (J J' A B : Matrix ι ι K) : proj J J' A - proj J J' B = proj J J' (A - B) := by sorry

alias «Formalism».«L2».«SG».«TermOp».«Vanish».«proj_sub'» := P2M_Formalism_L2_SG_TermOp_Vanish_proj_sub__6354caa8f509
