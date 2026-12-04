-- Prove2me | Theorems.hex_f1.hex_e9.Thm_P2M_Formalism_L2_SG_Pf_SatGramActL_psiInfU_one__550e8b83c07f
-- name    : P2M_Formalism_L2_SG_Pf_SatGramActL_psiInfU_one__550e8b83c07f
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:01:25.955514+00:00
-- url     : https://prove2.me/theorems/f1e95cab-ca38-5963-b816-38eb1a23c7fb
-- title:
--   P2 M Formalism L2 SG Pf Sat Gram Act L psi Inf U one  550e8b83c07f: P2 M Formalism L2 SG Pf Sat Gram Act L psi Inf U one  550e8b83c07f
-- statement:
--   The P2 M Formalism L2 SG Pf Sat Gram Act L psi Inf U one  550e8b83c07f construction uses the P2 M Formalism L2 SG Pf Sat Gram Act L psi Inf U one  550e8b83c07f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SatGramActL.lean#L503-L513
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SatGramActL.lean#L503-L513

import Mathlib
import Definitions.hex_50.hex_fb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramActLStmt
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_8e.hex_b4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramActL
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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.NormCut Formalism.L2.SG.PoincareInHH.PoincareSetting
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.SatGramActL
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D)

theorem P2M_Formalism_L2_SG_Pf_SatGramActL_psiInfU_one__550e8b83c07f (w : D.what₂.Word) : X.psiInfU w 1 = 1 := by sorry

alias «Formalism».«L2».«SG».«Pf».«SatGramActL».«psiInfU_one'» := P2M_Formalism_L2_SG_Pf_SatGramActL_psiInfU_one__550e8b83c07f
