-- Prove2me | Theorems.hex_db.hex_7c.Thm_P2M_Formalism_L2_SG_Pf_FullLocalDualAgreement_locDualC_of__f835756150e3
-- name    : P2M_Formalism_L2_SG_Pf_FullLocalDualAgreement_locDualC_of__f835756150e3
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T15:46:48.986357+00:00
-- url     : https://prove2.me/theorems/db7c6c5a-9cc0-5c3c-b30a-8d78a63bf6a0
-- title:
--   P2 M Formalism L2 SG Pf Full Local Dual Agreement loc Dual C of  f835756150e3: P2 M Formalism L2 SG Pf Full Local Dual Agreement loc Dual C of  f835756150e3
-- statement:
--   The P2 M Formalism L2 SG Pf Full Local Dual Agreement loc Dual C of  f835756150e3 construction uses the P2 M Formalism L2 SG Pf Full Local Dual Agreement loc Dual C of  f835756150e3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/FullTied.lean#L33-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/FullTied.lean#L33-L35

import Mathlib
import Definitions.hex_72.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_FullExists
import Definitions.hex_ae.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocalAdditiveCharContinuous
import Definitions.hex_7b.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocUnram
import Definitions.hex_a6.hex_ff.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_FullTied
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
open Matrix
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.Full
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FullLocalDualAgreement
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem P2M_Formalism_L2_SG_Pf_FullLocalDualAgreement_locDualC_of__f835756150e3 (hG : Formalism.L2.SG.Pf.LocCP.LocDualGenC) (hP : Formalism.L2.SG.Pf.LocCP.PinHostC) :
    Formalism.L2.SG.Pf.LocCP.LocDualC := by sorry

alias «Formalism».«L2».«SG».«Pf».«FullLocalDualAgreement».«locDualC_of'» := P2M_Formalism_L2_SG_Pf_FullLocalDualAgreement_locDualC_of__f835756150e3
