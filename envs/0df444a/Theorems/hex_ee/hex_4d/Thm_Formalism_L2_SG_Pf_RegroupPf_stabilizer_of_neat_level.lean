-- Prove2me | Theorems.hex_ee.hex_4d.Thm_Formalism_L2_SG_Pf_RegroupPf_stabilizer_of_neat_level
-- name    : Formalism.L2.SG.Pf.RegroupPf.stabilizer_of_neat_level
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:05:17.44939+00:00
-- url     : https://prove2.me/theorems/ee4debb8-6bcd-5754-9714-9a61208fc7e6
-- title:
--   Regroup Pf: stabilizer of neat level
-- statement:
--   The Regroup Pf construction uses the stabilizer of neat level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RegroupPfStabNFinal.lean#L7-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RegroupPfStabNFinal.lean#L7-L10

import Definitions.hex_6d.hex_11.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RegroupPfStabFlag
import Definitions.hex_0f.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RegroupPfStabNFinal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RegroupPf
open Formalism.BasicNotions Formalism.L2.SG.Full

theorem Formalism.L2.SG.Pf.RegroupPf.stabilizer_of_neat_level
    (hN : ∀ (D : D7) (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (Y : Full X) (u : D.what₂.Word), X.LevelSubgroupNormalized →
      Formalism.L2.SG.PoincareInHH.Cut.NeatKu X u Y.hK) : StabNC := by sorry
