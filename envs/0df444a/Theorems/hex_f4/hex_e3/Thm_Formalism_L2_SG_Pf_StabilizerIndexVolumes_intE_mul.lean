-- Prove2me | Theorems.hex_f4.hex_e3.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_intE_mul
-- name    : Formalism.L2.SG.Pf.StabilizerIndexVolumes.intE_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T05:03:56.070554+00:00
-- url     : https://prove2.me/theorems/f4e309bb-d5a3-41c3-9472-b110880a885c
-- title:
--   Stabilizer Index Volumes: int E mul
-- statement:
--   The Stabilizer Index Volumes construction uses the int E mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StabilizerIndexVolumes/NatSmulMem.lean#L34-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StabilizerIndexVolumes/NatSmulMem.lean#L34-L35

import Mathlib
import Definitions.hex_91.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_StClosed
import Definitions.hex_bf.hex_16.Def_Lemmata_GeneralBFactThirdVersion_Imports
import Definitions.hex_16.hex_fc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_NatSmulMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.StabilizerIndexVolumes
variable {E : Type} [Field E] [NumberField E]

theorem Formalism.L2.SG.Pf.StabilizerIndexVolumes.intE_mul {x y : E} (hx : IntE x) (hy : IntE y) : IntE (x * y) := by sorry
