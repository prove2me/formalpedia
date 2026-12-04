-- Prove2me | Theorems.hex_fe.hex_7e.Thm_Formalism_MainNotions_flipOneThree_Pf_contraction_standard_lattice_holds
-- name    : Formalism.MainNotions.flipOneThree.Pf.contraction_standard_lattice_holds
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:46:18.734134+00:00
-- url     : https://prove2.me/theorems/fe7e6557-bc2c-538f-877e-919b14b21ca7
-- title:
--   Pf: contraction standard lattice holds
-- statement:
--   The Pf construction uses the contraction standard lattice holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor.lean#L12-L13

import Definitions.hex_e7.hex_9d.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_ModelIdentificationHolds
import Definitions.hex_3f.hex_c3.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_PbSmithLam
import Definitions.hex_47.hex_56.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_TauP
import Definitions.hex_f3.hex_5d.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree

theorem Formalism.MainNotions.flipOneThree.Pf.contraction_standard_lattice_holds (hCO : CartanOnto) : ContractionStandardLattice := by sorry
