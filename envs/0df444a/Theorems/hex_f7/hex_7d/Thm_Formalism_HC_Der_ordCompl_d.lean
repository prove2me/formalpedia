-- Prove2me | Theorems.hex_f7.hex_7d.Thm_Formalism_HC_Der_ordCompl_d
-- name    : Formalism.HC.Der.ordCompl_d
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-24T20:45:48.866771+00:00
-- url     : https://prove2.me/theorems/f77db4f8-0e59-4eaf-89b5-00698f305bff
-- title:
--   Der: ord Compl d
-- statement:
--   The Der construction uses the ord Compl d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/RamificationFrobenius/TotientGaloisClasses/InertiaGaloisSymmetry/CycGrp.lean#L174-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/RamificationFrobenius/TotientGaloisClasses/InertiaGaloisSymmetry/CycGrp.lean#L174-L179

import Definitions.hex_4f.hex_ac.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_InertiaGaloisSymmetry_RootEqOfSubMem
import Mathlib
import Definitions.hex_35.hex_bb.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_InertiaGaloisSymmetry_CycGrp
import Theorems.hex_d9.hex_32.Thm_Formalism_HC_D7_ordCompl_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IntermediateField Ideal
open scoped Pointwise
noncomputable section
open Formalism Formalism.HC Formalism.HC.Der
open Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition
variable {φ : Frame} (H : HostRaw φ)

theorem Formalism.HC.Der.ordCompl_d : ordCompl[H.d] H.condN = H.QS * H.q := by sorry
