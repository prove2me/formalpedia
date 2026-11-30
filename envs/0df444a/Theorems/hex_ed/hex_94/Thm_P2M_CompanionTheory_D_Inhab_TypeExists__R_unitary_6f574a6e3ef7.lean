-- Prove2me | Theorems.hex_ed.hex_94.Thm_P2M_CompanionTheory_D_Inhab_TypeExists__R_unitary_6f574a6e3ef7
-- name    : P2M_CompanionTheory_D_Inhab_TypeExists__R_unitary_6f574a6e3ef7
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:54:58.663614+00:00
-- url     : https://prove2.me/theorems/ed94aced-43d3-532a-94ed-88229603a925
-- title:
--   P2 M Companion Theory D Inhab Type Exists  R unitary 6f574a6e3ef7: P2 M Companion Theory D Inhab Type Exists  R unitary 6f574a6e3ef7
-- statement:
--   The P2 M Companion Theory D Inhab Type Exists  R unitary 6f574a6e3ef7 construction uses the P2 M Companion Theory D Inhab Type Exists  R unitary 6f574a6e3ef7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/NonemptyRepresentations/TypeExists.lean#L99-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/NonemptyRepresentations/TypeExists.lean#L99-L105

import Definitions.hex_ae.hex_63.Def_CompanionTheory_HarishChandraModules_NonemptyRepresentations_HWRepD
import Definitions.hex_85.hex_35.Def_CompanionTheory_HarishChandraModules_NonemptyRepresentations_TypeHW
import Definitions.hex_39.hex_dc.Def_CompanionTheory_HarishChandraModules_NonemptyRepresentations_ExpEntry
import Definitions.hex_f6.hex_5e.Def_CompanionTheory_HarishChandraModules_NonemptyRepresentations_TypeExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.Inhab CompanionTheory.D.Inhab.TypeExists
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr Formalism.FourierDecayAlt.P CompanionTheory.D.Inhab
variable {k r : ℕ}
variable {z : Fin (2 * r + k + 1) → ℂ} {B : Fin k → Fin (2 * r + k + 1) → ℂ}
variable {ν : Fin k → ℤ} (R : HWRep k ν)

theorem P2M_CompanionTheory_D_Inhab_TypeExists__R_unitary_6f574a6e3ef7 (hz : inWb k r z) (hT : 0 < Tz k r z) (hB : IsFrameOf k r [z] B) :
    ∀ h ∈ UWset k r z, ∀ v, ‖πR R B h v‖ = ‖v‖ := by sorry

alias «CompanionTheory».«D».«Inhab».«TypeExists».«πR_unitary» := P2M_CompanionTheory_D_Inhab_TypeExists__R_unitary_6f574a6e3ef7
