-- Prove2me | Theorems.hex_e5.hex_4b.Thm_DiscreteGroups_sglob_DzFe_rot_symm_zero
-- name    : DiscreteGroups.sglob.DzFe.rot_symm_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:04:06.078544+00:00
-- url     : https://prove2.me/theorems/e54b8b17-4155-53ff-b21d-81f7ebdd2210
-- title:
--   Dz Fe: rot symm zero
-- statement:
--   The Dz Fe construction uses the rot symm zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFeDec.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFeDec.lean#L16-L17

import Mathlib
import Definitions.hex_08.hex_a7.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeMat
import Definitions.hex_d8.hex_e9.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeDec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open GlobalTheory.GLq GlobalTheory.Whittaker GlobalTheory.SmGL Matrix
open scoped Classical
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzFe
variable {g : ℕ} [Fact g.Prime] {m : ℕ}

theorem DiscreteGroups.sglob.DzFe.rot_symm_zero : (finRotate (m + 1)).symm 0 = Fin.last m := by sorry
