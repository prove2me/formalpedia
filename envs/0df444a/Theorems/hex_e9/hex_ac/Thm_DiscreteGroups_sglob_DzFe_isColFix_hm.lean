-- Prove2me | Theorems.hex_e9.hex_ac.Thm_DiscreteGroups_sglob_DzFe_isColFix_hm
-- name    : DiscreteGroups.sglob.DzFe.isColFix_hm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:02:46.890467+00:00
-- url     : https://prove2.me/theorems/e9ac8ae8-fbc0-51dd-8bcc-54644e32c78c
-- title:
--   Dz Fe: is Col Fix hm
-- statement:
--   The Dz Fe construction uses the is Col Fix hm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFeMat.lean#L51-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFeMat.lean#L51-L57

import Mathlib
import Definitions.hex_c4.hex_9a.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeCut
import Definitions.hex_60.hex_79.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeSv
import Definitions.hex_07.hex_b3.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeOrth
import Definitions.hex_08.hex_a7.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeMat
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

theorem DiscreteGroups.sglob.DzFe.isColFix_hm {j : ℕ} (b : JIdx m j → ZMod g) (hb : bcol b 0 ≠ 0) : IsColFix j (hmGL (bcol b) hb) := by sorry
