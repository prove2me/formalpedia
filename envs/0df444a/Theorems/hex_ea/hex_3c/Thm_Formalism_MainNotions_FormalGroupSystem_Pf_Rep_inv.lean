-- Prove2me | Theorems.hex_ea.hex_3c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Rep_inv
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.Rep.inv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T07:01:48.091606+00:00
-- url     : https://prove2.me/theorems/ea3c32dd-33c2-4a3f-a17d-f9a71d3e64f8
-- title:
--   Rep: inv
-- statement:
--   The Rep construction uses the inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TheoremOfAlternateForm.lean#L136-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TheoremOfAlternateForm.lean#L136-L139

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_34.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TheoremOfAlternateForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
variable {p : ℕ} [Fact p.Prime] (X : Sys p)

theorem Formalism.MainNotions.FormalGroupSystem.Pf.Rep.inv {x : X.G.Kf} {N : ℤ} (hx : Rep X x N) : Rep X x⁻¹ (-N) := by sorry
