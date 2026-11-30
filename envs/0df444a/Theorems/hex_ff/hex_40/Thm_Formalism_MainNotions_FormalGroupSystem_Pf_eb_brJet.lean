-- Prove2me | Theorems.hex_ff.hex_40.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_eb_brJet
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.eb_brJet
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:20:11.938332+00:00
-- url     : https://prove2.me/theorems/ff40ff24-65b1-5b93-8ecf-64d0c92b4f2f
-- title:
--   Pf: eb br Jet
-- statement:
--   The Pf construction uses the eb br Jet property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EbBrJet.lean#L41-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EbBrJet.lean#L41-L47

import Definitions.hex_2b.hex_a0.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EbWMapDomain
import Definitions.hex_ab.hex_c3.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EbBrJet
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
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [hp : Fact p.Prime] (X : Sys p)

theorem Formalism.MainNotions.FormalGroupSystem.Pf.eb_brJet : ea_BrJet X := by sorry
