-- Prove2me | Theorems.hex_de.hex_6d.Thm_GlobalTheory_LocM_Loc_pi_nrm
-- name    : GlobalTheory.LocM.Loc.pi_nrm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:45:35.235959+00:00
-- url     : https://prove2.me/theorems/de6d2c69-8245-551c-84b5-e10dcee5b7f7
-- title:
--   Loc: pi nrm
-- statement:
--   The Loc construction uses the pi nrm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExtensionPropertyPi.lean#L444-L446
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExtensionPropertyPi.lean#L444-L446

import Mathlib
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_1c.hex_35.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtensionPropertyPi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LocM
open Formalism.BasicNotions Formalism.MainNotions NumberField
variable {D : D7} {r j p : ℕ} {ι : Type}
variable (L : ι → ModuliIntegralCharts.Loc D r j p)

theorem GlobalTheory.LocM.Loc.pi_nrm {Z : (Loc.pi L).Mdl} (F : (Loc.pi L).Sh Z) (f : (Loc.pi L).Sec F) (v : ι)
    (y : (L v).Pt (Z v)) :
    (Loc.pi L).nrm F f ⟨v, y⟩ = (L v).nrm (F v) (f v) y := by sorry

attribute [defeq] GlobalTheory.LocM.Loc.pi_nrm
