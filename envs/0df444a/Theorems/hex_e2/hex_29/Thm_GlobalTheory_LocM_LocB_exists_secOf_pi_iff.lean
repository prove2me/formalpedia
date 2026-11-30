-- Prove2me | Theorems.hex_e2.hex_29.Thm_GlobalTheory_LocM_LocB_exists_secOf_pi_iff
-- name    : GlobalTheory.LocM.LocB.exists_secOf_pi_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:46:58.31321+00:00
-- url     : https://prove2.me/theorems/e2290be3-1554-5297-b52e-1cd463fded59
-- title:
--   Loc B: exists sec Of pi iff
-- statement:
--   The Loc B construction uses the exists sec Of pi iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExtensionPropertyPi.lean#L753-L756
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExtensionPropertyPi.lean#L753-L756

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
variable [Nonempty ι] {L : ι → ModuliIntegralCharts.Loc D r j p} (B : ∀ v, BoundaryLocalData.LocB D (L v)) (α : ℕ → 𝓞 D.host.E)
  (hα : ∀ v, (B v).alp = α)

theorem GlobalTheory.LocM.LocB.exists_secOf_pi_iff {F : (Loc.pi L).Sh (Loc.pi L).Xm} (s : (Loc.pi L).Sec F) :
    (∃ φ : (Loc.pi L).GIso (LocB.pi B α hα).oX F, (LocB.pi B α hα).secOf φ = s) ↔
      ∀ v, ∃ φ : (L v).GIso (B v).oX (F v), (B v).secOf φ = s v := by sorry
