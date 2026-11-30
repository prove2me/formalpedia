-- Prove2me | Theorems.hex_de.hex_bd.Thm_GlobalTheory_LocM_Loc_perf_pi_iff
-- name    : GlobalTheory.LocM.Loc.perf_pi_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:46:58.608449+00:00
-- url     : https://prove2.me/theorems/debdac07-8082-5860-9998-a4a5fe5b8701
-- title:
--   Loc: perf pi iff
-- statement:
--   The Loc construction uses the perf pi iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExtensionPropertyPi.lean#L808-L811
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExtensionPropertyPi.lean#L808-L811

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
omit [Nonempty ι]

theorem GlobalTheory.LocM.Loc.perf_pi_iff : BoundaryLocalData.LocB.Perf (Loc.pi L) ↔ ∀ v, BoundaryLocalData.LocB.Perf (L v) := by sorry
