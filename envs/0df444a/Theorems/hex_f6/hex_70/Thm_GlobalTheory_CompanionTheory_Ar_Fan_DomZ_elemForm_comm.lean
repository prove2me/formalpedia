-- Prove2me | Theorems.hex_f6.hex_70.Thm_GlobalTheory_CompanionTheory_Ar_Fan_DomZ_elemForm_comm
-- name    : GlobalTheory.CompanionTheory.Ar.Fan.DomZ.elemForm_comm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:20:57.491862+00:00
-- url     : https://prove2.me/theorems/f6703481-f3bb-51bb-93bf-830d4be10c19
-- title:
--   Dom Z: elem Form comm
-- statement:
--   The Dom Z construction uses the elem Form comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/IntegerLatticeDominates.lean#L101-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/IntegerLatticeDominates.lean#L101-L101

import Mathlib
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_32.hex_16.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_RatFormPosOfIntPos
import Definitions.hex_b4.hex_5e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_IntegerLatticeDominates
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell GlobalTheory.CompanionTheory.Ar.Fan
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fan GlobalTheory.CompanionTheory.Ar.Fan.DomZ
open Matrix
variable {X : Type} [AddCommGroup X] {n : ℕ} (b : Module.Basis (Fin n) ℤ X)

theorem GlobalTheory.CompanionTheory.Ar.Fan.DomZ.elemForm_comm (i j : Fin n) : elemForm b i j = elemForm b j i := by sorry
