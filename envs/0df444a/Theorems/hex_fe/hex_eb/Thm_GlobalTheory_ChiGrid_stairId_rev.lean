-- Prove2me | Theorems.hex_fe.hex_eb.Thm_GlobalTheory_ChiGrid_stairId_rev
-- name    : GlobalTheory.ChiGrid.stairId_rev
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:02:20.229861+00:00
-- url     : https://prove2.me/theorems/feeb02a5-a9c5-55bc-b646-ee2e87d8317b
-- title:
--   Chi Grid: stair Id rev
-- statement:
--   The Chi Grid construction uses the stair Id rev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/CmHostImaginaryGeneratorNeZero.lean#L143-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/CmHostImaginaryGeneratorNeZero.lean#L143-L148

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_a7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CmHostImaginaryGeneratorNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
open GlobalTheory GlobalTheory.ChiGrid
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.ChiGrid.stairId_rev (𝔞 𝔞' : FractionalIdeal (𝓞 D.host.E)⁰ D.host.E) {c : ℕ} (p : Fin c) :
    stairId 𝔞' 𝔞 c p.rev = (stairId 𝔞 𝔞' c p)⁻¹ := by sorry
