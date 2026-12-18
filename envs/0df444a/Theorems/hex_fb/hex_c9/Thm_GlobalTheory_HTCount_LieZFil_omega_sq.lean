-- Prove2me | Theorems.hex_fb.hex_c9.Thm_GlobalTheory_HTCount_LieZFil_omega_sq
-- name    : GlobalTheory.HTCount.LieZFil.omega_sq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T01:01:29.273597+00:00
-- url     : https://prove2.me/theorems/fbc9817d-4e22-5c99-842d-39a45a7e9d33
-- title:
--   Lie ZFil: omega sq
-- statement:
--   The Lie ZFil construction uses the omega sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieConditionHodgeSubspaceConstantLiftMemFil.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieConditionHodgeSubspaceConstantLiftMemFil.lean#L13-L15

import Mathlib
import Definitions.hex_56.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrysActApply
import Definitions.hex_0f.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorLieConditionModHodgeFiltration
import Definitions.hex_89.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoords
import Definitions.hex_d6.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieConditionHodgeSubspaceConstantLiftMemFil
import Theorems.hex_32.hex_fb.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_tr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.UPel.Sm GlobalTheory.Cris GlobalTheory.DeRham
noncomputable section
open GlobalTheory GlobalTheory.HTCount GlobalTheory.HTCount.LieZFil

theorem GlobalTheory.HTCount.LieZFil.omega_sq {p : ℕ} [Fact p.Prime] (D : GlobalTheory.UPel.HT.Datum p) :
    D.ω * D.ω = (D.tr : 𝓞 D.F) * D.ω - (D.nm : 𝓞 D.F) := by sorry
