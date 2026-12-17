-- Prove2me | Theorems.hex_eb.hex_5e.Thm_GlobalTheory_CombPot_generatesAt_exists_nhds
-- name    : GlobalTheory.CombPot.generatesAt_exists_nhds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:40:03.94952+00:00
-- url     : https://prove2.me/theorems/eb5e1194-2c06-5ef3-a8e2-023808171c24
-- title:
--   Comb Pot: generates At exists nhds
-- statement:
--   The Comb Pot construction uses the generates At exists nhds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CombinedMetricLocalPotentialExists.lean#L19-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CombinedMetricLocalPotentialExists.lean#L19-L24

import Mathlib
import Definitions.hex_1c.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueLiesUnder
import Definitions.hex_f8.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviAtLinearCombinationPotential
import Definitions.hex_ff.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitAtOfDivisorRelationStatement
import Definitions.hex_d5.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogAdelicMetricDivisorRelationStatement
import Definitions.hex_eb.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogNormUnitLocallyHarmonicStatement
import Definitions.hex_2e.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombinedMetricLocalPotentialExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.Mean4O
open GlobalTheory GlobalTheory.CombPot
variable {F : Type} [Field F] [NumberField F] {Y : Var F}

theorem GlobalTheory.CombPot.generatesAt_exists_nhds {D : Y.Dv} {x : Y.X} {f : Y.Fn} (h : D.GeneratesAt x f) :
    ∃ U : Y.X.Opens, x ∈ U ∧ ∀ y ∈ U, D.GeneratesAt y f := by sorry
