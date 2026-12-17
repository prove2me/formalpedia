-- Prove2me | Theorems.hex_e9.hex_eb.Thm_GlobalTheory_GlueTanAway_dualMap_algebraMap_eq
-- name    : GlobalTheory.GlueTanAway.dualMap_algebraMap_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:32:28.765584+00:00
-- url     : https://prove2.me/theorems/e9eb96fc-1ffe-5568-80c1-25575c7f6db2
-- title:
--   Glue Tan Away: dual Map algebra Map eq
-- statement:
--   The Glue Tan Away construction uses the dual Map algebra Map eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualNumberLocalMorphismsGlue.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualNumberLocalMorphismsGlue.lean#L20-L23

import Mathlib
import Definitions.hex_36.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSplitting
import Definitions.hex_4c.hex_1f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DualMapSOfIdToRingHom
import Definitions.hex_b9.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualNumberLocalMorphismsGlue
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagAr GlobalTheory.ShFam.Pad GlobalTheory.VB GlobalTheory.ShFam GlobalTheory.TrueGeo Formalism.L2.Pj GlobalTheory.Toroidal
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.ArLieBase
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GlueTanAway
open Limits
variable {L : Type} [CommRing L]

theorem GlobalTheory.GlueTanAway.dualMap_algebraMap_eq (a : L) :
    Formalism.L2.Pj.dualMap (algebraMap L (Localization.Away a)) = Chart.dAway a := by sorry
