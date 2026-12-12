-- Prove2me | Theorems.hex_ed.hex_8d.Thm_GlobalTheory_HTLocSim_exists_spMap_eq
-- name    : GlobalTheory.HTLocSim.exists_spMap_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T19:24:25.262237+00:00
-- url     : https://prove2.me/theorems/ed8d07d8-e832-56a8-83d2-46e3a49f1f44
-- title:
--   HTLoc Sim: exists sp Map eq
-- statement:
--   The HTLoc Sim construction uses the exists sp Map eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalSymplecticSimilitudeClassifyingMaps.lean#L182-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalSymplecticSimilitudeClassifyingMaps.lean#L182-L183

import Mathlib
import Definitions.hex_93.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorSymplecticLevelFamilyUniversalProper
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_be.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalSimilitudeOfLevel
import Definitions.hex_9e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorObjectPullbackCompDiagonalBundle
import Definitions.hex_90.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyOfFinitePresentationOfIsQProjOver
import Definitions.hex_19.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHarrisTaylorObjectPullbackBis
import Definitions.hex_72.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCycAwayHomComplex
import Definitions.hex_98.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInclusionCyclotomicAwayRingFiniteEtale
import Definitions.hex_cf.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTypeCycAway
import Definitions.hex_de.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalSymplecticSimilitudeClassifyingMaps
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.SiegelTor
noncomputable section
open GlobalTheory GlobalTheory.HTLocSim
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {R : Type} [CommRing R] {b : Base D R} {N : ℕ}

theorem GlobalTheory.HTLocSim.exists_spMap_eq {A B : Type} [CommRing A] [CommRing B] (f : Sp B ⟶ Sp A) : ∃ β : A →+* B, f = spMap β := by sorry
