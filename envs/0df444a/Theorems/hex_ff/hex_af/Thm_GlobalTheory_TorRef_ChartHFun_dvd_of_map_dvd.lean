-- Prove2me | Theorems.hex_ff.hex_af.Thm_GlobalTheory_TorRef_ChartHFun_dvd_of_map_dvd
-- name    : GlobalTheory.TorRef.ChartHFun.dvd_of_map_dvd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:32:25.695267+00:00
-- url     : https://prove2.me/theorems/ffaf1686-abde-5b31-98b4-c4d10a83ee55
-- title:
--   Chart HFun: dvd of map dvd
-- statement:
--   The Chart HFun construction uses the dvd of map dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ConeLinearFormPositivity.lean#L102-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ConeLinearFormPositivity.lean#L102-L115

import Mathlib
import Definitions.hex_a4.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TraitOrdOfTraitOrdPt
import Definitions.hex_d7.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelFormAlongDvr
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Definitions.hex_1c.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCdvrMkLeContinuum
import Definitions.hex_12.hex_3d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_RegKrull
import Definitions.hex_87.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalizationAtPrimeIsDiscreteValuationRingOfHeig
import Definitions.hex_45.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConeLinearFormPositivity
import Theorems.hex_c3.hex_db.Thm_GlobalTheory_AssocDescent_dvd_of_map_dvd
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef GlobalTheory.Cartier
open GlobalTheory GlobalTheory.TorRef GlobalTheory.TorRef.ChartHFun

theorem GlobalTheory.TorRef.ChartHFun.dvd_of_map_dvd {A B : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [CommRing B] [IsDomain B]
    (i : A →+* B) (hi : Function.Injective i) [IsLocalHom i] {a b : A} (h : i b ∣ i a) : b ∣ a := by sorry
