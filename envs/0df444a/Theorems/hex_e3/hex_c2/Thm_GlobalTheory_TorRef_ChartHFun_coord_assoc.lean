-- Prove2me | Theorems.hex_e3.hex_c2.Thm_GlobalTheory_TorRef_ChartHFun_coord_assoc
-- name    : GlobalTheory.TorRef.ChartHFun.coord_assoc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:33:33.377958+00:00
-- url     : https://prove2.me/theorems/e3c2fc5a-7a93-5383-9019-361e98b38a0b
-- title:
--   Chart HFun: coord assoc
-- statement:
--   The Chart HFun construction uses the coord assoc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ConeLinearFormPositivity.lean#L48-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ConeLinearFormPositivity.lean#L48-L57

import Mathlib
import Definitions.hex_a4.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TraitOrdOfTraitOrdPt
import Definitions.hex_d7.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelFormAlongDvr
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Definitions.hex_1c.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCdvrMkLeContinuum
import Definitions.hex_12.hex_3d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_RegKrull
import Definitions.hex_87.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalizationAtPrimeIsDiscreteValuationRingOfHeig
import Definitions.hex_45.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConeLinearFormPositivity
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
variable {R : Type} [CommRing R] [IsDomain R] (Dg : DegPre R)
variable {Dg}

theorem GlobalTheory.TorRef.ChartHFun.coord_assoc {W : Type} [CommRing W] {g : R →+* W} {ϖ : W} {be : LinearMap.BilinForm ℤ Dg.X}
    (hF : FormAt Dg g ϖ be) {y : Dg.X} {s : R} (hs : PsiCoord Dg y s) :
    Associated (g s) (ϖ ^ (be y y / 2).toNat) ∧ be y y = 2 * ((be y y / 2).toNat : ℤ) := by sorry
