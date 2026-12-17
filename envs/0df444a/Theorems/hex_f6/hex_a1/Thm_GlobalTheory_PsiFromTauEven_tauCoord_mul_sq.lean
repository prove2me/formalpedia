-- Prove2me | Theorems.hex_f6.hex_a1.Thm_GlobalTheory_PsiFromTauEven_tauCoord_mul_sq
-- name    : GlobalTheory.PsiFromTauEven.tauCoord_mul_sq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T13:27:50.954024+00:00
-- url     : https://prove2.me/theorems/f6a1a370-731d-5486-a298-9b0251e2f5a2
-- title:
--   Psi From Tau Even: tau Coord mul sq
-- statement:
--   The Psi From Tau Even construction uses the tau Coord mul sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TauCoordMulSq.lean#L28-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TauCoordMulSq.lean#L28-L42

import Mathlib
import Definitions.hex_fd.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotOrdGeOfNotMem
import Definitions.hex_99.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnimodMod
import Definitions.hex_4c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSiegPull
import Definitions.hex_40.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharactersRestrictLinearToTraitUniformisation
import Definitions.hex_f1.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsInertiaMovesTameRootStatement
import Definitions.hex_69.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMonomialTrivialisationSqrtRefinedPolarised
import Definitions.hex_4f.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TauCoordinateEqUnitMulPsiQuotientStatement
import Definitions.hex_f1.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiEvenCoordinatesNegDifferByUnitStatement
import Definitions.hex_ed.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPsiCoordOfIsPsiCoord
import Definitions.hex_fc.hex_a2.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_GeneratorValues
import Definitions.hex_74.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AssociatedPsiCoordinatesOfTauUnits
import Definitions.hex_35.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TauCoordMulSq
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
open MonObj
open Classical
noncomputable section
open GlobalTheory GlobalTheory.PsiFromTauEven
open GlobalTheory.IndefiniteRowSideFullHecke.GeneratorValues

theorem GlobalTheory.PsiFromTauEven.tauCoord_mul_sq (A : Type) [CommRing A] [IsDomain A] [IsLocalRing A] (D : DegPre A) (hB : D.TauBimult)
    (hE : D.PsiEven) (y : D.X) (r : A) (hr : PsiCoord D y r) (x : (FractionRing A)ˣ) (hx : IsTauCoord D y (-y) x) :
    ∃ w : Aˣ, (x : FractionRing A) * algebraMap A (FractionRing A) r ^ 2 = algebraMap A (FractionRing A) w := by sorry
