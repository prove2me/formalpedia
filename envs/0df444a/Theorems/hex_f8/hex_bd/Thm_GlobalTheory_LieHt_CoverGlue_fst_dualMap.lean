-- Prove2me | Theorems.hex_f8.hex_bd.Thm_GlobalTheory_LieHt_CoverGlue_fst_dualMap
-- name    : GlobalTheory.LieHt.CoverGlue.fst_dualMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:52:42.009269+00:00
-- url     : https://prove2.me/theorems/f8bd1094-682c-55ac-b20f-ea66a6aa83e2
-- title:
--   Cover Glue: fst dual Map
-- statement:
--   The Cover Glue construction uses the fst dual Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralPointOfLocalCover.lean#L17-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralPointOfLocalCover.lean#L17-L22

import Mathlib
import Definitions.hex_75.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieLatticeLocalBasisDescription
import Definitions.hex_36.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LnStepFalse
import Definitions.hex_da.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralPointOfLocalCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.Pj
open GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.Toroidal GlobalTheory.LocM.Frm GlobalTheory.HeightParts
open GlobalTheory.GradedNorm GlobalTheory.LieHt
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.LieSmooth
open MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Semi
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LieHt GlobalTheory.LieHt.CoverGlue

theorem GlobalTheory.LieHt.CoverGlue.fst_dualMap {R F : Type} [CommRing R] [CommRing F] (f : R →+* F) :
    spMap f ≫ spMap (TrivSqZeroExt.fstHom R R R).toRingHom =
      spMap (TrivSqZeroExt.fstHom F F F).toRingHom ≫ spMap (dualMap f) := by sorry
