-- Prove2me | Theorems.hex_de.hex_74.Thm_GlobalTheory_EigTie_plRed_eq
-- name    : GlobalTheory.EigTie.plRed_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:40:54.25808+00:00
-- url     : https://prove2.me/theorems/de746942-2c77-5596-a9a0-172f372e0b96
-- title:
--   Eig Tie: pl Red eq
-- statement:
--   The Eig Tie construction uses the pl Red eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/CharpolyEqOfIsRowPar.lean#L29-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/CharpolyEqOfIsRowPar.lean#L29-L32

import Mathlib
import Definitions.hex_95.hex_a3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GoodIdempotentFixesMemGoodTypeSpace
import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InjPrimeTo
import Definitions.hex_2d.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ConcreteTwistFrameExtraExcludedOverSmallPrimes
import Definitions.hex_df.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOfFinOrderFbar
import Definitions.hex_e5.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyResidueFieldUnitBallEquiv
import Definitions.hex_bb.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSemisimplificationMatrixRepSameCharpoly
import Definitions.hex_bb.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CharpolyEqOfIsRowPar
import Theorems.hex_5e.hex_38.Thm_GlobalTheory_Triple_Reading_Induces_resChar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EigTie
open NumberField IsDedekindDomain Polynomial Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N
open GlobalTheory.Triple (IsParam IsResidual FbAt)
open GlobalTheory.HeightCounting (RowSide PlSide IotaOk setTy factRes)
open GlobalTheory.IndefiniteRowSideFullHecke.RayClassPrimeCounting (IsGaloisRepOf Zbar GalE OnW)
variable {D : D7}

theorem GlobalTheory.EigTie.plRed_eq (Pl : PlSide D) (w : D.what₂.places.Pl) (z : Zbar (D.what₂.places.resChar w)) :
    plRed Pl w z = Formalism.L2.NT.redThrough (Pl.plB w) (Pl.plκ w) (Pl.ι w z) := by sorry
