-- Prove2me | Theorems.hex_f1.hex_95.Thm_GlobalTheory_TwSys_Test_galois_export_of_matrix_det_bounds
-- name    : GlobalTheory.TwSys.Test.galois_export_of_matrix_det_bounds
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T05:29:29.342282+00:00
-- url     : https://prove2.me/theorems/f195997f-44ab-5e68-973a-8458151dd388
-- title:
--   Test: galois export of matrix det bounds
-- statement:
--   The Test construction uses the galois export of matrix det bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/GaloisExportOfMatrixDetBounds.lean#L98-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/GaloisExportOfMatrixDetBounds.lean#L98-L115

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_1b.hex_29.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisExportOfMatrixDetBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen
open scoped ENNReal TensorProduct
open GlobalTheory GlobalTheory.TwSys GlobalTheory.TwSys.Test
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}

theorem GlobalTheory.TwSys.Test.galois_export_of_matrix_det_bounds (bkP : BKPh X) (hS : ThmS bkP) (hS4 : SelmerLengthsByDeterminant bkP) (h3 : ResidualBoundOddPrimes bkP) (hC : ThmC bkP) : GaloisSideTwistedSelmerAuxiliaryPrimes bkP := by sorry
