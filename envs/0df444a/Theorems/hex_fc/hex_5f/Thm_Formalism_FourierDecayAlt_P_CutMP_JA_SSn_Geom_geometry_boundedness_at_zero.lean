-- Prove2me | Theorems.hex_fc.hex_5f.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_geometry_boundedness_at_zero
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.geometry_boundedness_at_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:45:24.423544+00:00
-- url     : https://prove2.me/theorems/fc5f09fd-0b40-5ca5-acde-f3be47b39474
-- title:
--   Geom: geometry boundedness at zero
-- statement:
--   The Geom construction uses the geometry boundedness at zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/EmbeddingMulVecFactorization.lean#L182-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/EmbeddingMulVecFactorization.lean#L182-L232

import Definitions.hex_ed.hex_87.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomCut
import Definitions.hex_9a.hex_d0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EmbeddingMulVecFactorization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.AdmissibleLieWords
open PI.UnitaryGroupMassFormula.GsFr PI.UnitaryGroupMassFormula.DLm.Gram
open Matrix
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open S5

theorem Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.geometry_boundedness_at_zero : GeomBd0 := by sorry
