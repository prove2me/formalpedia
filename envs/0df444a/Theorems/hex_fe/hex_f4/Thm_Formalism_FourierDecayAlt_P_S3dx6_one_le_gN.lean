-- Prove2me | Theorems.hex_fe.hex_f4.Thm_Formalism_FourierDecayAlt_P_S3dx6_one_le_gN
-- name    : Formalism.FourierDecayAlt.P.S3dx6.one_le_gN
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:27:08.583245+00:00
-- url     : https://prove2.me/theorems/fef46f2a-e4d5-5502-b297-0863b3b58403
-- title:
--   S3dx6: one le g N
-- statement:
--   The S3dx6 construction uses the one le g N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MeasSgsPow.lean#L23-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MeasSgsPow.lean#L23-L24

import Definitions.hex_fc.hex_dd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegralAdjoint
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_14.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MeasSgsPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.S3dx6
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.S3dx6.one_le_gN (hNI : NormInv) {g : Mx k r} (hg : g ∈ UH (Hpk k r)) : 1 ≤ B.gN g := by sorry
