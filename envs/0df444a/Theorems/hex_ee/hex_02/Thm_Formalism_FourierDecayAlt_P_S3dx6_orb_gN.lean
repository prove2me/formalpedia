-- Prove2me | Theorems.hex_ee.hex_02.Thm_Formalism_FourierDecayAlt_P_S3dx6_orb_gN
-- name    : Formalism.FourierDecayAlt.P.S3dx6.orb_gN
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:27:08.300988+00:00
-- url     : https://prove2.me/theorems/ee02dfd8-8e62-5747-bf4b-c645c3cd83bd
-- title:
--   S3dx6: orb g N
-- statement:
--   The S3dx6 construction uses the orb g N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MeasSgsPow.lean#L152-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MeasSgsPow.lean#L152-L167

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

theorem Formalism.FourierDecayAlt.P.S3dx6.orb_gN (hJC : JF.JConv) {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] (D : B.RealPlaceData k r Wp Wq) (hNI : NormInv) {b : ℝ}
    (hThr : JF.TransportedAlt k r b 0) {γ : Mx k r} (hγ : γ ∈ JF.Om k r D.z D.z') :
    Integrable (fun p => B.gN (B.sgs p γ) ^ (-b)) D.μSS := by sorry
