-- Prove2me | Theorems.hex_f8.hex_cc.Thm_Formalism_FourierDecayAlt_P_PBH_mrel_Tm
-- name    : Formalism.FourierDecayAlt.P.PBH.mrel_Tm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:29:10.600161+00:00
-- url     : https://prove2.me/theorems/f8cc46c9-8cd5-501f-8c21-d2147bb77d4c
-- title:
--   PBH: mrel Tm
-- statement:
--   The PBH construction uses the mrel Tm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MrelConjTranspose.lean#L130-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MrelConjTranspose.lean#L130-L137

import Definitions.hex_9f.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftVectorZeroBlock
import Definitions.hex_3b.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MrelConjTranspose
import Theorems.hex_8e.hex_25.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_ci

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBH
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k ρ : ℕ}
variable {V V' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
variable {T : V →ₗ[ℂ] V'}

theorem Formalism.FourierDecayAlt.P.PBH.mrel_Tm (Y : ℂ) {p c ci : Pr V} {p' c' ci' : Pr V'} (hp : Rel T p p') (hc : Rel T c c') (hci : Rel T ci ci') :
    MRel T (Formalism.YangianSpanCharacter.T.Tm Y p c ci) (Formalism.YangianSpanCharacter.T.Tm Y p' c' ci') := by sorry
