-- Prove2me | Theorems.hex_e2.hex_8e.Thm_Formalism_L2_SG_Pf_NormSteps_LeviFramePf_reference_frame_gram_congruence
-- name    : Formalism.L2.SG.Pf.NormSteps.LeviFramePf.reference_frame_gram_congruence
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T15:25:34.337155+00:00
-- url     : https://prove2.me/theorems/e28e355a-4a2f-5306-8b78-0bf61f4f340c
-- title:
--   Levi Frame Pf: reference frame gram congruence
-- statement:
--   The Levi Frame Pf construction uses the reference frame gram congruence property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/NormStepsLeviFrame.lean#L509-L528
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/NormStepsLeviFrame.lean#L509-L528

import Mathlib
import Definitions.hex_d1.hex_3d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormStepsLeviOntoS
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_e4.hex_9e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormStepsLeviFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NormSteps
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Pf.NormSteps.LeviFramePf
open Formalism.L2.SG.Pf.unitaryCongruence
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (u : D.what₂.Word)

theorem Formalism.L2.SG.Pf.NormSteps.LeviFramePf.reference_frame_gram_congruence (k l : (Fin D.R.rS ⊕ Fin D.R.rS) ⊕ Unit) :
    ZMod' X.B.I X.B.g (hA X.B.I (referenceFrameFamily X k) (referenceFrameFamily X l) - hyperbolicMinusOneMatrix (X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) D.R.rS k l) := by sorry
