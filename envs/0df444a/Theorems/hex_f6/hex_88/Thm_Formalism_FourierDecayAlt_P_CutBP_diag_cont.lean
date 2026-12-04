-- Prove2me | Theorems.hex_f6.hex_88.Thm_Formalism_FourierDecayAlt_P_CutBP_diag_cont
-- name    : Formalism.FourierDecayAlt.P.CutBP.diag_cont
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T14:16:39.917327+00:00
-- url     : https://prove2.me/theorems/f68800de-55af-509a-980a-a7bf6a2a00c7
-- title:
--   Cut BP: diag cont
-- statement:
--   The Cut BP construction uses the diag cont property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GermContinuity.lean#L36-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GermContinuity.lean#L36-L38

import Definitions.hex_e7.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermParts
import Definitions.hex_d0.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormsJointContinuity
import Definitions.hex_2d.hex_cc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermContinuity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
open scoped ComplexConjugate ENNReal
noncomputable section
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]

theorem Formalism.FourierDecayAlt.P.CutBP.diag_cont {f : ℂ × ℂ → ℂ} (hf : ContinuousOn f (({0}ᶜ : Set ℂ) ×ˢ ({0}ᶜ : Set ℂ))) :
    ContinuousOn (fun z : ℂ => f (z, z)) {0}ᶜ := by sorry
