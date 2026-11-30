-- Prove2me | Theorems.hex_e8.hex_e1.Thm_PI_LocMassTypW_WGramP_hermitian_form_standard_frame_vanishes
-- name    : PI.LocMassTypW.WGramP.hermitian_form_standard_frame_vanishes
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:28:57.366359+00:00
-- url     : https://prove2.me/theorems/e8e1dce0-b1b7-4910-9f76-8f5ea2c60ab6
-- title:
--   WGram P: hermitian form standard frame vanishes
-- statement:
--   The WGram P construction uses the hermitian form standard frame vanishes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/HermitianFormStandardFrameVanishes.lean#L53-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/HermitianFormStandardFrameVanishes.lean#L53-L70

import Definitions.hex_57.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_WField
import Definitions.hex_a1.hex_dc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_HermitianFormStandardFrameVanishes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LocMassTypW PI.LocMassTypW.WGramP
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain Matrix
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)

theorem PI.LocMassTypW.WGramP.hermitian_form_standard_frame_vanishes (hCM : IsCMExt F E σ) (hJ : IsHermND σ J) {r : ℕ} (P : Frame E n r) (T : F)
    (hP : P.IsStd σ J T) (c d : Fin (r + 1)) (hcd : ¬ (c = Fin.last r ∧ d = Fin.last r)) :
    hE σ J (F0 P c) (F0 P d) = 0 := by sorry
