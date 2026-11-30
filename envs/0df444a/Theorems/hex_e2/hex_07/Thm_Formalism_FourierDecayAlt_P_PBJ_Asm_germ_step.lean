-- Prove2me | Theorems.hex_e2.hex_07.Thm_Formalism_FourierDecayAlt_P_PBJ_Asm_germ_step
-- name    : Formalism.FourierDecayAlt.P.PBJ.Asm.germ_step
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:17:57.906129+00:00
-- url     : https://prove2.me/theorems/e207b1e0-e76d-581c-bcab-c93d5ffe77e7
-- title:
--   Asm: germ step
-- statement:
--   The Asm construction uses the germ step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/KloostermanDensityOfParts.lean#L204-L288
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/KloostermanDensityOfParts.lean#L204-L288

import Definitions.hex_fb.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FubiniHeadLastPart
import Definitions.hex_e3.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivativeBoundInBanachSpace
import Definitions.hex_f9.hex_6f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BudgetTopConvergence
import Definitions.hex_c9.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InnerAveragingInputOfSliceData
import Definitions.hex_85.hex_a2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AveragingVanishes
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_a6.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KloostermanDensityOfParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBJ Formalism.FourierDecayAlt.P.PBJ.Asm

theorem Formalism.FourierDecayAlt.P.PBJ.Asm.germ_step (β : ℂ) (hβ : β ≠ 0) (p m : ℕ) (σh : Equiv.Perm (Fin p)) (dh : Fin p → ℂ)
    (hdh : ∀ i, dh i ≠ 0) (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    (Ψ : G.Mat (p + (m + 1 + 1)) → V) (hΨ : KCls Ψ)
    (hvan : ∀ t c : ℂ, t ≠ 0 → c ≠ 0 →
      G.OmBlock β (m + 1) (U.PhiTop (p := p) (s := m + 1 + 1) β σh dh Ψ) t c = 0)
    (t0 : ℂ) (ht0 : t0 ≠ 0) :
    G.OmLong β (m + 1) (U.PhiTop (p := p) (s := m + 1 + 1) β σh dh Ψ) t0 = 0 := by sorry
