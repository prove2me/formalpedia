-- Prove2me | Theorems.hex_ed.hex_3d.Thm_GlobalTheory_LeviFactor_Model_isIsotropicFlag_siegel
-- name    : GlobalTheory.LeviFactor.Model.isIsotropicFlag_siegel
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:24:29.034091+00:00
-- url     : https://prove2.me/theorems/ed3d7452-eab3-576e-979a-167b185a9e51
-- title:
--   Model: is Isotropic Flag siegel
-- statement:
--   The Model construction uses the is Isotropic Flag siegel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/NegNotMemSpecialLinearPartUnitaryOneOne.lean#L113-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/NegNotMemSpecialLinearPartUnitaryOneOne.lean#L113-L122

import Mathlib
import Definitions.hex_2b.hex_33.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_UPartBot
import Definitions.hex_bd.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NegNotMemSpecialLinearPartUnitaryOneOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagLeviGroup GlobalTheory.RealInd GlobalTheory.FlagMeas.Model
open GlobalTheory GlobalTheory.LeviFactor GlobalTheory.LeviFactor.Model
variable {n a : ℕ} {ε : Fin n → Bool} {j : Fin a → ℕ} {W : Flag n a}

theorem GlobalTheory.LeviFactor.Model.isIsotropicFlag_siegel : IsIsoFlag e4 ![2] W4 := by sorry
