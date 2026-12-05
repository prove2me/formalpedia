-- Prove2me | Theorems.hex_e8.hex_f3.Thm_UpperTheory_Lit_Bur_BesselFrame_bf_symm
-- name    : UpperTheory.Lit.Bur.BesselFrame.bf_symm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T20:43:24.417987+00:00
-- url     : https://prove2.me/theorems/e8f37e1d-4b8a-51be-8390-e2f0ee513cb0
-- title:
--   Bessel Frame: bf symm
-- statement:
--   The Bessel Frame construction uses the bf symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/BesselModels/HyperbolicFrameCongruentSplitHermGram.lean#L135-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/BesselModels/HyperbolicFrameCongruentSplitHermGram.lean#L135-L138

import Mathlib
import Definitions.hex_1c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFrameTranslatedPerpOfIsFrame
import Definitions.hex_94.hex_92.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_HyperbolicFrameCongruentSplitHermGram
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.RealBessel GlobalTheory.BesselMapOne Formalism.L2.Theta GlobalTheory.SmVec
noncomputable section
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Bur UpperTheory.Lit.Bur.BesselFrame
variable {n : Type} [Fintype n]

theorem UpperTheory.Lit.Bur.BesselFrame.bf_symm {J : Matrix n n ℂ} (hH : Jᴴ = J) (u v : n → ℂ) : bf J v u = star (bf J u v) := by sorry
