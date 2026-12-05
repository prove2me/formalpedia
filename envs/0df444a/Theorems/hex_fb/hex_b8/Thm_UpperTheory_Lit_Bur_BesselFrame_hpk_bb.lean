-- Prove2me | Theorems.hex_fb.hex_b8.Thm_UpperTheory_Lit_Bur_BesselFrame_hpk_bb
-- name    : UpperTheory.Lit.Bur.BesselFrame.hpk_bb
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T20:44:39.78808+00:00
-- url     : https://prove2.me/theorems/fbb8a6fd-1bb1-5f3f-b2ac-93185d5e87da
-- title:
--   Bessel Frame: hpk bb
-- statement:
--   The Bessel Frame construction uses the hpk bb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/BesselModels/HyperbolicFrameCongruentSplitHermGram.lean#L99-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/BesselModels/HyperbolicFrameCongruentSplitHermGram.lean#L99-L109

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
variable {m r : ℕ}
open Formalism.QuantumDeterminants

theorem UpperTheory.Lit.Bur.BesselFrame.hpk_bb (a b : Fin m) : Hpk m r (PI.HwUniqW.bl m r a) (PI.HwUniqW.bl m r b) =
    (1 : Matrix (Fin m) (Fin m) ℂ) a b := by sorry
