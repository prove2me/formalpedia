-- Prove2me | Theorems.hex_ee.hex_df.Thm_UpperTheory_Lit_Bur_BesselFrame_hpk_es
-- name    : UpperTheory.Lit.Bur.BesselFrame.hpk_es
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T20:42:28.019671+00:00
-- url     : https://prove2.me/theorems/eedf1521-9ebe-517a-b8ff-cef222e8bd00
-- title:
--   Bessel Frame: hpk es
-- statement:
--   The Bessel Frame construction uses the hpk es property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/BesselModels/HyperbolicFrameCongruentSplitHermGram.lean#L89-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/BesselModels/HyperbolicFrameCongruentSplitHermGram.lean#L89-L98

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

theorem UpperTheory.Lit.Bur.BesselFrame.hpk_es (a b : Fin r) : Hpk m r (eI m r a) (esI m r b) = (1 : Matrix (Fin r) (Fin r) ℂ) a b := by sorry
