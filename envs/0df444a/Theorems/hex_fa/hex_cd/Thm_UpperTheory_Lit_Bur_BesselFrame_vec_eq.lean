-- Prove2me | Theorems.hex_fa.hex_cd.Thm_UpperTheory_Lit_Bur_BesselFrame_vec_eq
-- name    : UpperTheory.Lit.Bur.BesselFrame.vec_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T20:43:36.8268+00:00
-- url     : https://prove2.me/theorems/facd9edd-69f5-5f69-8dee-0e52bac093ff
-- title:
--   Bessel Frame: vec eq
-- statement:
--   The Bessel Frame construction uses the vec eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/BesselModels/HyperbolicFrameCongruentSplitHermGram.lean#L148-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/BesselModels/HyperbolicFrameCongruentSplitHermGram.lean#L148-L153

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

theorem UpperTheory.Lit.Bur.BesselFrame.vec_eq {p : Type} [Fintype p] (J : Matrix n n ℂ) (A : Matrix n p ℂ) (y : n → ℂ) (a : p) :
    ((Aᴴ * J) *ᵥ y) a = bf J (fun i => A i a) y := by sorry
