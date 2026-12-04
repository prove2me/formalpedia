-- Prove2me | Theorems.hex_f0.hex_93.Thm_GlobalTheory_OnCoord_cx_eq_zero
-- name    : GlobalTheory.OnCoord.cx_eq_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T04:48:02.473333+00:00
-- url     : https://prove2.me/theorems/f093e262-95c7-5c54-96f9-1d5218c809c5
-- title:
--   On Coord: cx eq zero
-- statement:
--   The On Coord construction uses the cx eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SignAtBasePlaceEqEmbedding.lean#L22-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SignAtBasePlaceEqEmbedding.lean#L22-L34

import Mathlib
import Definitions.hex_ea.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ThetaSeriesTies
import Definitions.hex_e9.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LiftWeightComplexPointEqTwist
import Definitions.hex_0f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClassPresBasic
import Definitions.hex_2a.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrthGoodSubProj
import Definitions.hex_9c.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SignAtBasePlaceEqEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.OnCoord
open NumberField IsDedekindDomain Module
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.DivisionValues Formalism.EigenvalueLevelCeiling
open Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.IndefR.Cx
open GlobalTheory.FormTies GlobalTheory.OnTies
open GlobalTheory.OntoChain (coordMap thetaMat thetaOp liftLvl liftSub supLat Mir mirIncl uni mirToGL)
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.OnCoord.cx_eq_zero {K : Type} [Field K] [NumberField K] [StarRing K] {Bs : DefBase K} {A : DefAmb Bs} (X : CxData A)
    (hZ : X.RatZ) (j : Bs.J) (t : Bs.Tup) (f : A.FL j t)
    (hf : ∀ z ∈ X.Zl j t, inner ℂ (X.jL j t z) (X.jL j t f) = 0) : X.θ' j t (X.jL j t f) = 0 := by sorry
