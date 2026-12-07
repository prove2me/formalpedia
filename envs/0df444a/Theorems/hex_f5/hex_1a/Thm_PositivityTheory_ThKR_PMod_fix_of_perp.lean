-- Prove2me | Theorems.hex_f5.hex_1a.Thm_PositivityTheory_ThKR_PMod_fix_of_perp
-- name    : PositivityTheory.ThKR.PMod.fix_of_perp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:39:51.709237+00:00
-- url     : https://prove2.me/theorems/f51a0569-91ef-5bf7-9244-fa7f879f322d
-- title:
--   PMod: fix of perp
-- statement:
--   The PMod construction uses the fix of perp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/SiegelParMod.lean#L234-L265
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/SiegelParMod.lean#L234-L265

import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
import Definitions.hex_69.hex_fc.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelAbs
import Definitions.hex_4b.hex_37.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelMod
import Definitions.hex_9c.hex_63.Def_Development_WeilBound_ThetaLifts_FrameEstimates_LeHeightOfIsTorusElt
import Definitions.hex_aa.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AddHaarLeftRightMulAdelicMatricesModule
import Definitions.hex_b6.hex_87.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelParMod
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.SiegelSet GlobalTheory.Orb Matrix
open Formalism.UG (cT)
open PositivityTheory.ThKEst PositivityTheory.ThKEst.Sieg
open PositivityTheory PositivityTheory.ThKR PositivityTheory.ThKR.PMod
open PositivityTheory.ThKR.Sieg (Fr eich scalM msMat)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
attribute [local instance] tr_RE t2_space_adele_tensor lc_RE sc_RE msMat
attribute [local instance] PositivityTheory.ThKR.PMod.bsMat
attribute [local instance] PositivityTheory.ThKR.PMod.invTwo
variable (σ : E →ₐ[F] E)
variable {σ} {n r : ℕ} {J : Matrix (Fin n) (Fin n) E} {X Y : Matrix (Fin n) (Fin r) E}

theorem PositivityTheory.ThKR.PMod.fix_of_perp {k : ℕ} (hk : k ≤ r) {R : Type} [CommRing R] (s : R →+* R) (J' : Matrix (Fin n) (Fin n) R)
    (A B : Matrix (Fin n) (Fin r) R) (M : Matrix (Fin n) (Fin n) R) (d d' : Fin r → R)
    (hA : M * A = A * diagonal d) (hB : M * B = B * diagonal d') (hd : ∀ l : Fin r, k ≤ l.val → d l = 1)
    (hd' : ∀ l : Fin r, k ≤ l.val → d' l = 1) (hV : M * projP s J' A B = projP s J' A B) {m : ℕ}
    (Z : Matrix (Fin n) (Fin m) R) (h1 : cT s (colK hk A) * J' * Z = 0) (h2 : cT s (colK hk B) * J' * Z = 0) :
    M * Z = Z := by sorry
