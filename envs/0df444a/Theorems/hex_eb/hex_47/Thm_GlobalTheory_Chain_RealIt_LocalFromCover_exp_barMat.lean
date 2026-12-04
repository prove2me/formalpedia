-- Prove2me | Theorems.hex_eb.hex_47.Thm_GlobalTheory_Chain_RealIt_LocalFromCover_exp_barMat
-- name    : GlobalTheory.Chain.RealIt.LocalFromCover.exp_barMat
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:04:20.193951+00:00
-- url     : https://prove2.me/theorems/eb473510-153b-5571-8bf9-ff7ea2c9689f
-- title:
--   Local From Cover: exp bar Mat
-- statement:
--   The Local From Cover construction uses the exp bar Mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsLocalFockIntertwinerRealPlaceOfCoverContra.lean#L36-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsLocalFockIntertwinerRealPlaceOfCoverContra.lean#L36-L42

import Mathlib
import Definitions.hex_71.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChosenSeries
import Definitions.hex_a4.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NotTrivialAndTwist
import Definitions.hex_43.hex_46.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLocalFockIntertwinerRealPlaceOfCoverContra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Matrix GlobalTheory.Chain GlobalTheory.Chain.RealIt
open GlobalTheory.IndefiniteRowSideFullHecke.BarMatrix
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Chain GlobalTheory.Chain.RealIt GlobalTheory.Chain.RealIt.LocalFromCover

theorem GlobalTheory.Chain.RealIt.LocalFromCover.exp_barMat {p q n : ℕ} (e : Ix p q ≃ Fin n) (Z : Mat p q) (t : ℝ) :
    NormedSpace.exp (t • barMat e Z) = barMat e (NormedSpace.exp (t • Z)) := by sorry
