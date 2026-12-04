-- Prove2me | Theorems.hex_eb.hex_04.Thm_GlobalTheory_JetScale_scale_subD
-- name    : GlobalTheory.JetScale.scale_subD
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T03:10:45.334568+00:00
-- url     : https://prove2.me/theorems/eb046eac-1353-5447-b29f-612a4a1062e8
-- title:
--   Jet Scale: scale sub D
-- statement:
--   The Jet Scale construction uses the scale sub D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaJetMapWeightedTableScale.lean#L71-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaJetMapWeightedTableScale.lean#L71-L80

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_d3.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaJetMapWeightedTableScale
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.Ker MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.JetScale
variable {ι : Type} [Fintype ι] {a b : ℕ}

theorem GlobalTheory.JetScale.scale_subD (c : ι → ℂ) :
    (scaleVar (wDer (a := a) (b := b) c)).comp (subD ℂ ι a b) = (scaleVar (wCoord c)).comp (subD ℂ ι a b) := by sorry
