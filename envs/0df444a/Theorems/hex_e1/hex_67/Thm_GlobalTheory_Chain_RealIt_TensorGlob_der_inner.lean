-- Prove2me | Theorems.hex_e1.hex_67.Thm_GlobalTheory_Chain_RealIt_TensorGlob_der_inner
-- name    : GlobalTheory.Chain.RealIt.TensorGlob.der_inner
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T20:22:59.059102+00:00
-- url     : https://prove2.me/theorems/e167a6b3-5c59-52ba-8785-4e6d8d30b023
-- title:
--   Tensor Glob: der inner
-- statement:
--   The Tensor Glob construction uses the der inner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsGlobalFockIntertwinerTensorRealPlaces.lean#L86-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsGlobalFockIntertwinerTensorRealPlaces.lean#L86-L90

import Mathlib
import Definitions.hex_71.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChosenSeries
import Definitions.hex_de.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsGlobalFockIntertwinerTensorRealPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Matrix GlobalTheory.Chain GlobalTheory.Chain.RealIt
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Chain GlobalTheory.Chain.RealIt GlobalTheory.Chain.RealIt.TensorGlob
variable {D : D7}
variable {V : HSp D} {S : D.what₂.Tau → SPar}

theorem GlobalTheory.Chain.RealIt.TensorGlob.der_inner {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {c : ℝ → H} {y : H}
    (h : HasDerivAt c y 0) (w : H) (k : ℂ) : HasDerivAt (fun t => ⟪w, c t⟫_ℂ * k) (⟪w, y⟫_ℂ * k) 0 := by sorry
