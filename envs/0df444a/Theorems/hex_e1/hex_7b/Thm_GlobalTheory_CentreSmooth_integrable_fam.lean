-- Prove2me | Theorems.hex_e1.hex_7b.Thm_GlobalTheory_CentreSmooth_integrable_fam
-- name    : GlobalTheory.CentreSmooth.integrable_fam
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T02:09:46.64214+00:00
-- url     : https://prove2.me/theorems/e17bbcfb-ed9a-5ca6-ad6a-5604c62a6bcb
-- title:
--   Centre Smooth: integrable fam
-- statement:
--   The Centre Smooth construction uses the integrable fam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentreEnvelopingAlgebraCommuteRealLieSmoothing.lean#L108-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentreEnvelopingAlgebraCommuteRealLieSmoothing.lean#L108-L114

import Mathlib
import Definitions.hex_b0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemSpanK
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_26.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FderivIntegralMulKernelApplyStatement
import Definitions.hex_6e.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentreEnvelopingAlgebraCommuteRealLieSmoothing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.CuspQuot GlobalTheory.AutGrowth MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CentreSmooth
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
variable (ν : Measure (Lie E a)) [ν.IsAddHaarMeasure]

theorem GlobalTheory.CentreSmooth.integrable_fam {G : Lie E a → Cv E a} (hG : JS G) {α : Lie E a → ℂ} (hα : IsTest (invSet E a) α)
    (x : Lie E a) : Integrable (fun y => α y * (G y).1 x) ν := by sorry
