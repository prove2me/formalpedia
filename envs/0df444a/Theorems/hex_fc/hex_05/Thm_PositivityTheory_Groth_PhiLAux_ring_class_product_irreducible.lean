-- Prove2me | Theorems.hex_fc.hex_05.Thm_PositivityTheory_Groth_PhiLAux_ring_class_product_irreducible
-- name    : PositivityTheory.Groth.PhiLAux.ring_class_product_irreducible
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:00:05.757485+00:00
-- url     : https://prove2.me/theorems/fc05df36-2543-586a-a7e9-aab2c5842c0a
-- title:
--   Phi LAux: ring class product irreducible
-- statement:
--   The Phi LAux construction uses the ring class product irreducible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/GrothendieckRingPolynomial/ClassProductIrreducibleApply.lean#L111-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/GrothendieckRingPolynomial/ClassProductIrreducibleApply.lean#L111-L114

import Mathlib
import Definitions.hex_7a.hex_fb.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_SingleEqSmulSingle
import Definitions.hex_1e.hex_d7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinZelevinskyGL_TopAdm
import Definitions.hex_87.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LanglandsClassificationOrderFreeEquivStatement
import Definitions.hex_9a.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrderedFormsInterleaveSumStatement
import Definitions.hex_b9.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LanglandsInjectiveOfSocleStatement
import Definitions.hex_33.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductIrreducibleFiniteLengthStatement
import Definitions.hex_4e.hex_d1.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_ClassProductIrreducibleApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.M Zc.Cos
set_option synthInstance.maxHeartbeats 400000
open PositivityTheory PositivityTheory.Groth
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open PositivityTheory.Groth.PhiLAux
variable [Fact (Assoc k)] [Fact (Comm k)] [Fact (One k)]

theorem PositivityTheory.Groth.PhiLAux.ring_class_product_irreducible (hPL : ProdList k) {h N : ℕ} (x : Fin h → IrrGL k) (hd : ∑ a, (x a).1 = N) :
    toR (cl0 (prodIrr x hd)) = ∏ a, toR (sg (x a)) := by sorry
