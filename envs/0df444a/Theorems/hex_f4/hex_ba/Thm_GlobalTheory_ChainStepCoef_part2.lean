-- Prove2me | Theorems.hex_f4.hex_ba.Thm_GlobalTheory_ChainStepCoef_part2
-- name    : GlobalTheory.ChainStepCoef.part2
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:42:23.386147+00:00
-- url     : https://prove2.me/theorems/f4ba5cea-ff8e-572a-9f1d-83725b7993be
-- title:
--   Chain Step Coef: part2
-- statement:
--   The Chain Step Coef construction uses the part2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WeilRepChainStepMatrixCoefficientTwisted.lean#L73-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WeilRepChainStepMatrixCoefficientTwisted.lean#L73-L89

import Mathlib
import Definitions.hex_2b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BorelParam
import Definitions.hex_fd.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IpOmOm
import Definitions.hex_2b.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LinearChangeOfVariablesLocalFieldMatrix
import Definitions.hex_7f.hex_86.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricDatumEigenvectorTwoBlockParahoricStatement
import Definitions.hex_e6.hex_51.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemIntegralGLOfInParahoricDatumSupportMulBlockDiStatement
import Definitions.hex_6d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricDatumTorusIntegrandEqIndicatorStatement
import Definitions.hex_69.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeasureParahoricDatumSupportStatement
import Definitions.hex_5e.hex_74.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilRepChainStepMatrixCoefficientTwisted
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound
noncomputable section
open GlobalTheory GlobalTheory.ChainStepCoef

theorem GlobalTheory.ChainStepCoef.part2 (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [MeasurableSpace k] (ν : Measure k)
    (A D E : Type) [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
    (ξ μ : kˣ →* ℂˣ) (x : GL A k) (y : GL D k) :
    ip ν (om μ (emb₂ k (Equiv.refl (A ⊕ D)) (x, y)) (1 : GL (A ⊕ E) k) (datum ξ))
      (datum ξ : Matrix (A ⊕ E) (A ⊕ D) k → ℂ) ≠ 0 → x ∈ KO k A := by sorry
