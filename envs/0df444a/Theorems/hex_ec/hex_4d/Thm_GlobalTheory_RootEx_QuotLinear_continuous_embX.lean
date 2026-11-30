-- Prove2me | Theorems.hex_ec.hex_4d.Thm_GlobalTheory_RootEx_QuotLinear_continuous_embX
-- name    : GlobalTheory.RootEx.QuotLinear.continuous_embX
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T20:58:41.502701+00:00
-- url     : https://prove2.me/theorems/ec4d13df-103e-4dcf-9a66-9e702338650c
-- title:
--   Quot Linear: continuous emb X
-- statement:
--   The Quot Linear construction uses the continuous emb X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/QuotientIntegralLinear.lean#L28-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/QuotientIntegralLinear.lean#L28-L31

import Mathlib
import Definitions.hex_49.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SimpleSum
import Definitions.hex_62.hex_14.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SimpleSumRowCol
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_95.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentRadicalBasic
import Definitions.hex_39.hex_af.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_QuotientIntegralLinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.RootEx Topology
open scoped Pointwise
open GlobalTheory GlobalTheory.RootEx GlobalTheory.RootEx.QuotLinear
variable {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n : Type*} [Fintype n] [DecidableEq n] {c p : ℕ}

theorem GlobalTheory.RootEx.QuotLinear.continuous_embX : Continuous (embX c : GL n k → GL (n ⊕ Fin c) k) := by sorry
