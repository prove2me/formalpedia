-- Prove2me | Theorems.hex_fe.hex_31.Thm_PositivityTheory_RgHe3_CasimirBoundOperators_comm_uOp
-- name    : PositivityTheory.RgHe3.CasimirBoundOperators.comm_uOp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T14:31:05.941149+00:00
-- url     : https://prove2.me/theorems/fe31fee9-dce9-5072-862d-e4ffd445c906
-- title:
--   Casimir Bound Operators: comm u Op
-- statement:
--   The Casimir Bound Operators construction uses the comm u Op property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/RealInnerProducts/CasimirBoundOfInputs.lean#L90-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/RealInnerProducts/CasimirBoundOfInputs.lean#L90-L92

import Definitions.hex_98.hex_6e.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Commutant
import Definitions.hex_a6.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Unitary
import Definitions.hex_66.hex_e8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirAlgebra_MulMulSubMulMulEqAdd
import Definitions.hex_aa.hex_a3.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_RealInnerProducts_CasimirBoundOfInputs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgHe3
open ReciprocityTheory.ChartRestriction.DS
open PositivityTheory.RgHe3.CasimirBoundOperators
variable {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
variable {Ω : Module.End ℂ M}

theorem PositivityTheory.RgHe3.CasimirBoundOperators.comm_uOp {f : Module.End ℂ M} (hf : ∀ x, f (Ω x) = Ω (f x)) (κ : ℝ) (x : M) :
    f (uOp Ω κ x) = uOp Ω κ (f x) := by sorry
