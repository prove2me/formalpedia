-- Prove2me | Theorems.hex_dc.hex_d2.Thm_P2M_GlobalTheory_FlatClosed_eval__I_I_1599f7ffe4c2
-- name    : P2M_GlobalTheory_FlatClosed_eval__I_I_1599f7ffe4c2
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:39:39.468967+00:00
-- url     : https://prove2.me/theorems/dcd2061a-de29-5134-afac-751f3e4de0cd
-- title:
--   P2 M Global Theory Flat Closed eval  I I 1599f7ffe4c2: P2 M Global Theory Flat Closed eval  I I 1599f7ffe4c2
-- statement:
--   The P2 M Global Theory Flat Closed eval  I I 1599f7ffe4c2 construction uses the P2 M Global Theory Flat Closed eval  I I 1599f7ffe4c2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RiemannFormClosed.lean#L77-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RiemannFormClosed.lean#L77-L81

import Mathlib
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
import Definitions.hex_2e.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousAndExistsConjChart
import Definitions.hex_f8.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodChartFormEquation
import Definitions.hex_58.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannFormClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl riem)
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.CxForm (hermMat eval₂ bas IsType Alt delAt dbarAt dz dzb coefwise)
open GlobalTheory.GoodMetric (coordVec)
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlatClosed
variable {n : ℕ}

theorem P2M_GlobalTheory_FlatClosed_eval__I_I_1599f7ffe4c2 (β : Alt n) (ξ η : V n) : eval₂ β (Complex.I • ξ) (Complex.I • η) = eval₂ β ξ η := by sorry

alias «GlobalTheory».«FlatClosed».«eval₂_I_I» := P2M_GlobalTheory_FlatClosed_eval__I_I_1599f7ffe4c2
