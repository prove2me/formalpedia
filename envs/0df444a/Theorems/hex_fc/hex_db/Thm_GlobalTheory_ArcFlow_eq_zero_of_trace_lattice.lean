-- Prove2me | Theorems.hex_fc.hex_db.Thm_GlobalTheory_ArcFlow_eq_zero_of_trace_lattice
-- name    : GlobalTheory.ArcFlow.eq_zero_of_trace_lattice
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:23:27.824401+00:00
-- url     : https://prove2.me/theorems/fcdba788-cc50-54c1-ba0a-fc72058c7f88
-- title:
--   Arc Flow: eq zero of trace lattice
-- statement:
--   The Arc Flow construction uses the eq zero of trace lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/EqZeroOfTraceLattice.lean#L125-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/EqZeroOfTraceLattice.lean#L125-L132

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_0e.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsIntegralDiscrMulOfTraceInt
import Definitions.hex_1a.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_HermitianTraceFormVanishing
import Definitions.hex_61.hex_86.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_EqZeroOfTraceLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing GlobalTheory.ArcQ
open GlobalTheory GlobalTheory.ArcFlow
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {r : ℕ} (X : Data E r)

theorem GlobalTheory.ArcFlow.eq_zero_of_trace_lattice (w : Fin r → E)
    (h : ∀ v ∈ X.Λ, Algebra.trace ℚ E (X.ξ0 * herm X.Gm w v) = 0) : w = 0 := by sorry
