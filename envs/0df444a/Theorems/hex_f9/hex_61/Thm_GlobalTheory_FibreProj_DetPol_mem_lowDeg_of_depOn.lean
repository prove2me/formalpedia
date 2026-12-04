-- Prove2me | Theorems.hex_f9.hex_61.Thm_GlobalTheory_FibreProj_DetPol_mem_lowDeg_of_depOn
-- name    : GlobalTheory.FibreProj.DetPol.mem_lowDeg_of_depOn
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T18:13:57.766685+00:00
-- url     : https://prove2.me/theorems/f961cb7d-848b-562a-8476-1f9a8cf99b1a
-- title:
--   Det Pol: mem low Deg of dep On
-- statement:
--   The Det Pol construction uses the mem low Deg of dep On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialDetHermitianSumZero.lean#L67-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialDetHermitianSumZero.lean#L67-L69

import Mathlib
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_bb.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqMultiDiff
import Definitions.hex_07.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialDetHermitianSumZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.Points GlobalTheory.FibreProj
set_option autoImplicit false
open GlobalTheory GlobalTheory.FibreProj GlobalTheory.FibreProj.DetPol
variable (α β : Type) [Fintype α] [Fintype β]
variable {α β}

theorem GlobalTheory.FibreProj.DetPol.mem_lowDeg_of_depOn {k : ℕ} (T : Finset β) (hT : T.card ≤ k) (g : (α ⊕ β → ℤ) → ℂ)
    (hg : DepOn α β T g) : g ∈ lowDeg α β k := by sorry
