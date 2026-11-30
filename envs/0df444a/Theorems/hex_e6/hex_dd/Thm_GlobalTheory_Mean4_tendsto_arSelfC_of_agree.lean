-- Prove2me | Theorems.hex_e6.hex_dd.Thm_GlobalTheory_Mean4_tendsto_arSelfC_of_agree
-- name    : GlobalTheory.Mean4.tendsto_arSelfC_of_agree
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:45:59.012748+00:00
-- url     : https://prove2.me/theorems/e6dd0f44-8d5b-5540-b7cd-7e3c486e0b8d
-- title:
--   Mean4: tendsto ar Self C of agree
-- statement:
--   The Mean4 construction uses the tendsto ar Self C of agree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SelfIntersectionLimitAtZero.lean#L34-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SelfIntersectionLimitAtZero.lean#L34-L58

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_49.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfIntersectionLimitAtZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
open GlobalTheory GlobalTheory.Mean4

theorem GlobalTheory.Mean4.tendsto_arSelfC_of_agree : ∀ (D : D7) (Y : ShimX D.what₂.Tau), ∀ (A : SlopeTestRemainingChoices Y), Agree A → ∀ B : ℝ, 2 ≤ B →
    ∀ u : Wt Y, IsRat Y u → RegDom u → ∀ c,
      Tendsto (fun s : ℚ => Y.arSelfC (Y.Mbar B u s) c) (𝓝[>] (0 : ℚ)) (𝓝 (evS Y (A.Ps B c) u 0)) := by sorry
