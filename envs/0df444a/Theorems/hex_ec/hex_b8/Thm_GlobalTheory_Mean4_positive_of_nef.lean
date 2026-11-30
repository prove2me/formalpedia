-- Prove2me | Theorems.hex_ec.hex_b8.Thm_GlobalTheory_Mean4_positive_of_nef
-- name    : GlobalTheory.Mean4.positive_of_nef
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:44:24.080799+00:00
-- url     : https://prove2.me/theorems/ecb85df8-7f90-5a34-9474-f9156491a046
-- title:
--   Mean4: positive of nef
-- statement:
--   The Mean4 construction uses the positive of nef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GapNonnegOfDominant.lean#L29-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GapNonnegOfDominant.lean#L29-L38

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_a9.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NewPrimesSetDescription
import Definitions.hex_af.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GapNonnegOfDominant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
open scoped ComplexOrder
open GlobalTheory GlobalTheory.Mean4

theorem GlobalTheory.Mean4.positive_of_nef : ∀ (D : D7) (V : DivX D) (P : DIV.Align.PrinLev V) (S : HS D) (κ : V.Lev), HidaSetting D V S κ → DIV.Align.LevB P κ → NefHodgeTateLattices V P → Conclusion2 V P → ∀ A : SlopeTestRemainingChoices (V.shv S κ), (∀ (B : ℝ) (u : Wt (V.shv S κ)) (s : ℚ), 2 ≤ B → IsRat _ u → 0 < s → (∀ p ∈ setB (V.shv S κ) B, NefHT (V.shv S κ) p (A.sh u s)) → (∀ p : ℕ, p.Prime → p ∉ setB (V.shv S κ) B → NefDR (V.shv S κ) p (A.sh u s)) → (V.shv S κ).nefFib ((V.shv S κ).Mbar B u s)) → (∀ Λ : ℝ, ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ B : ℝ, 2 ≤ B → ∀ (u : Wt (V.shv S κ)) (s : ℚ), IsRat _ u → supAbs _ u ≤ Λ → 0 < s → (s : ℝ) ≤ s₀ → Dominant _ (A.sh u s) → (V.shv S κ).semipos ((V.shv S κ).Mbar B u s)) → Positive A := by sorry
