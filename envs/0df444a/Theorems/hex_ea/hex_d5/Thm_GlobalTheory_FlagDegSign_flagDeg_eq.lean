-- Prove2me | Theorems.hex_ea.hex_d5.Thm_GlobalTheory_FlagDegSign_flagDeg_eq
-- name    : GlobalTheory.FlagDegSign.flagDeg_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:33:49.155449+00:00
-- url     : https://prove2.me/theorems/ead5de84-d109-4dca-b6b8-4102edba565e
-- title:
--   Flag Deg Sign: flag Deg eq
-- statement:
--   The Flag Deg Sign construction uses the flag Deg eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagDegreePosRegularDominant.lean#L45-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagDegreePosRegularDominant.lean#L45-L66

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_1f.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreePosRegularDominant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
open GlobalTheory GlobalTheory.FlagDegSign
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}

theorem GlobalTheory.FlagDegSign.flagDeg_eq (lam : ι → Fin N → ℝ) :
    flagDeg ι N lam = ((permExp (fun _ : ι => (1 : Equiv.Perm (Fin N)))).multinomial : ℝ) *
      ∏ τ, ∏ i, ∏ j > i, (lam τ i - lam τ j) := by sorry
