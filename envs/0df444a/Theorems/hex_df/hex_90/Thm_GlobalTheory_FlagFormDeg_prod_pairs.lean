-- Prove2me | Theorems.hex_df.hex_90.Thm_GlobalTheory_FlagFormDeg_prod_pairs
-- name    : GlobalTheory.FlagFormDeg.prod_pairs
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:01:26.889858+00:00
-- url     : https://prove2.me/theorems/df903a1e-0924-55e7-bc24-698ae64cb3b4
-- title:
--   Flag Form Deg: prod pairs
-- statement:
--   The Flag Form Deg construction uses the prod pairs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagDegreeEqFormDegree.lean#L197-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagDegreeEqFormDegree.lean#L197-L219

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_ee.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqFormDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.FlagPoly GlobalTheory.FlagForm Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagFormDeg
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}

theorem GlobalTheory.FlagFormDeg.prod_pairs :
    (∏ e ∈ pairs ι N, ∑ x, C (inc e x) * X x : Pol ι N) =
      C ((-1) ^ dimFl ι N) * ∑ σ : ι → Equiv.Perm (Fin N),
        monomial (permExp σ) (∏ τ, ((Equiv.Perm.sign (σ τ) : ℤ) : ℝ)) := by sorry
