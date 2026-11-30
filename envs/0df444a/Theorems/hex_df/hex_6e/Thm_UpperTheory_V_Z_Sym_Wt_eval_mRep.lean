-- Prove2me | Theorems.hex_df.hex_6e.Thm_UpperTheory_V_Z_Sym_Wt_eval_mRep
-- name    : UpperTheory.V.Z.Sym.Wt.eval_mRep
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:29:57.322601+00:00
-- url     : https://prove2.me/theorems/df6e819c-f343-47fb-b298-faf27995e689
-- title:
--   Wt: eval m Rep
-- statement:
--   The Wt construction uses the eval m Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/WeightTraceProducts/RepGApply.lean#L83-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/WeightTraceProducts/RepGApply.lean#L83-L84

import Mathlib
import Definitions.hex_6c.hex_18.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_WeightTraceProducts_RepGApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial NumberField
open scoped Matrix
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Wt
variable {K : Type} {d : ℕ}
variable [Fintype K]

theorem UpperTheory.V.Z.Sym.Wt.eval_mRep (n : K → ℕ) (g : K → GL (Fin d) ℂ) (P : MH d n) (x : K × Fin d → ℂ) :
    eval x (mRep d n g P).1 = eval (act g x) P.1 := by sorry
