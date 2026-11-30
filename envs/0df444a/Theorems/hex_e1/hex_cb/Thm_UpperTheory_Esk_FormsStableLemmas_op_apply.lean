-- Prove2me | Theorems.hex_e1.hex_cb.Thm_UpperTheory_Esk_FormsStableLemmas_op_apply
-- name    : UpperTheory.Esk.FormsStableLemmas.op_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:07:55.49472+00:00
-- url     : https://prove2.me/theorems/e1cb9165-bf95-52bd-9a2c-21d88d87aefd
-- title:
--   Forms Stable Lemmas: op apply
-- statement:
--   The Forms Stable Lemmas construction uses the op apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/HolomorphicOnHalfPlaneFinsetSum.lean#L49-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/HolomorphicOnHalfPlaneFinsetSum.lean#L49-L50

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_00.hex_ec.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_HolomorphicOnHalfPlaneFinsetSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open UpperTheory UpperTheory.Esk UpperTheory.Esk.FormsStableLemmas
open UpperTheory.Esk
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I] (D : Dat F I Gf)
omit [Fintype I]

theorem UpperTheory.Esk.FormsStableLemmas.op_apply {ι : Type} [Fintype ι] (a : ι → Gf) (f : X I × Gf → ℂ) (p : X I × Gf) :
    Dat.Op a f p = ∑ i, f (p.1, p.2 * a i) := by sorry
