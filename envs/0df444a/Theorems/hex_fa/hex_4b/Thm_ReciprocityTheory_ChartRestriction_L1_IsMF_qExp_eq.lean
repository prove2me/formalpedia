-- Prove2me | Theorems.hex_fa.hex_4b.Thm_ReciprocityTheory_ChartRestriction_L1_IsMF_qExp_eq
-- name    : ReciprocityTheory.ChartRestriction.L1.IsMF.qExp_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T21:37:57.911794+00:00
-- url     : https://prove2.me/theorems/fa4b5e36-3434-4d54-8ecd-a5c23660cb72
-- title:
--   Is MF: q Exp eq
-- statement:
--   The Is MF construction uses the q Exp eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/UnramifiedIntegrals/ModQExpEq.lean#L13-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/UnramifiedIntegrals/ModQExpEq.lean#L13-L55

import Mathlib
import Definitions.hex_64.hex_f7.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModDefs
import Definitions.hex_36.hex_9a.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModBasic
import Definitions.hex_33.hex_28.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModEvalSer
import Definitions.hex_86.hex_4e.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModEvalMF
import Definitions.hex_a6.hex_a6.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQExpEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical UpperHalfPlane MatrixGroups CongruenceSubgroup Manifold
open ModularForm EisensteinSeries ModularFormClass UpperHalfPlane Formalism.L2.Th1.CM
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.L1

theorem ReciprocityTheory.ChartRestriction.L1.IsMF.qExp_eq {k : ℤ} {f : ℍ → ℂ} (hf : IsMF k f) {s : PowerSeries ℂ} (hs : Conv s)
    (h : ∀ τ, ev s (qm 1 τ) = f τ) : qExpansion 1 f = s := by sorry
