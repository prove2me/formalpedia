-- Prove2me | Theorems.hex_fb.hex_8c.Thm_DiscreteGroups_sglob_LConvGenR_colU_comm
-- name    : DiscreteGroups.sglob.LConvGenR.colU_comm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:59:22.986147+00:00
-- url     : https://prove2.me/theorems/fb8ce0f5-b5bd-5e02-a1de-fcaf09e185e3
-- title:
--   LConv Gen R: col U comm
-- statement:
--   The LConv Gen R construction uses the col U comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/KUSStable.lean#L40-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/KUSStable.lean#L40-L41

import Definitions.hex_e4.hex_bf.Def_Development_DiscreteGroups_GlobalIrreducibility_TopLeftElemInv
import Definitions.hex_12.hex_68.Def_Development_DiscreteGroups_GlobalIrreducibility_KUSStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.Whittaker Matrix DiscreteGroups.sglob.LConvGenM
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConvGenR
variable {k : Type} [Field k] {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
variable (π : Representation ℂ (GL (Fin n) k) V) (ψ : AddChar k Circle)

theorem DiscreteGroups.sglob.LConvGenR.colU_comm (j : ℕ) (c d : Fin n → k) : colU j c * colU j d = colU j d * colU j c := by sorry
