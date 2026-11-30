-- Prove2me | Theorems.hex_fa.hex_1b.Thm_DiscreteGroups_sglob_LConvGenR_KUS_empty
-- name    : DiscreteGroups.sglob.LConvGenR.KUS_empty
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:16:46.788672+00:00
-- url     : https://prove2.me/theorems/fa1bdee5-8ae1-586c-9d6d-1516f1c1b9a1
-- title:
--   LConv Gen R: KUS empty
-- statement:
--   The LConv Gen R construction uses the KUS empty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DotjUpdate.lean#L45-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DotjUpdate.lean#L45-L51

import Definitions.hex_bb.hex_f9.Def_Development_DiscreteGroups_GlobalIrreducibility_NeTopOfConj
import Definitions.hex_aa.hex_8f.Def_Development_DiscreteGroups_GlobalIrreducibility_DotjUpdate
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
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.Whittaker Matrix DiscreteGroups.sglob.LConvGenM DiscreteGroups.sglob.LConvGenF
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConvGenR
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
variable (π : Representation ℂ (GL (Fin n) k) V) (ψ : AddChar k Circle)

theorem DiscreteGroups.sglob.LConvGenR.KUS_empty (j : ℕ) (ξ : Fin n → k) : KUS π ψ j ∅ ξ = ⊥ := by sorry
