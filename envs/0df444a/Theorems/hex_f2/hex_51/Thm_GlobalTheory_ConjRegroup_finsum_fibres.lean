-- Prove2me | Theorems.hex_f2.hex_51.Thm_GlobalTheory_ConjRegroup_finsum_fibres
-- name    : GlobalTheory.ConjRegroup.finsum_fibres
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:34:26.22747+00:00
-- url     : https://prove2.me/theorems/f251d521-2989-5a00-a3ef-940a6c08d029
-- title:
--   Conj Regroup: finsum fibres
-- statement:
--   The Conj Regroup construction uses the finsum fibres property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinsumEqFinsumConjugacyClassesCentraliserCosets.lean#L7-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinsumEqFinsumConjugacyClassesCentraliserCosets.lean#L7-L31

import Mathlib
import Definitions.hex_f9.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SimpleTwistedTraceFormulaStable
import Definitions.hex_d8.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumEqFinsumConjugacyClassesCentraliserCosets
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BCT
open GlobalTheory GlobalTheory.ConjRegroup

theorem GlobalTheory.ConjRegroup.finsum_fibres {H C : Type} (p : H → C) (a : H → ℂ) (ha : (Function.support a).Finite) :
    ∑ᶠ γ, a γ = ∑ᶠ c : C, ∑ᶠ x, Set.indicator {x | p x = c} a x := by sorry
