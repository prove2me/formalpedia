-- Prove2me | Theorems.hex_e3.hex_e1.Thm_GlobalTheory_CMGen_exists_integer_not_mem
-- name    : GlobalTheory.CMGen.exists_integer_not_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:36:22.769768+00:00
-- url     : https://prove2.me/theorems/e3e1d1d8-575f-5385-b81d-4205bd5860c2
-- title:
--   CMGen: exists integer not mem
-- statement:
--   The CMGen construction uses the exists integer not mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsSqrtTotallyNegative.lean#L9-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsSqrtTotallyNegative.lean#L9-L20

import Mathlib
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_74.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsSqrtTotallyNegative
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.UnitaryBC
open scoped ComplexConjugate
open GlobalTheory GlobalTheory.CMGen

theorem GlobalTheory.CMGen.exists_integer_not_mem (K : Type) [Field K] [NumberField K] [IsCMField K] :
    ∃ x : 𝓞 K, (x : K) ∉ maximalRealSubfield K := by sorry
