-- Prove2me | Theorems.hex_ea.hex_ed.Thm_GlobalTheory_DecompFixed_exists_sub_mem
-- name    : GlobalTheory.DecompFixed.exists_sub_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:58:52.395691+00:00
-- url     : https://prove2.me/theorems/eaed8db6-cf04-5d83-8ec2-e57a458df27b
-- title:
--   Decomp Fixed: exists sub mem
-- statement:
--   The Decomp Fixed construction uses the exists sub mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsApproxIntegralClosure.lean#L127-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsApproxIntegralClosure.lean#L127-L155

import Mathlib
import Definitions.hex_5f.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMember
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_02.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsApproxIntegralClosure
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.DecompFixed
open Pointwise IsLocalRing
variable {A B G : Type} [CommRing A] [CommRing B] [Algebra A B] [Group G] [Finite G]
  [MulSemiringAction G B] [SMulCommClass G A B]

theorem GlobalTheory.DecompFixed.exists_sub_mem [Algebra.IsInvariant A B G] (q : Ideal B) [q.IsMaximal] (u : B)
    (hu : ∀ g : G, g • q = q → g • u = u) (hu1 : u - 1 ∈ q)
    (hu2 : ∀ g : G, g • q ≠ q → g • u ∈ q)
    (x : B) (hx : ∀ g : G, g • q = q → g • x = x) : ∃ a : A, x - algebraMap A B a ∈ q := by sorry
