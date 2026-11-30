-- Prove2me | Theorems.hex_dd.hex_6f.Thm_GlobalTheory_CompanionTheory_Ggeo_LocalLift_exists_mul_eq_of_isPushout
-- name    : GlobalTheory.CompanionTheory.Ggeo.LocalLift.exists_mul_eq_of_isPushout
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T08:59:32.235017+00:00
-- url     : https://prove2.me/theorems/dd6f35fb-48cc-4ac3-8ce9-aab3febc50a8
-- title:
--   Local Lift: exists mul eq of is Pushout
-- statement:
--   The Local Lift construction uses the exists mul eq of is Pushout property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SectionExtendsFromStalkPullback.lean#L6-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SectionExtendsFromStalkPullback.lean#L6-L43

import Mathlib
import Definitions.hex_27.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SectionExtendsFromStalkPullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ggeo GlobalTheory.CompanionTheory.Ggeo.LocalLift

theorem GlobalTheory.CompanionTheory.Ggeo.LocalLift.exists_mul_eq_of_isPushout {A B C D : CommRingCat.{0}} {f : A ⟶ B} {g : A ⟶ C} {h : B ⟶ D}
    {k : C ⟶ D} (po : IsPushout f g h k) (M : Submonoid A)
    (hg : ∀ c : C, ∃ a, ∃ m ∈ M, c * g.hom m = g.hom a) (d : D) :
    ∃ m ∈ M, ∃ b, d * h.hom (f.hom m) = h.hom b := by sorry
