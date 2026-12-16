-- Prove2me | Theorems.hex_e2.hex_f7.Thm_GlobalTheory_InvAlg_Levels_compat_le
-- name    : GlobalTheory.InvAlg.Levels.compat_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T13:01:07.308235+00:00
-- url     : https://prove2.me/theorems/e2f73798-64c9-5d40-ad24-d564617d5a97
-- title:
--   Levels: compat le
-- statement:
--   The Levels construction uses the compat le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdicCompletionEquivariantEquivOfLevelIsos.lean#L33-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdicCompletionEquivariantEquivOfLevelIsos.lean#L33-L41

import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_62.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorPowCompAdicCompletionMapToQuotientPow
import Definitions.hex_b1.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdicCompletionEquivariantEquivOfLevelIsos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.InvAlg GlobalTheory.InvAlg.Levels

theorem GlobalTheory.InvAlg.Levels.compat_le {R A B : Type} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (I : Ideal A) (J : Ideal B) (β : ∀ n : ℕ, A ⧸ I ^ (n + 1) →ₐ[R] B ⧸ J ^ (n + 1))
    (hβ : ∀ n z, red (R := R) J (Nat.le_succ (n + 1)) (β (n + 1) z) = β n (red (R := R) I (Nat.le_succ (n + 1)) z))
    {k n : ℕ} (h : k ≤ n) (z : A ⧸ I ^ (n + 1)) :
    red (R := R) J (Nat.succ_le_succ h) (β n z) = β k (red (R := R) I (Nat.succ_le_succ h) z) := by sorry
