-- Prove2me | Theorems.hex_de.hex_6d.Thm_GlobalTheory_CompanionTheory_Ar_ProIso_nonempty_of_forall_prime
-- name    : GlobalTheory.CompanionTheory.Ar.ProIso.nonempty_of_forall_prime
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:11:06.376685+00:00
-- url     : https://prove2.me/theorems/de6dd37d-8332-589a-b358-b3f0d3aee13d
-- title:
--   Pro Iso: nonempty of forall prime
-- statement:
--   The Pro Iso construction uses the nonempty of forall prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ProIsometryOfLocalIsometries.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ProIsometryOfLocalIsometries.lean#L9-L10

import Mathlib
import Definitions.hex_f3.hex_c2.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_ProIsoAt
import Definitions.hex_c7.hex_ff.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_CrtGood
import Definitions.hex_a8.hex_02.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProIsometryOfLocalIsometries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField TensorProduct GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar

theorem GlobalTheory.CompanionTheory.Ar.ProIso.nonempty_of_forall_prime : ∀ (O : Type) [CommRing O] (L L' : Type) [AddCommGroup L] [Module O L] [AddCommGroup L'] [Module O L'] (B : LinearMap.BilinForm ℤ L) (B' : LinearMap.BilinForm ℤ L'), (∀ p : ℕ, p.Prime → Nonempty (ProIsoAt p O B B')) → Nonempty (ProIso O B B') := by sorry
