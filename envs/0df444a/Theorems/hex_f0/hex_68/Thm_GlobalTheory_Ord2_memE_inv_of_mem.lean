-- Prove2me | Theorems.hex_f0.hex_68.Thm_GlobalTheory_Ord2_memE_inv_of_mem
-- name    : GlobalTheory.Ord2.memE_inv_of_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T12:09:19.551746+00:00
-- url     : https://prove2.me/theorems/f06820cc-7582-5b3c-a5a4-84c23cdcc676
-- title:
--   Ord2: mem E inv of mem
-- statement:
--   The Ord2 construction uses the mem E inv of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MemCoefRingInvertPrimeInvOfMemNeZero.lean#L10-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MemCoefRingInvertPrimeInvOfMemNeZero.lean#L10-L55

import Mathlib
import Definitions.hex_14.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EqZeroOfForallNormLe
import Definitions.hex_1e.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemCoefRingInvertPrimeInvOfMemNeZero
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.Ord2

theorem GlobalTheory.Ord2.memE_inv_of_mem : ∀ (l : ℕ) [Fact l.Prime] (c : Coef l) (d : Qbar l), d ∈ c.O → d ≠ 0 → MemE c d⁻¹ := by sorry
