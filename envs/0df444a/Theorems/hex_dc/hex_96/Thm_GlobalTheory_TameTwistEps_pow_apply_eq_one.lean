-- Prove2me | Theorems.hex_dc.hex_96.Thm_GlobalTheory_TameTwistEps_pow_apply_eq_one
-- name    : GlobalTheory.TameTwistEps.pow_apply_eq_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T21:16:22.161706+00:00
-- url     : https://prove2.me/theorems/dc9667dd-8c5c-5dbe-85e1-3e0f29d9a3a5
-- title:
--   Tame Twist Eps: pow apply eq one
-- statement:
--   The Tame Twist Eps construction uses the pow apply eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalEpsilonFactorTameFiniteOrderTwist.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalEpsilonFactorTameFiniteOrderTwist.lean#L15-L19

import Mathlib
import Definitions.hex_41.hex_80.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HeckeTateFunctionalEquationCM_b5d8ee93a05fae49
import Definitions.hex_7c.hex_12.Def_Development_AbelianVarietyTheory_Definitions_Foundations_TupleConstantsNeZero
import Definitions.hex_ae.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeLocalGaussSumNormSqEqAbsNormPow
import Definitions.hex_7c.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalEpsilonFactorTameFiniteOrderTwist
import Theorems.hex_a7.hex_97.Thm_Formalism_L2_Host_unif_spec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.HeckeEps
open Formalism.L2.Host (unif atFin unif_spec IsUnitAt)
noncomputable section
open GlobalTheory GlobalTheory.TameTwistEps
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.TameTwistEps.pow_apply_eq_one {ξ : HChar E} {N : ℕ} (h : ξ.OrderDvd N) (x : Ideles E) : ((ξ.1 x : ℂˣ) : ℂ) ^ N = 1 := by sorry
