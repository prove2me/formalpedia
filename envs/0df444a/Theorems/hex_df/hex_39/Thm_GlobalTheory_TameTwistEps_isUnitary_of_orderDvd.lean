-- Prove2me | Theorems.hex_df.hex_39.Thm_GlobalTheory_TameTwistEps_isUnitary_of_orderDvd
-- name    : GlobalTheory.TameTwistEps.isUnitary_of_orderDvd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:47:12.775295+00:00
-- url     : https://prove2.me/theorems/df39c7c9-1d11-5f16-b0cd-70fc162ce0ac
-- title:
--   Tame Twist Eps: is Unitary of order Dvd
-- statement:
--   The Tame Twist Eps construction uses the is Unitary of order Dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalEpsilonFactorTameFiniteOrderTwist.lean#L25-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalEpsilonFactorTameFiniteOrderTwist.lean#L25-L26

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

theorem GlobalTheory.TameTwistEps.isUnitary_of_orderDvd {ξ : HChar E} {N : ℕ} (hN : 0 < N) (h : ξ.OrderDvd N) : IsUnitary ξ := by sorry
