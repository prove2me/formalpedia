-- Prove2me | Theorems.hex_e2.hex_a7.Thm_UpperTheory_V_AlgebraTools_Conn_base
-- name    : UpperTheory.V.AlgebraTools.Conn.base
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:26:36.868444+00:00
-- url     : https://prove2.me/theorems/e2a76ae3-dfc7-5653-8d62-91cbcf82b157
-- title:
--   Conn: base
-- statement:
--   The Conn construction uses the base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/ConnectedPrimeFields/BaseExistsPrime.lean#L53-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/ConnectedPrimeFields/BaseExistsPrime.lean#L53-L111

import Mathlib
import Definitions.hex_4f.hex_7e.Def_ReciprocityTheory_CommutativeAlgebra_ChainConnInDim
import Definitions.hex_ba.hex_4d.Def_ReciprocityTheory_CommutativeAlgebra_SaturatedChains_IsSaturatedChain
import Definitions.hex_dd.hex_23.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_ConnectedPrimeFields_IsWeaklyRegularPairModOneLeft
import Definitions.hex_6e.hex_aa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_ConnectedPrimeFields_CorePowMem
import Definitions.hex_58.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_ConnectedPrimeFields_ExistsSystemOfParameters
import Definitions.hex_b0.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_ConnectedPrimeFields_CplFinite
import Definitions.hex_3f.hex_87.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_ConnectedPrimeFields_BaseExistsPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V.AlgebraTools.Conn

theorem UpperTheory.V.AlgebraTools.Conn.base :
    ∀ {A R : Type} [CommRing A] [IsLocalRing A] [IsDomain A] [CommRing R] [IsLocalRing R] [IsDomain R] [Algebra A R] [Module.Finite A R] [FaithfulSMul A R] [IsAdicComplete (maximalIdeal A) A], ReciprocityTheory.CA.IsCM A → ∀ (xs : List A) (b c : Ideal R),
      (∀ x ∈ xs, x ∈ maximalIdeal A) → ringKrullDim (A ⧸ Ideal.ofList xs) + xs.length = ringKrullDim A →
      2 ≤ ringKrullDim (A ⧸ Ideal.ofList xs) →
      (b ⊓ c).radical = ((Ideal.ofList xs).map (algebraMap A R)).radical → (b ⊔ c).radical = maximalIdeal R →
      0 < ringKrullDim (R ⧸ b) → 0 < ringKrullDim (R ⧸ c) → False := by sorry
