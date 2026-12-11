-- Prove2me | Theorems.hex_e7.hex_33.Thm_GlobalTheory_RatIdele_exists_rat_mul_intUnit
-- name    : GlobalTheory.RatIdele.exists_rat_mul_intUnit
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T17:15:51.273625+00:00
-- url     : https://prove2.me/theorems/e7330cbb-de54-519d-a86e-9a8c2b354e0e
-- title:
--   Rat Idele: exists rat mul int Unit
-- statement:
--   The Rat Idele construction uses the exists rat mul int Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalFiniteIdeleFactorization.lean#L9-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalFiniteIdeleFactorization.lean#L9-L33

import Mathlib
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_17.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPowNormOneIdeleEqPrincipalMulIntegralUnit
import Definitions.hex_ad.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalFiniteIdeleFactorization
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.DIV Formalism.UG
noncomputable section
open GlobalTheory GlobalTheory.RatIdele

theorem GlobalTheory.RatIdele.exists_rat_mul_intUnit : ∀ t : (FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ, ∃ (r : ℚˣ) (u : (FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ),
    (u : FiniteAdeleRing (𝓞 ℚ) ℚ) ∈ intAd ℚ ∧ ((u⁻¹ : (FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) : FiniteAdeleRing (𝓞 ℚ) ℚ) ∈ intAd ℚ ∧
    t = Units.map (algebraMap ℚ (FiniteAdeleRing (𝓞 ℚ) ℚ)).toMonoidHom r * u := by sorry
