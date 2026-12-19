-- Prove2me | Theorems.hex_e2.hex_cc.Thm_GlobalTheory_Ord2_locConst_mod_pow
-- name    : GlobalTheory.Ord2.locConst_mod_pow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T12:27:12.984051+00:00
-- url     : https://prove2.me/theorems/e2cc0bc1-8847-542e-a0b2-affdd64f4c2f
-- title:
--   Ord2: loc Const mod pow
-- statement:
--   The Ord2 construction uses the loc Const mod pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntegralGaloisRepLocallyConstantModPrimePow.lean#L7-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntegralGaloisRepLocallyConstantModPrimePow.lean#L7-L26

import Mathlib
import Definitions.hex_12.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ResPlaneSmulEqZero
import Definitions.hex_d4.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormLePowIffDvd
import Definitions.hex_bc.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralGaloisRepLocallyConstantModPrimePow
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s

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

theorem GlobalTheory.Ord2.locConst_mod_pow :
    ∀ (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω] (c : Coef l) (W : R2 Ω l), Continuous W →
      (∀ s i j, mat W s i j ∈ c.O) → ∀ (n : ℕ) (s : G ℚ Ω), ∀ᶠ t in nhds s, ∀ i j,
        ∃ o ∈ c.O, mat W t i j - mat W s i j = (l : Qbar l) ^ n * o := by sorry
