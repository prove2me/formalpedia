-- Prove2me | Theorems.hex_f0.hex_f1.Thm_UpperTheory_level_twist_cyclotomic_pow
-- name    : UpperTheory.level_twist_cyclotomic_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:15:04.199825+00:00
-- url     : https://prove2.me/theorems/f0f1ab23-5686-5713-8e7b-09aa91a46c21
-- title:
--   Upper Theory: level twist cyclotomic pow
-- statement:
--   The Upper Theory construction uses the level twist cyclotomic pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/LevelTwistCyclotomicPow.lean#L19-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/LevelTwistCyclotomicPow.lean#L19-L61

import Definitions.hex_f0.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_Classifies
import Definitions.hex_cc.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisHodgeOfCuspidal
import Definitions.hex_4d.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToZModPowKummerEqIff
import Definitions.hex_ef.hex_ad.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_IsCrysAtCyclotomicZpowRestrictDecompositionGroup
import Definitions.hex_ce.hex_78.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_LevelTwistCyclotomicPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial GlobalTheory.GalOfCusp UpperTheory.V.Af

theorem UpperTheory.level_twist_cyclotomic_pow :
    ∀ (K Ω : Type) [Field K] [NumberField K] [IsCMField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] (l : ℕ) [Fact l.Prime] (n M : ℕ) (m : Fin n → ℤ) (r : G K Ω →* GL (Fin n) (Qbar l)) (j : ℤ), Level l M m r → Level l M (fun i => m i + j) (tw r (cycBar K Ω l ^ j)) := by sorry
