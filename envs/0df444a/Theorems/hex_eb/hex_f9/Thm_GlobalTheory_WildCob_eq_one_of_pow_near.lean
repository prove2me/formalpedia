-- Prove2me | Theorems.hex_eb.hex_f9.Thm_GlobalTheory_WildCob_eq_one_of_pow_near
-- name    : GlobalTheory.WildCob.eq_one_of_pow_near
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T11:50:27.732055+00:00
-- url     : https://prove2.me/theorems/ebf9defc-cb63-5320-a6d4-b2f9c39b4e7d
-- title:
--   Wild Cob: eq one of pow near
-- statement:
--   The Wild Cob construction uses the eq one of pow near property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsIntegralCoboundaryWildInertiaAwayFromL.lean#L12-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsIntegralCoboundaryWildInertiaAwayFromL.lean#L12-L64

import Mathlib
import Definitions.hex_c3.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemCoc
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_f6.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WildEqOneOfCharpolyUnipotentModL
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_91.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegralCoboundaryWildInertiaAwayFromL
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_18.hex_7b.Thm_GlobalTheory_CuspRep_eq_one_of_pow_near
import Theorems.hex_6f.hex_a9.Thm_GlobalTheory_FinTranslate_eq_one_of_pow_near
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_WeilDeligne_MonodromyThm_eq_one_of_pow_near
import Theorems.hex_38.hex_0f.Thm_PI_OmFibreUniq_W_SdChar_eq_one_of_pow_near
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.KA GlobalTheory.InertCoh
open scoped Matrix
open GlobalTheory GlobalTheory.WildCob

theorem GlobalTheory.WildCob.eq_one_of_pow_near {K : Type} [NormedField K] [IsUltrametricDist K] {n : Type} [Fintype n] [DecidableEq n]
    (A : Matrix n n K) (h1 : ∀ i j, ‖(A - 1) i j‖ < 1)
    (h : ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, ‖(m : K)‖ = 1 ∧ ∀ i j, ‖(A ^ m - 1) i j‖ < ε) : A = 1 := by sorry
