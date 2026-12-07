-- Prove2me | Theorems.hex_ed.hex_fd.Thm_GlobalTheory_SpecialSmall_midG_alg
-- name    : GlobalTheory.SpecialSmall.midG_alg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:04:22.241415+00:00
-- url     : https://prove2.me/theorems/edfd0e04-69d5-51df-987c-5ad80b235d5b
-- title:
--   Special Small: mid G alg
-- statement:
--   The Special Small construction uses the mid G alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SpecialPrimesSmallAlongFamily.lean#L30-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SpecialPrimesSmallAlongFamily.lean#L30-L48

import Definitions.hex_ca.hex_39.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BoundAtTwoAndThreeForFamily
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_32.hex_ef.Def_Development_AutomorphicArithmetic_CyclotomicBounds_SmallFacts
import Definitions.hex_e5.hex_a3.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_JointConditionTameBound
import Definitions.hex_80.hex_ca.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CrysOnCond
import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_1c.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamifiedCoefficientChains
import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_44.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BaseSizes
import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Definitions.hex_6a.hex_91.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpecialPrimesSmallAlongFamily
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.NLink
noncomputable section
open GlobalTheory GlobalTheory.SpecialSmall
open Filter Real

theorem GlobalTheory.SpecialSmall.midG_alg (C f r m b l S t η large₂ P : ℝ) (hC : 0 ≤ C) (hf : 1 ≤ f) (hm : 1 ≤ m) (hb : 0 ≤ b)
    (hr : 0 ≤ r) (hl : 2 * r ≤ l) (hl0 : 0 < l) (hX : r * (S + t + η + large₂) ≤ m * b / 4)
    (hP : P * large₂ ≤ b / 4) :
    C * f * (r * (b / l + S + t + η + large₂) + m * b) + C * P * large₂ ≤ 2 * C * f * m * b := by sorry
