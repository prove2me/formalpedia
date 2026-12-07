-- Prove2me | Theorems.hex_dd.hex_8d.Thm_P2M_GlobalTheory_UnrNoChi_mapM_twistM__f0d79b469b09
-- name    : P2M_GlobalTheory_UnrNoChi_mapM_twistM__f0d79b469b09
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:42:22.635938+00:00
-- url     : https://prove2.me/theorems/dd8df777-0618-5ba1-be9b-ff6d99385c0d
-- title:
--   P2 M Global Theory Unr No Chi map M twist M  f0d79b469b09: P2 M Global Theory Unr No Chi map M twist M  f0d79b469b09
-- statement:
--   The P2 M Global Theory Unr No Chi map M twist M  f0d79b469b09 construction uses the P2 M Global Theory Unr No Chi map M twist M  f0d79b469b09 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NoCharacterOffsetUnramified.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NoCharacterOffsetUnramified.lean#L13-L17

import Mathlib
import Definitions.hex_a4.hex_6c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ResidualIrreducibilityFormsEquivalent
import Definitions.hex_6e.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GlobalCore
import Definitions.hex_44.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BaseSizes
import Definitions.hex_bb.hex_c5.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_GaloisConditionFiveExtraOf
import Definitions.hex_85.hex_83.Def_Formalism_SharpRestriction_LevelLetterCocycles_IdempotentChoiceDepthZero
import Definitions.hex_c3.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NoCharacterOffsetUnramified
import Theorems.hex_ff.hex_d8.Thm_Formalism_MainNotions_PrimeDegreeVariant_FamilyFreeObjectInputs_toK

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Cut
open GlobalTheory GlobalTheory.UnrNoChi
variable {D : D7} (i : D.nd.Loc)

theorem P2M_GlobalTheory_UnrNoChi_mapM_twistM__f0d79b469b09 {k : ℕ} (M : GE D.nd →* Matrix (Fin k) (Fin k) (D.nd.O i)) (χ : GE D.nd →* (D.nd.O i)ˣ)
    (g : GE D.nd) :
    mapM (toK D.nd i) (twistM M χ) g = toK D.nd i ((χ g : (D.nd.O i)ˣ) : D.nd.O i) • mapM (toK D.nd i) M g := by sorry

alias «GlobalTheory».«UnrNoChi».«mapM_twistM'» := P2M_GlobalTheory_UnrNoChi_mapM_twistM__f0d79b469b09
