-- Prove2me | Theorems.hex_e7.hex_10.Thm_UpperTheory_V_TR_SS_zeroCompl_of
-- name    : UpperTheory.V.TR.SS.zeroCompl_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T00:29:05.709386+00:00
-- url     : https://prove2.me/theorems/e7101999-958a-5d70-9075-298a19a4aff2
-- title:
--   SS: zero Compl of
-- statement:
--   The SS construction uses the zero Compl of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/CuspidalTwists/ZeroComplOfFb.lean#L16-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/CuspidalTwists/ZeroComplOfFb.lean#L16-L68

import Mathlib
import Definitions.hex_7b.hex_99.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CuspidalRep
import Definitions.hex_05.hex_ac.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CuspidalTwists_Reduce
import Definitions.hex_d8.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_SiegelHeight
import Definitions.hex_4b.hex_97.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CuspidalTwists_ZeroComplOfFb
import Theorems.hex_86.hex_7e.Thm_GroundTheory_Automorphic_AutomorphicForm_IsSmoothKZ_uAction
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
attribute [local instance 100] LieRing.ofAssociativeRing
open UpperTheory UpperTheory.V UpperTheory.V.TR UpperTheory.V.TR.SS
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {a : ℕ}

theorem UpperTheory.V.TR.SS.zeroCompl_of (hto : ∀ φ : Sm F a, IsCuspForm φ → φ.1 ∈ cuspForms F a)
    (hof : ∀ f ∈ cuspForms F a, ∃ h : f ∈ Sm F a, IsCuspForm ⟨f, h⟩)
    (hlie : ∃ e : Lie F a → (isExpLieAlgebra F a).lieSubalgebra, Function.Surjective e ∧
      ((e (oneL F a) : (isExpLieAlgebra F a).lieSubalgebra) : ArchMatrix F a) = 1 ∧
      ∀ (X : Lie F a) (φ : Sm F a) (h : φ.1 ∈ archSmooth F a),
        (lie F a X φ).1 = (uAction (UniversalEnvelopingAlgebra.ι ℝ (e X)) ⟨φ.1, h⟩).1)
    (hcpt : ∃ e : Kinf F a → archCompact F a, Function.Surjective e ∧
      ∀ k, infGL F a (Unitary.toUnits k) = infEmb F a (e k))
    (hfin : ∀ k, finGL F a k = finEmb F a k) : ZeroCompl F a := by sorry
