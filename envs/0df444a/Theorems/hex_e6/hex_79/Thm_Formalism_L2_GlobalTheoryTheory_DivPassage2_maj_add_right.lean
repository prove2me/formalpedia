-- Prove2me | Theorems.hex_e6.hex_79.Thm_Formalism_L2_GlobalTheoryTheory_DivPassage2_maj_add_right
-- name    : Formalism.L2.GlobalTheoryTheory.DivPassage2.maj_add_right
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T09:59:36.173032+00:00
-- url     : https://prove2.me/theorems/e679950b-5ec4-50fe-bfe6-83da123ade05
-- title:
--   Div Passage2: maj add right
-- statement:
--   The Div Passage2 construction uses the maj add right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/PassageBaseSymmetricLevels.lean#L278-L281
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/PassageBaseSymmetricLevels.lean#L278-L281

import Definitions.hex_57.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_PassageAtBaseSymmetricLevels
import Definitions.hex_92.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_DivPassageP
import Definitions.hex_cc.hex_6b.Def_Formalism_BranchSandwichDivisors_DivFromPassageAndNorm
import Definitions.hex_44.hex_31.Def_Formalism_LocalToGlobal_GlobalTheory_PassageBaseSymmetricLevels
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.style.haveILetI false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.DivPassage2
open Formalism.L2.Indef Formalism.L2.GlobalTheoryTheory.DivPassage
open Formalism.HermitianLatticesTheory
variable {K : Type} [Field K] [NumberField K] [StarRing K] {Γ : Type} [Group Γ] [Finite Γ] {n : ℕ}
  (X : InfinitePlace K → Matrix (Fin n) (Fin n) ℂ)

theorem Formalism.L2.GlobalTheoryTheory.DivPassage2.maj_add_right (v : InfinitePlace K) (x y y' : Fin n → K) :
    majAt (Pi.basisFun K (Fin n)) X v x (y + y') =
      majAt (Pi.basisFun K (Fin n)) X v x y + majAt (Pi.basisFun K (Fin n)) X v x y' := by sorry
