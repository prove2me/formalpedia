-- Prove2me | Theorems.hex_e0.hex_41.Thm_P2M_PositivityTheory_Rg_Cz_J_regFun_prod__f770d783208b
-- name    : P2M_PositivityTheory_Rg_Cz_J_regFun_prod__f770d783208b
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:36:55.366123+00:00
-- url     : https://prove2.me/theorems/e04157d8-93c4-5bc4-a878-34ace35a639d
-- title:
--   P2 M Positivity Theory Rg Cz J reg Fun prod  f770d783208b: P2 M Positivity Theory Rg Cz J reg Fun prod  f770d783208b
-- statement:
--   The P2 M Positivity Theory Rg Cz J reg Fun prod  f770d783208b construction uses the P2 M Positivity Theory Rg Cz J reg Fun prod  f770d783208b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/DeterminantDerivative/BigRep.lean#L32-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/DeterminantDerivative/BigRep.lean#L32-L35

import Definitions.hex_e7.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_IsStarRep
import Definitions.hex_a5.hex_46.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_ProductIdentities
import Definitions.hex_0e.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_DeterminantDerivative_BigRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Cz PositivityTheory.Rg.Cz.J
variable {E : Type} [Field E] [NumberField E] {a : ℕ}

theorem P2M_PositivityTheory_Rg_Cz_J_regFun_prod__f770d783208b {ι : Type} (u : Finset ι) (f : ι → GL (Fin a) (Cinf E) → ℂ) (h : ∀ i ∈ u, f i ∈ regFun E a) :
    (fun y => ∏ i ∈ u, f i y) ∈ regFun E a := by sorry

alias «PositivityTheory».«Rg».«Cz».«J».«regFun_prod'» := P2M_PositivityTheory_Rg_Cz_J_regFun_prod__f770d783208b
