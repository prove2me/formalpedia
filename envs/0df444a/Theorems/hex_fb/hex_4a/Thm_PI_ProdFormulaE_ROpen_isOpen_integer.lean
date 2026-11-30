-- Prove2me | Theorems.hex_fb.hex_4a.Thm_PI_ProdFormulaE_ROpen_isOpen_integer
-- name    : PI.ProdFormulaE.ROpen.isOpen_integer
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:50:46.33458+00:00
-- url     : https://prove2.me/theorems/fb4af52f-aff8-565a-8c7e-b65d21be2bd9
-- title:
--   ROpen: is Open integer
-- statement:
--   The ROpen construction uses the is Open integer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ProductFormulaHaar/IsOpenAddSubgroup.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ProductFormulaHaar/IsOpenAddSubgroup.lean#L18-L19

import Mathlib
import Definitions.hex_a1.hex_92.Def_Formalism_PeriodIntegrals_ProdFormulaE
import Definitions.hex_62.hex_c4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProductFormulaHaar_IsOpenAddSubgroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel
open PI PI.ProdFormulaE PI.ProdFormulaE.ROpen
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E]

theorem PI.ProdFormulaE.ROpen.isOpen_integer : IsOpen ((𝒪[F] : Subring F) : Set F) := by sorry
