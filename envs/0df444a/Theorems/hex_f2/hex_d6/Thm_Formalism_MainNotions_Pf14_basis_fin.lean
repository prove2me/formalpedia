-- Prove2me | Theorems.hex_f2.hex_d6.Thm_Formalism_MainNotions_Pf14_basis_fin
-- name    : Formalism.MainNotions.Pf14.basis_fin
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:36:27.677441+00:00
-- url     : https://prove2.me/theorems/f2d60dd3-a843-525f-b900-c6ca766ab856
-- title:
--   Pf14: basis fin
-- statement:
--   The Pf14 construction uses the basis fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/RankMulConductorDivLeOne.lean#L10-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/RankMulConductorDivLeOne.lean#L10-L34

import Definitions.hex_57.hex_96.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_EdgeFamOf
import Definitions.hex_f3.hex_a8.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_NumericProductInequality
import Definitions.hex_6a.hex_5c.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_RankMulConductorDivLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility

theorem Formalism.MainNotions.Pf14.basis_fin {O M : Type} [CommRing O] [IsDomain O] [AddCommGroup M] [Module O M] (Sg : Submodule O M)
    {ιb : Type} (b : Module.Basis ιb O Sg) (hc : ∃ T : Submodule O M, IsCompl Sg T) (Pr : M → Prop)
    (hb : ∀ i, Pr (b i : M)) :
    ∃ B : Fin (Module.finrank O Sg) → M, (∀ i, Pr (B i)) ∧ LinearIndependent O B ∧
      ∃ T : Submodule O M, IsCompl (Submodule.span O (Set.range B)) T := by sorry
