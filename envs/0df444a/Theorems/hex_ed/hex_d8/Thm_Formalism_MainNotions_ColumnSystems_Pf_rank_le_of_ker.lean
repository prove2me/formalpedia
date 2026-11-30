-- Prove2me | Theorems.hex_ed.hex_d8.Thm_Formalism_MainNotions_ColumnSystems_Pf_rank_le_of_ker
-- name    : Formalism.MainNotions.ColumnSystems.Pf.rank_le_of_ker
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:07:15.76332+00:00
-- url     : https://prove2.me/theorems/edd88618-24e9-5372-940e-493575397288
-- title:
--   Pf: rank le of ker
-- statement:
--   The Pf construction uses the rank le of ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/PartnersFactorsOfKernelSmith.lean#L139-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/PartnersFactorsOfKernelSmith.lean#L139-L162

import Definitions.hex_8e.hex_5c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ExtendedStatementOfParts
import Definitions.hex_a5.hex_ab.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FactorsOfPerturb
import Definitions.hex_d0.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KeptFin
import Definitions.hex_45.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_TotalDegreeEplus
import Definitions.hex_e0.hex_fe.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ExponentFactorialAddSingleOne
import Definitions.hex_7a.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_PartnersFactorsOfKernelSmith
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem Formalism.MainNotions.ColumnSystems.Pf.rank_le_of_ker {V : Type} [AddCommGroup V] [Module O V] {n : ℕ} (al : Fin n → V) (hli : LinearIndependent O al)
    (L L₁ : Submodule O V) (hspan : Submodule.span O (Set.range al) = L) (hle : L₁ ≤ L) (good : Finset (Fin n))
    (hker : ∀ a : Fin n → O, (∑ i, a i • al i) ∈ L₁ → (∀ i ∈ good, a i = 0) → a = 0) :
    Module.finrank O L₁ ≤ good.card := by sorry
