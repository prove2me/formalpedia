-- Prove2me | Theorems.hex_f8.hex_6d.Thm_Formalism_MainNotions_ColumnSystems_Pf_segForm_bilin
-- name    : Formalism.MainNotions.ColumnSystems.Pf.segForm_bilin
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:07:06.742294+00:00
-- url     : https://prove2.me/theorems/f86d2c71-fd50-5644-9224-a049f4db1d11
-- title:
--   Pf: seg Form bilin
-- statement:
--   The Pf construction uses the seg Form bilin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/PartnersFactorsOfKernelSmith.lean#L354-L384
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/PartnersFactorsOfKernelSmith.lean#L354-L384

import Definitions.hex_8e.hex_5c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ExtendedStatementOfParts
import Definitions.hex_a5.hex_ab.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FactorsOfPerturb
import Definitions.hex_d0.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KeptFin
import Definitions.hex_45.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_TotalDegreeEplus
import Definitions.hex_e0.hex_fe.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ExponentFactorialAddSingleOne
import Definitions.hex_7a.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_PartnersFactorsOfKernelSmith
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem Formalism.MainNotions.ColumnSystems.Pf.segForm_bilin (p r : ℕ) {s : ℕ} (S : SegData s) (T : Finset (SegBlock s r)) {n : ℕ}
    (al be : Fin n → SegVs O r s S.t) (hT : ∀ i b, b ∉ T → al i b = 0) (a η : Fin n → O) :
    segForm O p r S (∑ i, a i • al i) (∑ i, η i • be i) =
      ∑ i, ∑ l, algebraMap O (KK O) (a i * η l) * segForm O p r S (al i) (be l) := by sorry
