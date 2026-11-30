-- Prove2me | Theorems.hex_eb.hex_23.Thm_Formalism_MainNotions_G_symbolGeneratorData_md_eL_le
-- name    : Formalism.MainNotions.G.symbolGeneratorData.md_eL_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:37:19.220725+00:00
-- url     : https://prove2.me/theorems/eb23c44c-95bc-5792-9431-dd09b4e3f637
-- title:
--   symbol Generator Data: md e L le
-- statement:
--   The symbol Generator Data construction uses the md e L le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/MdWeightMapDomain.lean#L117-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/MdWeightMapDomain.lean#L117-L117

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_4c.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_MdWeightMapDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {O : Type} [CommRing O] [IsDomain O] {n' r K : ℕ} [NeZero n'] [NeZero r] [NeZero K] (F : Frames n' r) (j : ℤ)

theorem Formalism.MainNotions.G.symbolGeneratorData.md_eL_le (a b : Fin (Mj F j)) : eL F j a ≤ eL F j b ↔ a ≤ b := by sorry
