-- Prove2me | Theorems.hex_e1.hex_b7.Thm_Formalism_MainNotions_G_symbolGeneratorData_dv_ev_mem
-- name    : Formalism.MainNotions.G.symbolGeneratorData.dv_ev_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T10:38:57.714885+00:00
-- url     : https://prove2.me/theorems/e1b7523d-8f02-52e3-9510-0283d0d9ad6f
-- title:
--   symbol Generator Data: dv ev mem
-- statement:
--   The symbol Generator Data construction uses the dv ev mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/DvDegOtherMono.lean#L230-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/DvDegOtherMono.lean#L230-L233

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_16.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_DvDegOtherMono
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
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r)

theorem Formalism.MainNotions.G.symbolGeneratorData.dv_ev_mem (x y : ℤ) :
    y ∈ evensBefore F x ↔ (x - (r : ℤ) * n' ≤ y ∧ y < x) ∧ posOf n' y ∈ F.TT ∧ Even y := by sorry
