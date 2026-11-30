-- Prove2me | Theorems.hex_f4.hex_aa.Thm_Formalism_MainNotions_G_symbolGeneratorData_dv_pol_pow
-- name    : Formalism.MainNotions.G.symbolGeneratorData.dv_pol_pow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T10:33:16.489378+00:00
-- url     : https://prove2.me/theorems/f4aabfb1-d09f-4756-9b51-e6ad3027a488
-- title:
--   symbol Generator Data: dv pol pow
-- statement:
--   The symbol Generator Data construction uses the dv pol pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/DvDegOtherMono.lean#L72-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/DvDegOtherMono.lean#L72-L74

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
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι] {n : ℕ}

theorem Formalism.MainNotions.G.symbolGeneratorData.dv_pol_pow (φ : MvPolynomial (ι × Fin n) R) (e : ι → ℕ) (hφ : φ ∈ Pol R n e) (k : ℕ) :
    φ ^ k ∈ Pol R n (k • e) := by sorry
