-- Prove2me | Theorems.hex_f5.hex_bf.Thm_Formalism_MainNotions_G_symbolGeneratorData_dv_map_pol
-- name    : Formalism.MainNotions.G.symbolGeneratorData.dv_map_pol
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:56:06.266159+00:00
-- url     : https://prove2.me/theorems/f5bf3f6f-2a06-5975-a719-3cfb3bdb0bb9
-- title:
--   symbol Generator Data: dv map pol
-- statement:
--   The symbol Generator Data construction uses the dv map pol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/DvDegOtherMono.lean#L124-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/DvDegOtherMono.lean#L124-L128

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
variable {R0 : Type} [CommRing R0] [IsDomain R0] {ι : Type} [Fintype ι] {r : ℕ} [NeZero r]

theorem Formalism.MainNotions.G.symbolGeneratorData.dv_map_pol {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') {n : ℕ} (d : ι → ℕ)
    (G : MvPolynomial (ι × Fin n) R) (hG : G ∈ Pol R n d) : MvPolynomial.map f G ∈ Pol R' n d := by sorry
