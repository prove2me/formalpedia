-- Prove2me | Theorems.hex_fb.hex_21.Thm_Formalism_MainNotions_Proposition5Numerics_toKK_support
-- name    : Formalism.MainNotions.Proposition5Numerics.toKK_support
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:14:33.884911+00:00
-- url     : https://prove2.me/theorems/fb21bde9-3427-587f-abb2-1cd822d4ef5c
-- title:
--   Proposition5 Numerics: to KK support
-- statement:
--   The Proposition5 Numerics construction uses the to KK support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/MembDegF.lean#L99-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/MembDegF.lean#L99-L107

import Definitions.hex_c2.hex_d8.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_HomCompRename
import Definitions.hex_fc.hex_70.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembDegF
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
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.G.symbolGeneratorData

theorem Formalism.MainNotions.Proposition5Numerics.toKK_support {O : Type} [CommRing O] [IsDomain O] {n' m r K : ℕ} (hk : m + 1 = r + K) (P : RRing O n' (r + K))
    (mm : Fin n' × Fin (r + K) →₀ ℕ) (h : mm ∈ P.support) :
    Finsupp.mapDomain (castVK hk) mm ∈ (toKK hk P).support := by sorry
