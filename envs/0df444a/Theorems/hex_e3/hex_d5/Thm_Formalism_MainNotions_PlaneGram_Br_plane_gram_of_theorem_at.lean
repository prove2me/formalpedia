-- Prove2me | Theorems.hex_e3.hex_d5.Thm_Formalism_MainNotions_PlaneGram_Br_plane_gram_of_theorem_at
-- name    : Formalism.MainNotions.PlaneGram.Br.plane_gram_of_theorem_at
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:47:15.121651+00:00
-- url     : https://prove2.me/theorems/e3d51f07-dcd2-5705-a43a-e50309bf26d2
-- title:
--   Br: plane gram of theorem at
-- statement:
--   The Br construction uses the plane gram of theorem at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/BrData.lean#L723-L792
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/BrData.lean#L723-L792

import Definitions.hex_01.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrBase
import Definitions.hex_a3.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_AddMemSupportOfMemSupportCoefOut
import Definitions.hex_80.hex_c2.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_Monomial
import Definitions.hex_02.hex_7d.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.PlaneGram
open Formalism.MainNotions.PlaneGram.Br

theorem Formalism.MainNotions.PlaneGram.Br.plane_gram_of_theorem_at {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    (S : G.UniformizedDVR p O) {n' : ℕ} (hG : G.AdmissibleDVR p n' O) (hT : LiftBoundUniform (G.KK O) (vQ p S) p 1)
    {CH : ℝ} (hCH : 26 ≤ CH) : PlaneGramData.ProjectionDerivativeEstimate p O CH 2 24 60 := by sorry
