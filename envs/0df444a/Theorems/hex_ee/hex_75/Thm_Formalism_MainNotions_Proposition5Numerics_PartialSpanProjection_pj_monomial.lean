-- Prove2me | Theorems.hex_ee.hex_75.Thm_Formalism_MainNotions_Proposition5Numerics_PartialSpanProjection_pj_monomial
-- name    : Formalism.MainNotions.Proposition5Numerics.PartialSpanProjection.pj_monomial
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T19:09:14.287032+00:00
-- url     : https://prove2.me/theorems/ee751fb3-d4cb-55cc-975b-e62f99f217e9
-- title:
--   Partial Span Projection: pj monomial
-- statement:
--   The Partial Span Projection construction uses the pj monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/ProjectionMemPartialSpan.lean#L84-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/ProjectionMemPartialSpan.lean#L84-L89

import Definitions.hex_2b.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembDefs
import Definitions.hex_f9.hex_43.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_ProjectionMemPartialSpan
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
open Formalism.MainNotions.Proposition5Numerics.PartialSpanProjection
variable {O : Type} [CommRing O] {σ : Type}
variable {ι : Type} (π : σ → ι)

theorem Formalism.MainNotions.Proposition5Numerics.PartialSpanProjection.pj_monomial (j : ι) (q : MvPolynomial σ O →ₗ[O] MvPolynomial σ O) (m : σ →₀ ℕ) (c : O) :
    pj π j q (monomial m c) =
      c • (q (monomial (m.filter (fun v => π v = j)) 1) * monomial (m.filter (fun v => π v ≠ j)) 1) := by sorry
