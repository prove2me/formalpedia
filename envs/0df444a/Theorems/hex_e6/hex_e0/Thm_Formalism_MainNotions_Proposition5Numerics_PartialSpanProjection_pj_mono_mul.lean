-- Prove2me | Theorems.hex_e6.hex_e0.Thm_Formalism_MainNotions_Proposition5Numerics_PartialSpanProjection_pj_mono_mul
-- name    : Formalism.MainNotions.Proposition5Numerics.PartialSpanProjection.pj_mono_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T19:05:22.525956+00:00
-- url     : https://prove2.me/theorems/e6e0108f-76ff-57aa-af19-c2fb7da61ec4
-- title:
--   Partial Span Projection: pj mono mul
-- statement:
--   The Partial Span Projection construction uses the pj mono mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/ProjectionMemPartialSpan.lean#L91-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/ProjectionMemPartialSpan.lean#L91-L123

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

theorem Formalism.MainNotions.Proposition5Numerics.PartialSpanProjection.pj_mono_mul (j : ι) (q : MvPolynomial σ O →ₗ[O] MvPolynomial σ O) {a b : σ →₀ ℕ}
    (ha : ∀ v ∈ a.support, π v = j) (hb : ∀ v ∈ b.support, π v ≠ j) (ca cb : O) :
    pj π j q (monomial a ca * monomial b cb) = q (monomial a ca) * monomial b cb := by sorry
