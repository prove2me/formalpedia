-- Prove2me | Theorems.hex_e2.hex_83.Thm_Formalism_MainNotions_Proposition5Numerics_PartialSpanProjection_supp_of_mem
-- name    : Formalism.MainNotions.Proposition5Numerics.PartialSpanProjection.supp_of_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-09T18:46:39.896678+00:00
-- url     : https://prove2.me/theorems/e2838abc-11dc-5ab1-912c-fdc7f23fbfb9
-- title:
--   Partial Span Projection: supp of mem
-- statement:
--   The Partial Span Projection construction uses the supp of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/ProjectionMemPartialSpan.lean#L64-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/ProjectionMemPartialSpan.lean#L64-L67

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

theorem Formalism.MainNotions.Proposition5Numerics.PartialSpanProjection.supp_of_mem {S : Set σ} {A : MvPolynomial σ O} (hA : A ∈ supported O S) {a : σ →₀ ℕ}
    (ha : a ∈ A.support) : ∀ v ∈ a.support, v ∈ S := by sorry
