-- Prove2me | Theorems.hex_fd.hex_f0.Thm_LateralTheory_CohomologicalPurity_Cl_span_comp
-- name    : LateralTheory.CohomologicalPurity.Cl.span_comp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:29:00.485987+00:00
-- url     : https://prove2.me/theorems/fdf0976c-342c-4e35-ba32-3adec71941f6
-- title:
--   Cl: span comp
-- statement:
--   The Cl construction uses the span comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafClCut.lean#L170-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafClCut.lean#L170-L172

import Definitions.hex_fb.hex_aa.Def_Development_EtaleCohomology_CohomologicalPurity_LeafIndExc
import Definitions.hex_a6.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_LeafClCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Cl
attribute [instance] Frame.cr
variable {d q : ℕ}

theorem LateralTheory.CohomologicalPurity.Cl.span_comp {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (x : Fin d → A) :
    Ideal.span (Set.range (φ ∘ x)) = (Ideal.span (Set.range x)).map φ := by sorry
