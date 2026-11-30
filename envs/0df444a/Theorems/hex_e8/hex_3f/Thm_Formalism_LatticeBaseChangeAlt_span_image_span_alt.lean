-- Prove2me | Theorems.hex_e8.hex_3f.Thm_Formalism_LatticeBaseChangeAlt_span_image_span_alt
-- name    : Formalism.LatticeBaseChangeAlt.span_image_span_alt
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T04:39:50.570794+00:00
-- url     : https://prove2.me/theorems/e83f8921-ff61-41ba-8503-f46c8cfaaaec
-- title:
--   Lattice Base Change Alt: span image span alt
-- statement:
--   The Lattice Base Change Alt construction uses the span image span alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FilteredPoleLength/LocalDescentLevels/LinearIndependentOfIsBaseChange.lean#L30-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FilteredPoleLength/LocalDescentLevels/LinearIndependentOfIsBaseChange.lean#L30-L43

import Definitions.hex_52.hex_78.Def_Formalism_FilteredPoleLength_ReducedBasisBounds_BetaSesquilinearity
import Definitions.hex_79.hex_8e.Def_Formalism_FilteredPoleLength_LocalDescentLevels_LinearIndependentOfIsBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.LatticeBaseChangeAlt
open Module

theorem Formalism.LatticeBaseChangeAlt.span_image_span_alt {K K' V V₁ : Type} [Field K] [Field K'] [Algebra K K']
    [AddCommGroup V] [Module K V] [AddCommGroup V₁] [Module K' V₁] [Module K V₁]
    [IsScalarTower K K' V₁] (j : V →ₗ[K] V₁) (s : Set V) :
    Submodule.span K' (j '' (Submodule.span K s : Set V)) = Submodule.span K' (j '' s) := by sorry
