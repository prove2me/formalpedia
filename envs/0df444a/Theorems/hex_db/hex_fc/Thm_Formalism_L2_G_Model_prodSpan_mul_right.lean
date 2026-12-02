-- Prove2me | Theorems.hex_db.hex_fc.Thm_Formalism_L2_G_Model_prodSpan_mul_right
-- name    : Formalism.L2.G.Model.prodSpan_mul_right
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T09:42:38.73418+00:00
-- url     : https://prove2.me/theorems/dbfc2feb-5f67-577c-a0c0-0bae0890f12a
-- title:
--   Model: prod Span mul right
-- statement:
--   The Model construction uses the prod Span mul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/Cartan.lean#L129-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/Cartan.lean#L129-L140

import Definitions.hex_da.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionLemmaBaseLevel
import Definitions.hex_7a.hex_34.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_MulMemRiemannRochSpaceAdd
import Definitions.hex_78.hex_ff.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_Cartan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility

theorem Formalism.L2.G.Model.prodSpan_mul_right (R : Type) [CommRing R] (r n : ℕ) (ν ν' ω : Fin n → ℕ)
    (h : MvPolynomial (Fin r × Fin n) R) (hh : h ∈ dualWeyl R r n ω) :
    ∀ X ∈ ProdSpan R r n ν ν', X * h ∈ ProdSpan R r n ν (ν' + ω) := by sorry
