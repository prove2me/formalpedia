-- Prove2me | Theorems.hex_e2.hex_09.Thm_Formalism_L2_G_Model_sub_om
-- name    : Formalism.L2.G.Model.sub_om
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T17:16:31.51919+00:00
-- url     : https://prove2.me/theorems/e2098185-dd10-5deb-a50c-5ddb8c515ef1
-- title:
--   Model: sub om
-- statement:
--   The Model construction uses the sub om property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/Cartan.lean#L142-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/Cartan.lean#L142-L166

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

theorem Formalism.L2.G.Model.sub_om {n s : ℕ} (hs0 : 0 < s) (hs : s ≤ n) (ν : Fin n → ℕ) (hν : Antitone ν)
    (h1 : 1 ≤ ν ⟨s - 1, by omega⟩) (h2 : ∀ b : Fin n, s ≤ b.val → ν b + 1 ≤ ν ⟨s - 1, by omega⟩) :
    ∃ ν₁ : Fin n → ℕ, Antitone ν₁ ∧ ν = ν₁ + om n s := by sorry
