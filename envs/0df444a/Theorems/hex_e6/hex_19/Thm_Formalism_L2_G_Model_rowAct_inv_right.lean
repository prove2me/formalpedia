-- Prove2me | Theorems.hex_e6.hex_19.Thm_Formalism_L2_G_Model_rowAct_inv_right
-- name    : Formalism.L2.G.Model.rowAct_inv_right
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T17:16:18.616045+00:00
-- url     : https://prove2.me/theorems/e61923b7-d29e-5379-b57e-747966eb039f
-- title:
--   Model: row Act inv right
-- statement:
--   The Model construction uses the row Act inv right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/Cartan.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/Cartan.lean#L17-L21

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

theorem Formalism.L2.G.Model.rowAct_inv_right (K : Type) [Field K] (k n : ℕ) (g : Matrix (Fin k) (Fin k) K) (hg : IsUnit g.det)
    (P : MvPolynomial (Fin k × Fin n) K) : rowAct K g (rowAct K g⁻¹ P) = P := by sorry
