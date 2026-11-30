-- Prove2me | Theorems.hex_dc.hex_87.Thm_Formalism_L2_G_Pend_det_unit_cols
-- name    : Formalism.L2.G.Pend.det_unit_cols
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:46:58.959656+00:00
-- url     : https://prove2.me/theorems/dc876045-3918-539c-ad1b-e6e9f4704144
-- title:
--   Pend: det unit cols
-- statement:
--   The Pend construction uses the det unit cols property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/CardFilterValLt.lean#L481-L498
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/CardFilterValLt.lean#L481-L498

import Definitions.hex_06.hex_4a.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DetYtMatNeZero
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_c5.hex_e1.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CardFilterValLt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
variable {R : Type*} [CommRing R]

theorem Formalism.L2.G.Pend.det_unit_cols {n m : ℕ} (hm : m ≤ n) (W : Matrix (Fin n) (Fin n) R)
    (hW : ∀ a t : Fin n, m ≤ t.val → W a t = if a = t then 1 else 0) :
    W.det = (Matrix.of fun p q : Fin m => W (Fin.castLE hm p) (Fin.castLE hm q)).det := by sorry
