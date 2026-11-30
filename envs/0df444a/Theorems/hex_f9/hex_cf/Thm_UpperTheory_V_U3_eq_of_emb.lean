-- Prove2me | Theorems.hex_f9.hex_cf.Thm_UpperTheory_V_U3_eq_of_emb
-- name    : UpperTheory.V.U3.eq_of_emb
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T13:38:06.715744+00:00
-- url     : https://prove2.me/theorems/f9cfa786-b65f-560c-9550-11712fc8356f
-- title:
--   U3: eq of emb
-- statement:
--   The U3 construction uses the eq of emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/BoxDefs.lean#L44-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/BoxDefs.lean#L44-L48

import Definitions.hex_af.hex_1c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_IsLocPres
import Definitions.hex_79.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_BoxDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.U3
open Matrix IsLocalRing UpperTheory.V.Alg

theorem UpperTheory.V.U3.eq_of_emb {m : ℕ} {R : Type*} [CommRing R] {x y : GG m R} (h : x.right = y.right) (e : emb x = emb y) :
    x = y := by sorry
