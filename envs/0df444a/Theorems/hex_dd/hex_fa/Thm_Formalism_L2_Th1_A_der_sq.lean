-- Prove2me | Theorems.hex_dd.hex_fa.Thm_Formalism_L2_Th1_A_der_sq
-- name    : Formalism.L2.Th1.A.der_sq
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T08:47:23.908649+00:00
-- url     : https://prove2.me/theorems/ddfa2600-2054-4dc6-b0e9-5b785bc5231f
-- title:
--   A: der sq
-- statement:
--   The A construction uses the der sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/WeierstrassTwoTorsion/WeierstrassSubstitution/FlowTrans.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/WeierstrassTwoTorsion/WeierstrassSubstitution/FlowTrans.lean#L18-L20

import Definitions.hex_45.hex_ba.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_StatementF
import Definitions.hex_00.hex_01.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_FlowTrans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.A
variable {A : Type u} [CommRing A]

theorem Formalism.L2.Th1.A.der_sq (d : Derivation ℤ A A) (a : A) : d (a ^ 2) = 2 * a * d a := by sorry
