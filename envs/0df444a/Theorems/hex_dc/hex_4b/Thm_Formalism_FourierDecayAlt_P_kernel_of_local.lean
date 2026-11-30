-- Prove2me | Theorems.hex_dc.hex_4b.Thm_Formalism_FourierDecayAlt_P_kernel_of_local
-- name    : Formalism.FourierDecayAlt.P.kernel_of_local
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T11:32:52.036738+00:00
-- url     : https://prove2.me/theorems/dc4b5238-bcc4-4602-8acd-913e582d67d8
-- title:
--   P: kernel of local
-- statement:
--   The P construction uses the kernel of local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AxiomsFromFamilies.lean#L385-L387
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AxiomsFromFamilies.lean#L385-L387

import Definitions.hex_c7.hex_19.Def_Formalism_HermitianCurvature_StatementJ
import Definitions.hex_99.hex_8b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AxiomsFromFamilies
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset NumberField Formalism.FourierDecayAlt Formalism.FourierDecayAlt.J
open scoped ComplexConjugate ComplexOrder
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P

theorem Formalism.FourierDecayAlt.P.kernel_of_local : KernelOfLocal := by sorry
