-- Prove2me | Theorems.hex_ff.hex_a4.Thm_P2M_Formalism_L2_KerInert_Loc_cc_logF__d138f081ffe7
-- name    : P2M_Formalism_L2_KerInert_Loc_cc_logF__d138f081ffe7
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:56:14.375591+00:00
-- url     : https://prove2.me/theorems/ffa41892-a0fc-5742-835c-6dd1ff16d604
-- title:
--   P2 M Formalism L2 Ker Inert Loc cc log F  d138f081ffe7: P2 M Formalism L2 Ker Inert Loc cc log F  d138f081ffe7
-- statement:
--   The P2 M Formalism L2 Ker Inert Loc cc log F  d138f081ffe7 construction uses the P2 M Formalism L2 Ker Inert Loc cc log F  d138f081ffe7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/LocalLevelIsKOneAtT.lean#L233-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/LocalLevelIsKOneAtT.lean#L233-L236

import Definitions.hex_fe.hex_db.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementLoc
import Definitions.hex_fc.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalLevelIsKOneAtT
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.PairingIndexBounds.PowerSeriesNecessity
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.Loc
variable {p : ℕ} [Fact p.Prime]

theorem P2M_Formalism_L2_KerInert_Loc_cc_logF__d138f081ffe7 (K1 : Type) [Field K1] [Algebra (K0 p) K1] :
    PowerSeries.constantCoeff (PowerSeries.map (algebraMap (K0 p) K1) (logF p)) = 0 := by sorry

alias «Formalism».«L2».«KerInert».«Loc».«cc_logF'» := P2M_Formalism_L2_KerInert_Loc_cc_logF__d138f081ffe7
