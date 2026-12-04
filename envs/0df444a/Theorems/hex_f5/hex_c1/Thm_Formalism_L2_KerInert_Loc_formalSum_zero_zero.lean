-- Prove2me | Theorems.hex_f5.hex_c1.Thm_Formalism_L2_KerInert_Loc_formalSum_zero_zero
-- name    : Formalism.L2.KerInert.Loc.formalSum_zero_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:22:17.369286+00:00
-- url     : https://prove2.me/theorems/f5c1abdc-126e-5030-bcfd-3520dbd40bd5
-- title:
--   Loc: formal Sum zero zero
-- statement:
--   The Loc construction uses the formal Sum zero zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/LocalLevelIsKOneAtT.lean#L278-L301
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/LocalLevelIsKOneAtT.lean#L278-L301

import Definitions.hex_fe.hex_db.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementLoc
import Definitions.hex_fc.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalLevelIsKOneAtT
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

theorem Formalism.L2.KerInert.Loc.formalSum_zero_zero {τ : Type} {be : MvPowerSeries (Fin 2) (K0 p)} (hbe : BeProp p be) :
    sub2 p be (0 : MvPowerSeries τ (K0 p)) 0 = 0 := by sorry
