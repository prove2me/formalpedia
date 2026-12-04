-- Prove2me | Theorems.hex_df.hex_36.Thm_Formalism_L2_KerInert_Ent_geP_smul
-- name    : Formalism.L2.KerInert.Ent.geP_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:14:26.980537+00:00
-- url     : https://prove2.me/theorems/df367766-3abb-5c44-9d9b-735d37962cdb
-- title:
--   Ent: ge P smul
-- statement:
--   The Ent construction uses the ge P smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/AdmissibleThirdOfSecondEleventh.lean#L59-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/AdmissibleThirdOfSecondEleventh.lean#L59-L63

import Definitions.hex_fe.hex_db.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementLoc
import Definitions.hex_55.hex_71.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_RestEntOf
import Definitions.hex_ce.hex_1c.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AdmissibleThirdOfSecondEleventh
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf Formalism.L2.PairingIndexBounds.PowerSeriesNecessity Finset
attribute [local instance] Formalism.L2.G.Pend.wittFractionAlgebraCp
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.Ent
variable {p : ℕ} [Fact p.Prime]

theorem Formalism.L2.KerInert.Ent.geP_smul {τ : Type} {a : MvPolynomial τ ℂ_[p]} {c : ℂ_[p]} (hc : c ∈ Formalism.L2.G.Pend.OcC p) (h : GeP a) :
    GeP (c • a) := by sorry
