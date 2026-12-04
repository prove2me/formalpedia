-- Prove2me | Theorems.hex_eb.hex_11.Thm_Formalism_IndefR_CxPass_In3_opAll_comm
-- name    : Formalism.IndefR.CxPass.In3.opAll_comm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T17:50:02.378849+00:00
-- url     : https://prove2.me/theorems/eb112ccf-f2e2-5862-b2c2-9e03742a5672
-- title:
--   In3: op All comm
-- statement:
--   The In3 construction uses the op All comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/MajorantAtBaseEqInnerOfPackage.lean#L81-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/MajorantAtBaseEqInnerOfPackage.lean#L81-L85

import Mathlib
import Definitions.hex_9f.hex_79.Def_Formalism_LocalToGlobal_IndefiniteReal_InBlock
import Definitions.hex_ae.hex_e3.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassMet
import Definitions.hex_11.hex_9a.Def_Formalism_LocalToGlobal_Divisibility_TrivialExtensionSideWellFormed
import Definitions.hex_f4.hex_5e.Def_Formalism_LocalToGlobal_IndefiniteReal_MajorantAtBaseEqInnerOfPackage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.CxPass
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx Formalism.L2.GlobalTheoryTheory.DivPassage
open Formalism.IndefR.CxPass.In
open Formalism.IndefR.CxPass.In3
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 I0 Ty T : Type} {m : ℕ}
  (I : In3 K G Pl0 I0 Ty T m)
variable {I}

theorem Formalism.IndefR.CxPass.In3.opAll_comm {s : ℕ} (h : I.Hyp s) (g : G) (k : (I.A3.rowI I.A.fam.μ0).OpIx) :
    Commute ((I.A3.rowI I.A.fam.μ0).opAll k) ((I.A.fam.R I.A.fam.μ0).r g) := by sorry
