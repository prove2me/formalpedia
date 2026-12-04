-- Prove2me | Theorems.hex_f2.hex_e4.Thm_Formalism_IndefR_CxPass_In3_pSand_of
-- name    : Formalism.IndefR.CxPass.In3.pSand_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T17:49:46.216149+00:00
-- url     : https://prove2.me/theorems/f2e4238e-4086-5bdb-841a-b48b644478f7
-- title:
--   In3: p Sand of
-- statement:
--   The In3 construction uses the p Sand of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/RowGSurj.lean#L200-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/RowGSurj.lean#L200-L233

import Mathlib
import Definitions.hex_9f.hex_79.Def_Formalism_LocalToGlobal_IndefiniteReal_InBlock
import Definitions.hex_1f.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassSand
import Definitions.hex_ec.hex_34.Def_Formalism_LocalToGlobal_IndefiniteReal_RowGSurj
import Theorems.hex_d1.hex_4a.Thm_Formalism_IndefR_CxPass_In_pSand_of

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
open Formalism.IndefR.CxPass.In3
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 I0 Ty T : Type} {m : ℕ}
  (I : In3 K G Pl0 I0 Ty T m)

theorem Formalism.IndefR.CxPass.In3.pSand_of (hJt : I.PJt) (hJ : I.PJ) (hρ : I.PRho) (hR : I.PRange) : I.PSand := by sorry
