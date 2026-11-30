-- Prove2me | Theorems.hex_dd.hex_bf.Thm_Formalism_L2_Pj_LocFldPf_lt_one_iff_le
-- name    : Formalism.L2.Pj.LocFldPf.lt_one_iff_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:30:08.067051+00:00
-- url     : https://prove2.me/theorems/ddbf0a79-b1cb-5b95-a61b-e109afe524cf
-- title:
--   Loc Fld Pf: lt one iff le
-- statement:
--   The Loc Fld Pf construction uses the lt one iff le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/LocFld.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/LocFld.lean#L14-L17

import Definitions.hex_d4.hex_fd.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntAllProof
import Definitions.hex_1f.hex_92.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocFld
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open IsDedekindDomain NumberField HeightOneSpectrum Filter
open scoped WithZero Topology
open Formalism.L2.Pj.LocFldPf

theorem Formalism.L2.Pj.LocFldPf.lt_one_iff_le (g : ℤᵐ⁰) : g < 1 ↔ g ≤ WithZero.exp (-1 : ℤ) := by sorry
