-- Prove2me | Theorems.hex_e8.hex_9f.Thm_Formalism_L2_Pj_LocFldPf_isAdicComplete
-- name    : Formalism.L2.Pj.LocFldPf.isAdicComplete
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:29:40.272444+00:00
-- url     : https://prove2.me/theorems/e89f6f8a-a41d-50c3-bdfc-9fdd6f6eb7ee
-- title:
--   Loc Fld Pf: is Adic Complete
-- statement:
--   The Loc Fld Pf construction uses the is Adic Complete property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/LocFld.lean#L108-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/LocFld.lean#L108-L109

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
variable {R : Type} [CommRing R] [IsDedekindDomain R] {L : Type} [Field L] [Algebra R L]
  [IsFractionRing R L] (w : HeightOneSpectrum R)
local notation "Lw" => adicCompletion L w
local notation "Ow" => adicCompletionIntegers L w

theorem Formalism.L2.Pj.LocFldPf.isAdicComplete : IsAdicComplete (IsLocalRing.maximalIdeal Ow) Ow := by sorry
