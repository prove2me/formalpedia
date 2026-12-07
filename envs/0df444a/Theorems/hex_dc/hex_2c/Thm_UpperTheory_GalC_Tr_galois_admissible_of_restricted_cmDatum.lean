-- Prove2me | Theorems.hex_dc.hex_2c.Thm_UpperTheory_GalC_Tr_galois_admissible_of_restricted_cmDatum
-- name    : UpperTheory.GalC.Tr.galois_admissible_of_restricted_cmDatum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:47:05.885566+00:00
-- url     : https://prove2.me/theorems/dc2cae03-f147-50df-a002-47dc8e7f2722
-- title:
--   Tr: galois admissible of restricted cm Datum
-- statement:
--   The Tr construction uses the galois admissible of restricted cm Datum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TypeConditions/GaloisAdmissibleOfRestrictedCmDatum.lean#L8-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TypeConditions/GaloisAdmissibleOfRestrictedCmDatum.lean#L8-L14

import Definitions.hex_ab.hex_86.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_Tie0CutOfTie0
import Definitions.hex_73.hex_71.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_AutomorphicGaloisAdmissible
import Definitions.hex_b4.hex_ba.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_GaloisAdmissibleOfRestrictedCmDatum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.GalC UpperTheory.GalC.Tr
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N

theorem UpperTheory.GalC.Tr.galois_admissible_of_restricted_cmDatum {D : D7} {c : CutD D} (h : UpperTheory.GalS.AutomorphicGaloisAdmissible D.nd D.naut) :
    UpperTheory.GalS.AutomorphicGaloisAdmissible (cut D c).nd (cut D c).naut := by sorry
