-- Prove2me | Theorems.hex_de.hex_ef.Thm_GlobalTheory_ParAtCompare_datAt_eq
-- name    : GlobalTheory.ParAtCompare.datAt_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:55:47.58676+00:00
-- url     : https://prove2.me/theorems/deefa54a-7bf5-532d-a43a-975dea2acf52
-- title:
--   Par At Compare: dat At eq
-- statement:
--   The Par At Compare construction uses the dat At eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/HalfOfPrimesIffLevelPb.lean#L36-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/HalfOfPrimesIffLevelPb.lean#L36-L36

import Mathlib
import Definitions.hex_84.hex_a8.Def_Formalism_LocalToGlobal_ProjectiveLattices_CoreAt
import Definitions.hex_5f.hex_3f.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_HalfLevelCoefficients
import Definitions.hex_2a.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HalfOfPrimesIffLevelPb
import Theorems.hex_9d.hex_a9.Thm_Formalism_L2_Pj_datHolds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ParAtCompare
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.IndefiniteRowSideFullHecke

theorem GlobalTheory.ParAtCompare.datAt_eq (D : D7) : HalfLevelCoefficients.datAt D = datumAtLift D _ (datHolds D) := by sorry
