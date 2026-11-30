-- Prove2me | Theorems.hex_f3.hex_0a.Thm_GlobalTheory_ParAtCompare_parAt_levelAt
-- name    : GlobalTheory.ParAtCompare.parAt_levelAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:47:49.979925+00:00
-- url     : https://prove2.me/theorems/f30a1bcb-f7fa-5d6f-8d7b-3b9bb8eaa312
-- title:
--   Par At Compare: par At level At
-- statement:
--   The Par At Compare construction uses the par At level At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/HalfOfPrimesIffLevelPb.lean#L38-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/HalfOfPrimesIffLevelPb.lean#L38-L41

import Mathlib
import Definitions.hex_84.hex_a8.Def_Formalism_LocalToGlobal_ProjectiveLattices_CoreAt
import Definitions.hex_5f.hex_3f.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_HalfLevelCoefficients
import Definitions.hex_2a.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HalfOfPrimesIffLevelPb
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

theorem GlobalTheory.ParAtCompare.parAt_levelAt (D : D7) (hF : OFull D) (hz : OZeta D) (hN : N1ab) (Mb : Ideal (𝓞 D.host.E))
    (h : HalfLevelCoefficients.IsHalf D Mb) :
    Formalism.L2.Pj.parAt D hF hz hN (HalfLevelCoefficients.levelAt D Mb h) (levelAt_spec D Mb h) = HalfLevelCoefficients.parAt D hF hz hN Mb h := by sorry
