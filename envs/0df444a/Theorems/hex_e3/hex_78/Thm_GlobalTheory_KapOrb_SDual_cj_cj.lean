-- Prove2me | Theorems.hex_e3.hex_78.Thm_GlobalTheory_KapOrb_SDual_cj_cj
-- name    : GlobalTheory.KapOrb.SDual.cj_cj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T18:48:13.744478+00:00
-- url     : https://prove2.me/theorems/e378993b-70c8-577f-8187-444ee691a9e8
-- title:
--   SDual: cj cj
-- statement:
--   The SDual construction uses the cj cj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackLatticeSelfDualOfUnitary.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackLatticeSelfDualOfUnitary.lean#L24-L27

import Mathlib
import Definitions.hex_40.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusOfSpec
import Definitions.hex_ec.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralSummandGoodPlaceIndicator
import Definitions.hex_af.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackLatticeSelfDualOfUnitary
import Theorems.hex_20.hex_6c.Thm_Formalism_MainNotions_StandardLattice_cj_cj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.UnitaryBC IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep Formalism.UG GlobalTheory.BCT GlobalTheory.KapLat GlobalTheory.KapOrb
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.KapOrb GlobalTheory.KapOrb.SDual
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.KapOrb.SDual.cj_cj {w : Pl E} {K : GlobalTheory.UnitLemma.UQ} {e : K.E ≃+* w.adicCompletion E} (hB : Bridge w K e)
    (t : w.adicCompletion E) : cj w (cj w t) = t := by sorry
