-- Prove2me | Theorems.hex_fc.hex_bb.Thm_Formalism_L2_SG_Pf_form_coord
-- name    : Formalism.L2.SG.Pf.form_coord
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T09:08:51.866583+00:00
-- url     : https://prove2.me/theorems/fcbb2201-97fd-5a13-a2cc-3e6478337a7b
-- title:
--   Pf: form coord
-- statement:
--   The Pf construction uses the form coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ReHermitianCombinationNonpos.lean#L631-L643
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ReHermitianCombinationNonpos.lean#L631-L643

import Definitions.hex_69.hex_cb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Corank
import Definitions.hex_6f.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_FlagVectorMemLocalization
import Definitions.hex_19.hex_23.Def_Lemmata_GeneralBFactThirdForm_Imports
import Definitions.hex_ee.hex_6e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ReHermitianCombinationNonpos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField Module
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat

theorem Formalism.L2.SG.Pf.form_coord {E : Type} [Field E] [NumberField E] [StarRing E] (S : Formalism.BasicNotions.HSpace E) (τ : E →+* ℂ)
    (hconj : ∀ a : E, τ (star a) = starRingEnd ℂ (τ a)) (a b : S.V) :
    τ (S.hT a b) = cform (S.gram.map τ) (fun i => τ (S.frame.equivFun a i))
      (fun j => τ (S.frame.equivFun b j)) := by sorry
