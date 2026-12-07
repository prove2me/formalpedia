-- Prove2me | Theorems.hex_dc.hex_31.Thm_GlobalTheory_AmpleSymModel_hyp_ell
-- name    : GlobalTheory.AmpleSymModel.hyp_ell
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T19:31:52.470839+00:00
-- url     : https://prove2.me/theorems/dc314c3f-e2c3-5037-98b1-f56e3830f284
-- title:
--   Ample Sym Model: hyp ell
-- statement:
--   The Ample Sym Model construction uses the hyp ell property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/PlaceShiftStatements/IsRelAcyclicPolAVBase.lean#L20-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/PlaceShiftStatements/IsRelAcyclicPolAVBase.lean#L20-L26

import Mathlib
import Definitions.hex_db.hex_d0.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_AmpleVanishingSym
import Definitions.hex_64.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IffAmpleVanishing_932a67836d85ffee
import Definitions.hex_32.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsLeNatCastNeZero
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_c8.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_IsRelAcyclicPolAVBase
import Theorems.hex_66.hex_d6.Thm_GlobalTheory_AmpleAcyclicModel_hyp_ell

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CxForm (IsRelAcyclic)
open GlobalTheory GlobalTheory.AbLaw GlobalTheory.RelAcyclicAmple
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AmpleSymModel

theorem GlobalTheory.AmpleSymModel.hyp_ell {K : Type} [Field K] (W : WeierstrassCurve K) [W.IsElliptic] :
    IsAbelianScheme (WeierstrassCurve.ellPolAV W).A ∧ (WeierstrassCurve.ellPolAV W).g = 1 ∧
      (WeierstrassCurve.ellPolAV W).L.IsLB ∧
      Out.RelAmple (WeierstrassCurve.ellPolAV W).A (WeierstrassCurve.ellPolAV W).L ∧
      Out.Sym (WeierstrassCurve.ellPolAV W).A (WeierstrassCurve.ellPolAV W).L := by sorry
