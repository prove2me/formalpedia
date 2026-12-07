-- Prove2me | Theorems.hex_e2.hex_d5.Thm_GlobalTheory_HTW_RecS_fam_jointBCD_closed
-- name    : GlobalTheory.HTW.RecS.fam_jointBCD_closed
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:36:58.696458+00:00
-- url     : https://prove2.me/theorems/e2d51ea1-cacb-5d08-b49f-3fb4683718ff
-- title:
--   Rec S: fam joint BCD closed
-- statement:
--   The Rec S construction uses the fam joint BCD closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ConclusionJaIffPxn0Condition.lean#L20-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ConclusionJaIffPxn0Condition.lean#L20-L26

import Mathlib
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_c6.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmissibleParameterJ
import Definitions.hex_27.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CommutingEndomorphismCondition
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsRhoPtOfSplitting
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_69.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThickLetterWordLatticeSurjectionHypotheses
import Definitions.hex_46.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HodgeTateJumpsAtModulesForSign
import Definitions.hex_2d.hex_22.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FamJointBCD
import Definitions.hex_9f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertPrimeNeTypePrimeStatement
import Definitions.hex_f8.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PointInFamilyCrystallineStatement
import Definitions.hex_d2.hex_55.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConclusionJaIffPxn0Condition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory GlobalTheory.HTW GlobalTheory.HTW.RecS

theorem GlobalTheory.HTW.RecS.fam_jointBCD_closed : GlobalTheory.Published.FontaineBcris → (∀ D : D7, LocalSituation.adm7 D) → (∀ (D : D7) (i : D.nd.Loc), TruncatedSeriesCountingIdentities.FontaineAtPlacesOverL (D := D) i) → (∀ D : D7, AdmissibleParameterJ.JumpBoundClosedForm D) → ∀ {eps : ℝ} (Fm : FamP eps) (R : KillingConditions.RowK), ∃ x0 : ℝ, ∀ x ≥ x0, Fm.x1 < x → ∀ (j : Fm.Ix x) (HW : HWOf (Fm.D x j).loc) (X : KillingConditions.HubData (Fm.D x j)), AdmissibleParameterJ.AdmJ (Fm.L x j) → GlobalTheory.PtCore.PtFam (Fm.D x j) X.r X.ρ → KillingConditions.JointParametersHubConditions (Fm.L x j) HW X R := by sorry
