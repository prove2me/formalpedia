-- Prove2me | Theorems.hex_de.hex_26.Thm_GlobalTheory_ShFam_Pad_Pull_range_opn
-- name    : GlobalTheory.ShFam.Pad.Pull.range_opn
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T22:18:59.26593+00:00
-- url     : https://prove2.me/theorems/de26ff9c-c4dc-5659-a5f7-628f55a97881
-- title:
--   Pull: range opn
-- statement:
--   The Pull construction uses the range opn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalSystemModelMap.lean#L184-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalSystemModelMap.lean#L184-L188

import Mathlib
import Definitions.hex_e9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GrNormPush
import Definitions.hex_f6.hex_76.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameComposeRingHomBaseChangeStatement
import Definitions.hex_f8.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TransitionUniqueAndPointsStatement
import Definitions.hex_bd.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitSectionOfLocalValuesStatement
import Definitions.hex_f5.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsTangentOfUniqueIntegralLiftStatement
import Definitions.hex_14.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TangentFamilyOfUniqueLiftPrimeStatement
import Definitions.hex_a5.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrameCombinationCoeffUniqueStatement
import Definitions.hex_d1.hex_d7.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_DominatesLiftUnique
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_4d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalSystemModelMap
import Theorems.hex_b4.hex_6b.Thm_GlobalTheory_SS_OrdMono_chart
import Theorems.hex_04.hex_63.Thm_GlobalTheory_Specialise_HasCoords_chart
import Theorems.hex_71.hex_de.Thm_GlobalTheory_ZH_PowSec_GV_chart
import Theorems.hex_94.hex_eb.Thm_GlobalTheory_ZH_PowSec_Ratio_chart

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LocM GlobalTheory.TrueGeo GlobalTheory.Cartier
open Formalism.MainNotions.DIV.Cons (intO)
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv actR)
open GlobalTheory.LieMet MonObj
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Pad.Pull
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
variable {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}

theorem GlobalTheory.ShFam.Pad.Pull.range_opn (Z : Mdl Y i₀) {a : Fin Z.m} {R : Type} [CommRing R] {φ : Γ(Z.X, (Z.U a).1) →+* R}
    {w : Sp R ⟶ Z.X} (h : spMap φ ≫ Z.chart a = w) : Set.range w ⊆ Z.opn := by sorry
