-- Prove2me | Theorems.hex_dd.hex_44.Thm_GlobalTheory_ZH_baseFacts_hasGeo_exists_clos
-- name    : GlobalTheory.ZH.baseFacts_hasGeo_exists_clos
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:10:41.205693+00:00
-- url     : https://prove2.me/theorems/dd441049-3719-5754-94fb-4f918013db2e
-- title:
--   ZH: base Facts has Geo exists clos
-- statement:
--   The ZH construction uses the base Facts has Geo exists clos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/BaseFactsHasGeoExistsClos.lean#L22-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/BaseFactsHasGeoExistsClos.lean#L22-L34

import Mathlib
import Definitions.hex_de.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_BaseFactsOfIsEE
import Definitions.hex_53.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HasGradedChartsNearGenericPointClosureStatement
import Definitions.hex_55.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NonemptyAbelianSchemeProjectiveClosureStatement
import Definitions.hex_0a.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NonemptyClosureExtensionAbelianSchemeStatement
import Definitions.hex_1a.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ClosureTestsExistAndReductionIndependentStatement
import Definitions.hex_b4.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HasGeometricTestOfHasUniformisedTestStatement
import Definitions.hex_b9.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FibreEqSpecialFibreOfReductionIndepStatement
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_42.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_BaseFactsHasGeoExistsClos
import Theorems.hex_94.hex_70.Thm_GlobalTheory_AbLaw_SecOn_finite
import Theorems.hex_b5.hex_71.Thm_GlobalTheory_Descent_finite
import Theorems.hex_b0.hex_b8.Thm_GlobalTheory_GenericFreeness_HasBasisAway_free
import Theorems.hex_46.hex_36.Thm_GlobalTheory_Published_AbMulNSt_finite
import Theorems.hex_67.hex_1c.Thm_GlobalTheory_SectionRingIso_core

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.ZH

theorem GlobalTheory.ZH.baseFacts_hasGeo_exists_clos : GlobalTheory.UT.LL → UTorsSt → ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] [ArithBase o Ω] (S : ThetaSys o Ω) (ρ : S.Real) (M : RatModel o Ω) (U₀ : M.Z.Opens) (EE : M.Lat S.J), S.Big → ρ.HasU → S.Over₀ M U₀ → S.IsEE M U₀ EE → BaseFacts S M U₀ EE ∧ ρ.HasGeo ∧ ∃ (Q : Clos ρ M U₀ EE) (ex : Q.Ext), ex.core.HasTests ∧ ex.core.Indep ∧ ex.core.Fib ∧ ex.core.HasCharts := by sorry
