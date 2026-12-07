-- Prove2me | Theorems.hex_e2.hex_1d.Thm_GlobalTheory_CuspFrechet_isSmoothModRep
-- name    : GlobalTheory.CuspFrechet.isSmoothModRep
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:19:54.942804+00:00
-- url     : https://prove2.me/theorems/e21db0c7-4f37-5003-b729-d33da7461098
-- title:
--   Cusp Frechet: is Smooth Mod Rep
-- statement:
--   The Cusp Frechet construction uses the is Smooth Mod Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsSmoothCuspFormFrechetModerateGrowthRep.lean#L418-L453
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsSmoothCuspFormFrechetModerateGrowthRep.lean#L418-L453

import Mathlib
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_74.hex_c2.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsGrowthSobNeTopOfIsAutFunSm
import Definitions.hex_63.hex_20.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RWordRTrAdelic
import Definitions.hex_3b.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCuspFunctionClosedUnderOperations
import Definitions.hex_65.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RderMemAutFormsCuspForms
import Definitions.hex_ec.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsCompactKinfAndConj
import Definitions.hex_d7.hex_47.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ModerateGrowthSobolevSizeRightTranslatePolyBoundStatement
import Definitions.hex_2a.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GrowthSobolevCauchyTendstoSmoothLimitStatement
import Definitions.hex_06.hex_75.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsCuspFunOfTendstoModerateGrowthSizeStatement
import Definitions.hex_c0.hex_08.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryAdelicHeightRealFrameElementLeHsPowStatement
import Definitions.hex_da.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ComplexDerivativeRightDerivativeCommutatorStatement
import Definitions.hex_8c.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TendstoModerateGrowthSizeTranslateNearOneStatement
import Definitions.hex_75.hex_67.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TendstoModerateGrowthSizeDifferenceQuotientStatement
import Definitions.hex_d7.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSmoothCuspFormFrechetModerateGrowthRep
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Matrix Filter
open GlobalTheory.Grow GlobalTheory.Size GlobalTheory.Mem.AutSpace GlobalTheory.Mem.RealTranslate GlobalTheory.PointAtPlaceHom
open scoped ENNReal NNReal Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CuspFrechet
variable {D : D7} {θ : InfFam D} {V : HSp D} {U : Subgroup (GA D V)} {N : ℕ}
variable {hU : IsOpen (U : Set (GA D V))}

theorem GlobalTheory.CuspFrechet.isSmoothModRep (hθ : IsInfFam θ) (A : GlobalTheory.ChainFr.Fr V) (τ : D.what₂.Tau) :
    GlobalTheory.SmoothGlob.IsSmoothModRep (A.ε τ) (sem θ N hU) (fun g => act N hU hθ (pt θ τ ((A.fr τ)⁻¹ * g * A.fr τ)))
      fun X => der N hU hθ τ ((A.fr τ)⁻¹ * X * A.fr τ) := by sorry
