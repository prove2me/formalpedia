-- Prove2me | Theorems.hex_f9.hex_ff.Thm_P2M_PositivityTheory_ThKOwn_KPol_dot_zero__d499ef30f3ea
-- name    : P2M_PositivityTheory_ThKOwn_KPol_dot_zero__d499ef30f3ea
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:29:13.098163+00:00
-- url     : https://prove2.me/theorems/f9ffa44d-3f9f-5a26-8157-584836f9ceab
-- title:
--   P2 M Positivity Theory Th KOwn KPol dot zero  d499ef30f3ea: P2 M Positivity Theory Th KOwn KPol dot zero  d499ef30f3ea
-- statement:
--   The P2 M Positivity Theory Th KOwn KPol dot zero  d499ef30f3ea construction uses the P2 M Positivity Theory Th KOwn KPol dot zero  d499ef30f3ea property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SchwartzMoments/PolynomialFunctionalEvalContinuous.lean#L578-L580
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SchwartzMoments/PolynomialFunctionalEvalContinuous.lean#L578-L580

import Mathlib
import Definitions.hex_b0.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_PureEqPureA
import Definitions.hex_69.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzHeisLine
import Definitions.hex_0a.hex_20.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleTopology
import Definitions.hex_18.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_SchurTranslationsCharacters
import Definitions.hex_7c.hex_67.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_WeilRepresentationQuadraticDatum
import Definitions.hex_80.hex_44.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_BoundMulTranslate
import Definitions.hex_60.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAddCharSymplecticLocalLatticeEqOne
import Definitions.hex_7b.hex_ac.Def_Development_WeilBound_ThetaLifts_SchwartzMoments_SchwartzDqTendsto
import Definitions.hex_74.hex_85.Def_Development_WeilBound_ThetaLifts_SchwartzMoments_PolynomialFunctionalEvalContinuous
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
open scoped TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.CompanionTheory.Ar.RT.Inj
open scoped SchwartzMap LineDeriv
noncomputable section
open PositivityTheory PositivityTheory.ThKOwn PositivityTheory.ThKOwn.KPol
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.RT
variable {F : Type} [Field F] [NumberField F]
open GlobalTheory.CompanionTheory.SW.Core
variable {κ : Type} [Fintype κ]

theorem P2M_PositivityTheory_ThKOwn_KPol_dot_zero__d499ef30f3ea (x : κ → AF F) : x ⬝ᵥ iot (0 : κ → Af F) = 0 := by sorry

alias «PositivityTheory».«ThKOwn».«KPol».«dot_zero'» := P2M_PositivityTheory_ThKOwn_KPol_dot_zero__d499ef30f3ea
