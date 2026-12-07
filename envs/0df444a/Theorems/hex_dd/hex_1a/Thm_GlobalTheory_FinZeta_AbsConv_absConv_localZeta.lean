-- Prove2me | Theorems.hex_dd.hex_1a.Thm_GlobalTheory_FinZeta_AbsConv_absConv_localZeta
-- name    : GlobalTheory.FinZeta.AbsConv.absConv_localZeta
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:33:05.245747+00:00
-- url     : https://prove2.me/theorems/dd1af78c-62aa-5cfa-9152-5940e704fadd
-- title:
--   Abs Conv: abs Conv local Zeta
-- statement:
--   The Abs Conv construction uses the abs Conv local Zeta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LocalZetaSumsAbsolutelyConvergentUniform.lean#L117-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LocalZetaSumsAbsolutelyConvergentUniform.lean#L117-L126

import Definitions.hex_3a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConstMemBddAut
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_10.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NoExcludedParameterOfLiftParameters
import Definitions.hex_5e.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TendstoOneOfSummable
import Definitions.hex_cd.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsSatVecUOfDiag
import Definitions.hex_be.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasSumNormSphericalZetaKernelGLTrivialRepStatement
import Definitions.hex_7b.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormGLZetaSumTrivialParameterSubOneLeStatement
import Definitions.hex_73.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasSumNormSphericalZetaKernelUnramifiedUnitaryStatement
import Definitions.hex_ae.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormUnitaryZetaSumTrivialBoundSubOneLeStatement
import Definitions.hex_21.hex_11.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalZetaSumsAbsolutelyConvergentUniform
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.LFun GlobalTheory.AdelicU GlobalTheory.PRep GlobalTheory.FinZeta GlobalTheory.AdelicScalar GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.LiftRows
open Formalism.IndefR.Lev (levG levChi IsBaseFrame)
open Formalism.UG (IsUnifV qV IsUnramInv GU KU IsInertAt Hecke dosetInd IsCommensurated)
open Formalism.MainNotions.SchurIrreducible (IsSplit)
open GlobalTheory.LGrp (IsUnitarisable IsIrrSmooth bcParam)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinZeta GlobalTheory.FinZeta.AbsConv

theorem GlobalTheory.FinZeta.AbsConv.absConv_localZeta : GlobalTheory.Published.UnramifiedDoublingGL → ∀ (D : D7) (V : HSp D), V.rank = D.R.r → ∀ (z : HeightOneSpectrum (𝓞 D.host.E) → ℂˣ), (∀ w, ‖(z w : ℂ)‖ = 1) → ∀ (Sb : Finset (HeightOneSpectrum (𝓞 D.host.F))) (φ : ∀ v : {v : HeightOneSpectrum (𝓞 D.host.F) // v ∉ Sb}, Gv V v.1 → ℂ), (∀ v, IsLocKer V D.R.nV z v.1 (φ v)) → ∃ A : {v : HeightOneSpectrum (𝓞 D.host.F) // v ∉ Sb} → ℝ, Summable (fun v => A v - 1) ∧ ∀ v, HasSum (fun a : Gv V v.1 ⧸ Kv V v.1 => ‖φ v a.out‖) (A v) := by sorry
