-- Prove2me | Theorems.hex_f2.hex_db.Thm_GlobalTheory_FinZeta_AbsConv_local_place
-- name    : GlobalTheory.FinZeta.AbsConv.local_place
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:31:24.809762+00:00
-- url     : https://prove2.me/theorems/f2dba810-0aae-5d7b-b8a6-c0a989662ccd
-- title:
--   Abs Conv: local place
-- statement:
--   The Abs Conv construction uses the local place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LocalZetaSumsAbsolutelyConvergentUniform.lean#L81-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LocalZetaSumsAbsolutelyConvergentUniform.lean#L81-L115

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

theorem GlobalTheory.FinZeta.AbsConv.local_place (hP : GlobalTheory.Published.UnramifiedDoublingGL) (D : D7) (V : HSp D) (hr : V.rank = D.R.r)
    (z : HeightOneSpectrum (𝓞 D.host.E) → ℂˣ) (hz : ∀ w, ‖(z w : ℂ)‖ = 1) (v : HeightOneSpectrum (𝓞 D.host.F))
    (φ : Gv V v → ℂ) (hφ : IsLocKer V D.R.nV z v φ) :
    ∃ A : ℝ, HasSum (fun a : Gv V v ⧸ Kv V v => ‖φ a.out‖) A ∧
      |A - 1| ≤ 27 ^ D.R.r * (((Ideal.absNorm v.asIdeal : ℕ) : ℝ) ^ 2)⁻¹ := by sorry
