-- Prove2me | Theorems.hex_e6.hex_c7.Thm_GlobalTheory_L1WeightExponents_abs_exOf
-- name    : GlobalTheory.L1WeightExponents.abs_exOf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:41:49.536774+00:00
-- url     : https://prove2.me/theorems/e6c778c7-ab89-5af6-8a81-1961000ea417
-- title:
--   L1 Weight Exponents: abs ex Of
-- statement:
--   The L1 Weight Exponents construction uses the abs ex Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumAbsExponentLeL1Norm.lean#L34-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumAbsExponentLeL1Norm.lean#L34-L38

import Mathlib
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_33.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValVwProdLe
import Definitions.hex_15.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumAbsExponentLeL1Norm
import Theorems.hex_e8.hex_9f.Thm_Formalism_L2_Pj_LocFldPf_isAdicComplete
import Theorems.hex_24.hex_a2.Thm_GlobalTheory_AdicCompl_isAdicComplete
import Theorems.hex_8b.hex_10.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EpsilonPairingZeta_IsIntegers_isAdicComplete
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_d5.hex_1f.Thm_GlobalTheory_PadicComplexHost_isAdicComplete

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.EigenSplit GlobalTheory.Frames GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovHt GlobalTheory.CovTop
attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] algPadicInt algPadicField towerPadic factPadic GlobalTheory.PadicComplexHost.isAdicComplete
open GlobalTheory GlobalTheory.L1WeightExponents
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.L1WeightExponents.abs_exOf (Dw : Datum H) (u : GlobalTheory.AllWt.Weight Dw) (s : Σ τ : E →+* ℂ, Fin (Dw.mult τ)) :
    |(exOf Dw u 0 (some s) : ℝ)| = (idx Dw s).elim 0 (fun t => |(u t.1 t.2 : ℝ)|) := by sorry
