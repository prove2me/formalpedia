-- Prove2me | Theorems.hex_ea.hex_75.Thm_Formalism_L2_Col_monH_orth
-- name    : Formalism.L2.Col.monH_orth
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T19:59:48.918502+00:00
-- url     : https://prove2.me/theorems/ea751e8a-9ad1-596c-87ec-c978c64363aa
-- title:
--   Col: mon H orth
-- statement:
--   The Col construction uses the mon H orth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientMapHeightBound.lean#L164-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientMapHeightBound.lean#L164-L171

import Mathlib
import Definitions.hex_19.hex_78.Def_Formalism_LocalToGlobal_Columns_StandardDeltaIntegralCoeffs
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_e5.hex_cf.Def_Formalism_LocalToGlobal_LatticeGeometry_OperatorNormFibers_PDescentCutA
import Definitions.hex_e4.hex_bb.Def_Formalism_LocalToGlobal_Columns_CoefficientMapHeightBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module MvPolynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLatticesTheory Formalism.HN Formalism.L2.Forms
variable (K : Type) [Field K] [NumberField K] [StarRing K] {ι : Type} [Fintype ι] {n : ℕ} (lam : ι → DomWeight n)

theorem Formalism.L2.Col.monH_orth (v : InfinitePlace K) (m m' : MonI lam) (h : m ≠ m') :
    majAt (Pi.basisFun K (MonI lam)) (fun _ => (monD lam)⁻¹) v (Pi.single m 1) (Pi.single m' 1) = 0 := by sorry
