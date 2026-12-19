-- Prove2me | Theorems.hex_e9.hex_90.Thm_GlobalTheory_HilbertThetaSeries_LatBasis_bM_mulVec
-- name    : GlobalTheory.HilbertThetaSeries.LatBasis.bM_mulVec
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T15:15:20.73905+00:00
-- url     : https://prove2.me/theorems/e9904ef6-1afe-5d6b-b86c-2a889f5fef6f
-- title:
--   Lat Basis: b M mul Vec
-- statement:
--   The Lat Basis construction uses the b M mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/ExistsRealMatrixForLatticeAndDualWithDet.lean#L171-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/ExistsRealMatrixForLatticeAndDualWithDet.lean#L171-L179

import Mathlib
import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPos
import Definitions.hex_bd.hex_26.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_ExistsRealMatrixForLatticeAndDualWithDet
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Sd GlobalTheory.HilbertThetaSeries
open scoped Matrix
open GlobalTheory GlobalTheory.HilbertThetaSeries GlobalTheory.HilbertThetaSeries.LatBasis
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {κ : Type} [Fintype κ] [DecidableEq κ]
variable [DecidableEq (InfinitePlace F)]

theorem GlobalTheory.HilbertThetaSeries.LatBasis.bM_mulVec (ω : Module.Basis (InfinitePlace F) ℚ F) (a : F) (R : Matrix κ κ ℝ) (m : InfinitePlace F × κ → ℤ) :
    eM R (a • fun j => ∑ w, (m (w, j) : F) * ω w) = bM ω a R *ᵥ fun i => (m i : ℝ) := by sorry
