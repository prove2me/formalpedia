-- Prove2me | Theorems.hex_e5.hex_23.Thm_GlobalTheory_Cyc_InvBasis_sol_eq_zero
-- name    : GlobalTheory.Cyc.InvBasis.sol_eq_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:40:34.962232+00:00
-- url     : https://prove2.me/theorems/e523c8a1-8b87-5f8c-9431-80c617c38dc4
-- title:
--   Inv Basis: sol eq zero
-- statement:
--   The Inv Basis construction uses the sol eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsInvariantBasis.lean#L82-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsInvariantBasis.lean#L82-L98

import Mathlib
import Definitions.hex_30.hex_31.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemEurOfTeichmullerSeries
import Definitions.hex_c3.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicPowerSeriesAlgHomActionLaws
import Definitions.hex_79.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormPowSubOneOfNotDvd
import Definitions.hex_b9.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAddValuationFinExt
import Definitions.hex_4a.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvariantBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Cyc PowerSeries
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.InvBasis
variable {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]
  (γ : K⟦X⟧ →ₐ[K] K⟦X⟧) (G : Matrix ι ι K⟦X⟧)

theorem GlobalTheory.Cyc.InvBasis.sol_eq_zero (hγ : constantCoeff (γ X) = 0) (hG : G.map constantCoeff = 1)
    (hu : ∀ n, n ≠ 0 → coeff 1 (γ X) ^ n ≠ 1) (c : ι → K⟦X⟧) (h0 : ∀ i, constantCoeff (c i) = 0)
    (hc : G.mulVec (fun j => γ (c j)) = c) : c = 0 := by sorry
