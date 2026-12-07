-- Prove2me | Theorems.hex_dc.hex_6c.Thm_GlobalTheory_BSP_invariant_phi_solution_approx
-- name    : GlobalTheory.BSP.invariant_phi_solution_approx
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:13:44.462115+00:00
-- url     : https://prove2.me/theorems/dc6cc102-02a5-5dce-98d1-e0cc00d15944
-- title:
--   BSP: invariant phi solution approx
-- statement:
--   The BSP construction uses the invariant phi solution approx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InvariantPhiSolutionMemOE.lean#L12-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InvariantPhiSolutionMemOE.lean#L12-L25

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_d6.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LadicDescentStepToOEStatement
import Definitions.hex_44.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinOEStabilityPropertiesStatement
import Definitions.hex_12.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvariantPhiSolutionMemOE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
open GlobalTheory GlobalTheory.BSP

theorem GlobalTheory.BSP.invariant_phi_solution_approx (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (κ : Type) [Fintype κ]
    (c : κ → κ → WCb l) (hc : ∀ i j, c i j ∈ bk.OE) (n : ℕ) :
    ∀ (x b : κ → WCb l), (∀ j, b j ∈ bk.OE) → (∀ j, x j = ∑ i, frobW l (x i) * c i j + b j) →
      (∀ g : ↥(GK K), bk.FixFlat g → ∀ j, galW l (g : GQ l) (x j) = x j) →
      ∀ j, ∃ v ∈ bk.OE, ((l : ℕ) : WCb l) ^ n ∣ x j - v := by sorry
