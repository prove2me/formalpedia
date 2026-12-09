-- Prove2me | Theorems.hex_e3.hex_91.Thm_P2M_GlobalTheory_GLFin_Inhab_exists_isDirac__15f68a5ac4e6
-- name    : P2M_GlobalTheory_GLFin_Inhab_exists_isDirac__15f68a5ac4e6
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T02:43:28.44612+00:00
-- url     : https://prove2.me/theorems/e3913b26-26ae-5f6d-b886-3d0f573a0e21
-- title:
--   P2 M Global Theory GLFin Inhab exists is Dirac  15f68a5ac4e6: P2 M Global Theory GLFin Inhab exists is Dirac  15f68a5ac4e6
-- statement:
--   The P2 M Global Theory GLFin Inhab exists is Dirac  15f68a5ac4e6 construction uses the P2 M Global Theory GLFin Inhab exists is Dirac  15f68a5ac4e6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsDirac.lean#L159-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsDirac.lean#L159-L166

import Mathlib
import Definitions.hex_19.hex_80.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemL2OfSmoothVector
import Definitions.hex_7a.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjInvariantApproxIdentityRealLieSmoothin
import Definitions.hex_1d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsOpenIsCompact
import Definitions.hex_1c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsDirac
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Topology
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.CuspQuot GlobalTheory.AutGrowth.ApproxId GlobalTheory.GLFin
open scoped ContDiff
open GlobalTheory GlobalTheory.GLFin GlobalTheory.GLFin.Inhab
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem P2M_GlobalTheory_GLFin_Inhab_exists_isDirac__15f68a5ac4e6 (μ : Measure (GA E a)) [μ.IsHaarMeasure] (N : Set (GL (Fin a) (Cinf E))) (hN : N ∈ 𝓝 1) :
    ∃ U f, IsDirac μ U N f ∧ IsTestGL f ∧ f ≠ 0 := by sorry

alias «GlobalTheory».«GLFin».«Inhab».«exists_isDirac'» := P2M_GlobalTheory_GLFin_Inhab_exists_isDirac__15f68a5ac4e6
