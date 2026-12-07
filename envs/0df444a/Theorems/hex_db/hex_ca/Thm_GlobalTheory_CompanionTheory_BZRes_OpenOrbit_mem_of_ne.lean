-- Prove2me | Theorems.hex_db.hex_ca.Thm_GlobalTheory_CompanionTheory_BZRes_OpenOrbit_mem_of_ne
-- name    : GlobalTheory.CompanionTheory.BZRes.OpenOrbit.mem_of_ne
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:48:10.784794+00:00
-- url     : https://prove2.me/theorems/dbcab4a2-b359-547a-98d2-ae23dd7cf542
-- title:
--   Open Orbit: mem of ne
-- statement:
--   The Open Orbit construction uses the mem of ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OpenDoubleCosetCriterion.lean#L122-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OpenDoubleCosetCriterion.lean#L122-L133

import Mathlib
import Definitions.hex_c7.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EGPgTrueEqLastIff
import Definitions.hex_79.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenDoubleCosetCriterion
import Theorems.hex_85.hex_8c.Thm_GlobalTheory_SmGL_JacquetFiniteLength_two

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZRes Topology
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZRes GlobalTheory.CompanionTheory.BZRes.OpenOrbit
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.BZRes.OpenOrbit.mem_of_ne {i t : ℕ} (h : (i + 1) + t = i + t + 1) (g : GL (Fin (i + t + 1)) k) (a : Fin (i + 1))
    (ha : ((g⁻¹ : GL (Fin (i + t + 1)) k) : Matrix (Fin (i + t + 1)) (Fin (i + t + 1)) k)
      (Fin.last (i + t)) (stdSum h (Sum.inl a)) ≠ 0) :
    g ∈ dcos (parab k (two (stdSum h))) (Mir k (i + t)) (wGL k h) := by sorry
