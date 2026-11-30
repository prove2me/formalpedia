-- Prove2me | Theorems.hex_ed.hex_11.Thm_PositivityTheory_RgUd_Prod_Asm_nd_iff
-- name    : PositivityTheory.RgUd.Prod.Asm.nd_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:32:21.801842+00:00
-- url     : https://prove2.me/theorems/ed117c56-d626-5ba6-8492-3ad4abc711a0
-- title:
--   Asm: nd iff
-- statement:
--   The Asm construction uses the nd iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CentralProducts/UnitarisableHypotheses/IsUnitarisableCast.lean#L162-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CentralProducts/UnitarisableHypotheses/IsUnitarisableCast.lean#L162-L168

import Mathlib
import Definitions.hex_e8.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_TopProdD
import Definitions.hex_9d.hex_92.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_UnitarisableHypotheses_IsUnitarisableCast
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Prod PositivityTheory.RgUd.Prod.Asm
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem PositivityTheory.RgUd.Prod.Asm.nd_iff (ψ : AddChar k Circle) {N : ℕ} (X : GRep k N) {n j : ℕ} (e : N = n + j) :
    ND ψ X j ↔ Nontrivial (derivB ψ j (X.cast e)).V := by sorry
