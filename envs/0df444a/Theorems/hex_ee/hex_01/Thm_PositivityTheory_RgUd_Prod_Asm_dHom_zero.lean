-- Prove2me | Theorems.hex_ee.hex_01.Thm_PositivityTheory_RgUd_Prod_Asm_dHom_zero
-- name    : PositivityTheory.RgUd.Prod.Asm.dHom_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:54:17.685305+00:00
-- url     : https://prove2.me/theorems/ee0102f5-f042-4650-849f-7691a621a802
-- title:
--   Asm: d Hom zero
-- statement:
--   The Asm construction uses the d Hom zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CentralProducts/UnitarisableHypotheses/IsUnitarisableCast.lean#L96-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CentralProducts/UnitarisableHypotheses/IsUnitarisableCast.lean#L96-L99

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

theorem PositivityTheory.RgUd.Prod.Asm.dHom_zero (ψ : AddChar k Circle) : ∀ (j : ℕ) {n : ℕ} {A B : GRep k (n + j)}
    (f : A.ρ.IntertwiningMap B.ρ), (∀ v, f v = 0) → ∀ x, dHom ψ j f x = 0
  := by sorry
