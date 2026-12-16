-- Prove2me | Theorems.hex_e4.hex_c5.Thm_GlobalTheory_PolFan_Mark_mem_closure_isIndec
-- name    : GlobalTheory.PolFan.Mark.mem_closure_isIndec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:10:22.046597+00:00
-- url     : https://prove2.me/theorems/e4c52db1-ab91-516c-a210-27ac8ab0cef6
-- title:
--   Mark: mem closure is Indec
-- statement:
--   The Mark construction uses the mem closure is Indec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemClosureSumIndecomposableFaceOfAdditive.lean#L7-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemClosureSumIndecomposableFaceOfAdditive.lean#L7-L47

import Mathlib
import Definitions.hex_d6.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MarkValEqZeroOrOne
import Definitions.hex_c8.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemClosureSumIndecomposableFaceOfAdditive
import Theorems.hex_1d.hex_5e.Thm_GlobalTheory_SS_OrdProd_InSpan_closure
import Theorems.hex_7a.hex_d3.Thm_GlobalTheory_TUniq_MapBy_lab

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolFan.Mark
open GlobalTheory GlobalTheory.PolFan GlobalTheory.PolFan.Mark

theorem GlobalTheory.PolFan.Mark.mem_closure_isIndec (O : Type) [CommRing O] (bar : O → O) (ψ lab : InvFun O) (X : Type) [AddCommGroup X]
    [Module O X] [Module.Finite O X] (β : LinearMap.BilinForm ℤ X)
    (hadd : ∀ x y, InFace bar ψ lab β x → InFace bar ψ lab β y →
      InFace bar ψ lab β (x + y) ∧ ψ.evalZ (x + y) = ψ.evalZ x + ψ.evalZ y)
    (hint : ∀ x, InFace bar ψ lab β x → ∃ n : ℤ, ψ.evalZ x = n)
    (hpos : ∀ x, InFace bar ψ lab β x → x ≠ 0 → 0 < ψ.evalZ x) :
    ∀ x, InFace bar ψ lab β x → x ∈ AddSubmonoid.closure {y | IsIndec bar ψ lab β y} := by sorry
