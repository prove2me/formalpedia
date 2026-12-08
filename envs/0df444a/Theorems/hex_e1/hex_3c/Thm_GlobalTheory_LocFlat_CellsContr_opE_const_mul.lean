-- Prove2me | Theorems.hex_e1.hex_3c.Thm_GlobalTheory_LocFlat_CellsContr_opE_const_mul
-- name    : GlobalTheory.LocFlat.CellsContr.opE_const_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T03:02:42.294048+00:00
-- url     : https://prove2.me/theorems/e13ca836-75a9-5fa7-8fc8-b047e16be615
-- title:
--   Cells Contr: op E const mul
-- statement:
--   The Cells Contr construction uses the op E const mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LocalFlatMapContractionSupportFinitelyManyCells.lean#L16-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LocalFlatMapContractionSupportFinitelyManyCells.lean#L16-L22

import Mathlib
import Definitions.hex_ab.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CosInj
import Definitions.hex_b2.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalDoublingIntegralOddCase
import Definitions.hex_74.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchwartzBruhatSelfAverageHeisenberg
import Definitions.hex_3b.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalZetaIntegralOpenSubgroup
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_e2.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalFlatMapContractionSupportFinitelyManyCells
import Theorems.hex_5a.hex_47.Thm_GlobalTheory_RootEx_OpELevi_opE_const_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.RootEx
noncomputable section
open GlobalTheory GlobalTheory.LocFlat GlobalTheory.LocFlat.CellsContr
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [MeasurableSpace k] [BorelSpace k]

theorem GlobalTheory.LocFlat.CellsContr.opE_const_mul {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {c : ℕ}
    (ψ : AddChar k Circle) (ν : Measure k) (p : ℕ) (C : ℂ)
    (F : Matrix (n ⊕ Fin c) (n' ⊕ Fin (c + 1)) k → ℂ) (x₀ : Matrix n n' k) :
    opE ψ ν p (fun z => C * F z) x₀ = C * opE ψ ν p F x₀ := by sorry
