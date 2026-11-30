-- Prove2me | Theorems.hex_e2.hex_2e.Thm_P2M_GlobalTheory_ParahoricConjBlocks_conj_toBlocks___352a67e5ae33
-- name    : P2M_GlobalTheory_ParahoricConjBlocks_conj_toBlocks___352a67e5ae33
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:38:59.442965+00:00
-- url     : https://prove2.me/theorems/e22e4990-838c-4a44-9422-1f5bcb496c21
-- title:
--   P2 M Global Theory Parahoric Conj Blocks conj to Blocks   352a67e5ae33: P2 M Global Theory Parahoric Conj Blocks conj to Blocks   352a67e5ae33
-- statement:
--   The P2 M Global Theory Parahoric Conj Blocks conj to Blocks   352a67e5ae33 construction uses the P2 M Global Theory Parahoric Conj Blocks conj to Blocks   352a67e5ae33 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ValTwoBlockParahoricInfTorusConjBlockwise.lean#L168-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ValTwoBlockParahoricInfTorusConjBlockwise.lean#L168-L173

import Mathlib
import Definitions.hex_2b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BorelParam
import Definitions.hex_4d.hex_12.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ValTwoBlockParahoricInfTorusConjBlockwise
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound
noncomputable section
open GlobalTheory GlobalTheory.ParahoricConjBlocks
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {A D : Type} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D] (ϖ : kˣ) (e : D → ℤ)
  (x : Matrix (A ⊕ D) (A ⊕ D) k)

theorem P2M_GlobalTheory_ParahoricConjBlocks_conj_toBlocks___352a67e5ae33 (i : A) (j : D) :
    (((mtor (A := A) ϖ e)⁻¹.val * x * (mtor (A := A) ϖ e).val : Matrix (A ⊕ D) (A ⊕ D) k)).toBlocks₁₂ i j =
      x.toBlocks₁₂ i j * (ϖ : k) ^ e j := by sorry

alias «GlobalTheory».«ParahoricConjBlocks».«conj_toBlocks₁₂» := P2M_GlobalTheory_ParahoricConjBlocks_conj_toBlocks___352a67e5ae33
