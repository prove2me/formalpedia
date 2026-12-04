-- Prove2me | Theorems.hex_ec.hex_7a.Thm_GlobalTheory_AdjBlock_blocks_spec
-- name    : GlobalTheory.AdjBlock.blocks_spec
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:00:19.481487+00:00
-- url     : https://prove2.me/theorems/ec7a0a0b-e286-5e0f-bc71-12ac92036745
-- title:
--   Adj Block: blocks spec
-- statement:
--   The Adj Block construction uses the blocks spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComapRangeAdjointLeBlockSum.lean#L150-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComapRangeAdjointLeBlockSum.lean#L150-L163

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_0f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClassPresBasic
import Definitions.hex_12.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormalFamilyOrthogonalDecomposition
import Definitions.hex_8b.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapRangeAdjointLeBlockSum
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Formalism.L2 Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links
open GlobalTheory GlobalTheory.AdjBlock

theorem GlobalTheory.AdjBlock.blocks_spec {L Pl : Type} [Field L] (bl : List (Pl → L)) (P : Pl) (q t : ℕ) :
    (bl.map fun ν => Col.blockPoly (ν P) q t).prod.natDegree ≤ bl.length * t ∧
      (bl.map fun ν => Col.blockPoly (ν P) q t).prod.coeff 0 = 1 := by sorry
