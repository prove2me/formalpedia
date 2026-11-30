-- Prove2me | Theorems.hex_fa.hex_31.Thm_GlobalTheory_TriangleColumns_hE_osmul_left
-- name    : GlobalTheory.TriangleColumns.hE_osmul_left
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:38:45.632906+00:00
-- url     : https://prove2.me/theorems/fa318cb4-6fb3-5bb8-b57d-9800f7b29be6
-- title:
--   Triangle Columns: h E osmul left
-- statement:
--   The Triangle Columns construction uses the h E osmul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ThetaTripleDataOfNeighbourTriple.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ThetaTripleDataOfNeighbourTriple.lean#L24-L26

import Mathlib
import Definitions.hex_0f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HESmulRight
import Definitions.hex_af.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGeneratorCmDifferentIdealScaled
import Definitions.hex_38.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaLatticeImageRationalHomLattice
import Definitions.hex_0d.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTripleDataOfNeighbourTriple
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.InertSign
open scoped BigOperators
open GlobalTheory GlobalTheory.TriangleColumns

theorem GlobalTheory.TriangleColumns.hE_osmul_left (D : D7) {n : ℕ} (a : 𝓞 D.host.E) (x y : Fin n → D.host.E) :
    hE D (a • x) y = a • hE D x y := by sorry
