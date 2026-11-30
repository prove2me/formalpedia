-- Prove2me | Theorems.hex_e9.hex_31.Thm_GlobalTheory_hform_gramMatrix
-- name    : GlobalTheory.hform_gramMatrix
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:34:59.236651+00:00
-- url     : https://prove2.me/theorems/e931c760-3478-51e9-b7d6-1ecdd8c55e63
-- title:
--   Global Theory: hform gram Matrix
-- statement:
--   The Global Theory construction uses the hform gram Matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HermitianLatticeCovolumeNonneg.lean#L16-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HermitianLatticeCovolumeNonneg.lean#L16-L30

import Mathlib
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_46.hex_cb.Def_Formalism_HarderNarasimhan_FinalCor
import Definitions.hex_ba.hex_ac.Def_Formalism_QuotientMetricDivisors_ReductionLemmaZero
import Definitions.hex_fd.hex_0b.Def_Formalism_QuotientMetricDivisors_FinalW
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_97.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ProdNormGramRLeProdGramDet
import Definitions.hex_54.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RatHermHermUnitAniso
import Definitions.hex_ed.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LcvNonnegOfIntegralFull
import Definitions.hex_db.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsFullLatticeOfFg
import Definitions.hex_38.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HermitianLatticeCovolumeNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DivisionValues
open scoped Matrix ComplexOrder
open GlobalTheory

theorem GlobalTheory.hform_gramMatrix {K : Type} [Field K] [StarRing K] {n j : ℕ}
    (G : Matrix (Fin n) (Fin n) K) (e : Fin j → Fin n → K) (x y : Fin j → K) :
    hform (Matrix.of fun a b => star (e a) ⬝ᵥ G *ᵥ e b) x y
      = hform G (∑ i, x i • e i) (∑ i, y i • e i) := by sorry
