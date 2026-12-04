-- Prove2me | Theorems.hex_ff.hex_1f.Thm_GlobalTheory_DatumFourier_inversion
-- name    : GlobalTheory.DatumFourier.inversion
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T16:39:56.860659+00:00
-- url     : https://prove2.me/theorems/ff1f5bc4-d720-55c5-b23c-78d34670e6d9
-- title:
--   Datum Fourier: inversion
-- statement:
--   The Datum Fourier construction uses the inversion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeIsometrySignFirst.lean#L77-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeIsometrySignFirst.lean#L77-L102

import Mathlib
import Definitions.hex_b3.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenReads
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_3e.hex_79.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_ZeroNotAdmissibleOfRankPos
import Definitions.hex_c3.hex_f5.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_TransformIndicator
import Definitions.hex_32.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramMapMulInv
import Definitions.hex_c9.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SelfDualVectorPairsIntegralFrameColumns
import Definitions.hex_40.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConjPrincipalFractionalIntegralIdempotentSum
import Definitions.hex_dc.hex_42.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InverseSelfDualFrameStandardSpaceIntegral
import Definitions.hex_15.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualCoordLatticeOfSelfDualFrame
import Definitions.hex_a3.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DcOpCommOfCommute
import Definitions.hex_06.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsDualFamilySelfDualHermitianSpace
import Definitions.hex_33.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_StdCharFinitePartRationalEqExpTrace
import Definitions.hex_66.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeIsometrySignFirst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.DatumFourier
open NumberField Complex ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.AdTh GlobalTheory.LevelPairing
open scoped Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} (l : Geo.Tor.Level H)

theorem GlobalTheory.DatumFourier.inversion {n : ℕ} [Fintype (Fin n → LevQ Dw l)] (φ : (Fin n → LevQc Dw l) → ℂ) (x : Fin n → Dw.La) :
    ∑ q : Fin n → LevQ Dw l, ((Nat.card (Fin n → LevQ Dw l) : ℂ)⁻¹ * hatC l φ q) *
      zM l ^ (-pairL (l := l) x (fun b => levRep (q b))) = φ fun b => Submodule.Quotient.mk (x b) := by sorry
