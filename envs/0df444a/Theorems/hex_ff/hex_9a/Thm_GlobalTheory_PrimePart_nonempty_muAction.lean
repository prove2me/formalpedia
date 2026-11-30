-- Prove2me | Theorems.hex_ff.hex_9a.Thm_GlobalTheory_PrimePart_nonempty_muAction
-- name    : GlobalTheory.PrimePart.nonempty_muAction
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T12:26:35.505989+00:00
-- url     : https://prove2.me/theorems/ff9affac-f61e-523e-9ecd-0ea27b58e345
-- title:
--   Prime Part: nonempty mu Action
-- statement:
--   The Prime Part construction uses the nonempty mu Action property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalGroupRootsOfUnityTypedLieRanks.lean#L70-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalGroupRootsOfUnityTypedLieRanks.lean#L70-L81

import Mathlib
import Definitions.hex_1c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueEqZeroIffV
import Definitions.hex_14.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeBelowComplexEmbeddingLabelIsMaximalCardStatement
import Definitions.hex_75.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbeddingReducedResidueFieldBijectiveUnramifiedStatement
import Definitions.hex_e6.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogarithmicGroupLawSplitByIdempotentStatement
import Definitions.hex_05.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomKerEqIffFrobeniusTwistStatement
import Definitions.hex_23.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegersApproximatingRootOfUnityTwistsStatement
import Definitions.hex_46.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupDetPowDepthLeOfIntegralLogHomStatement
import Definitions.hex_4d.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegersActIntegralChartEigenDirectionsStatement
import Definitions.hex_86.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabelDirectionsIntegralBasisUnramifiedPrimeStatement
import Definitions.hex_c1.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusActsOnTypeAtValuationStatement
import Definitions.hex_9b.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralLogHomDiagonalOfLimitStatement
import Definitions.hex_f2.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupRootsOfUnityTypedLieRanks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PrimePart
open NumberField MvPowerSeries IsLocalRing
open ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.FGDepth GlobalTheory.CharDepth GlobalTheory.FactorDepth GlobalTheory.IndefiniteRowSideFullHecke.TypedPartSplitPrimes
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)} {d d' : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
  {U : Matrix (Fin d) κ C} {L : Matrix κ (Fin d) C}

theorem GlobalTheory.PrimePart.nonempty_muAction (G : LogFGL v d) (p h : ℕ) (ty : Fin d → ZMod h)
    (hz : ∀ z : C, z ^ (p ^ h - 1) = 1 → ∃ φ, IsIntHom G G φ (Matrix.diagonal fun b => z ^ p ^ (ty b).val)) :
    Nonempty (MuAction G p h ty) := by sorry
