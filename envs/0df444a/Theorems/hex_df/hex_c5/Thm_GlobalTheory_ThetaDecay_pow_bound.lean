-- Prove2me | Theorems.hex_df.hex_c5.Thm_GlobalTheory_ThetaDecay_pow_bound
-- name    : GlobalTheory.ThetaDecay.pow_bound
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T20:41:38.682171+00:00
-- url     : https://prove2.me/theorems/dfc5a801-3911-5c05-89d2-54c72566a875
-- title:
--   Theta Decay: pow bound
-- statement:
--   The Theta Decay construction uses the pow bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaMatrixCoeffRapidDecayRealFunctional.lean#L100-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaMatrixCoeffRapidDecayRealFunctional.lean#L100-L119

import Mathlib
import Definitions.hex_15.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeanXMulStarRat
import Definitions.hex_97.hex_d5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HermitianSymplecticScalars
import Definitions.hex_bd.hex_05.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaFunctionsSquareIntegrableHeisenbergUnitary
import Definitions.hex_57.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRealPlaceSymplecticFormPositiveComplexStru
import Definitions.hex_f0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfLintegralEqZero
import Definitions.hex_de.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ComplexEmbeddingHermitianQuadrupleSum
import Definitions.hex_fe.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfPderivStable
import Definitions.hex_7d.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaMatrixCoeffRapidDecayRealFunctional
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.HermitianSymplecticScalars
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.ThetaDecay
variable {D : D7}

theorem GlobalTheory.ThetaDecay.pow_bound {X F : Type*} (P : F → Prop) (Dop : F → F) (B : X → F → F → ℂ) (a : X → ℝ)
    (hD : ∀ G, P G → P (Dop G)) (h0 : ∀ G G', P G → P G' → ∃ C : ℝ, ∀ ξ, ‖B ξ G G'‖ ≤ C)
    (h1 : ∀ ξ G G', P G → P G' → |a ξ| * ‖B ξ G G'‖ ≤ ‖B ξ G (Dop G')‖ + ‖B ξ (Dop G) G'‖) :
    ∀ (m : ℕ) (G G' : F), P G → P G' → ∃ C : ℝ, ∀ ξ, |a ξ| ^ m * ‖B ξ G G'‖ ≤ C := by sorry
