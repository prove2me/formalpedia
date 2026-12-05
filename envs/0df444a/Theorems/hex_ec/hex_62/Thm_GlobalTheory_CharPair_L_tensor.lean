-- Prove2me | Theorems.hex_ec.hex_62.Thm_GlobalTheory_CharPair_L_tensor
-- name    : GlobalTheory.CharPair.L_tensor
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T16:39:37.364035+00:00
-- url     : https://prove2.me/theorems/ec62c345-348a-5096-874e-408885e665ce
-- title:
--   Char Pair: L tensor
-- statement:
--   The Char Pair construction uses the L tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormExists.lean#L52-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormExists.lean#L52-L54

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_60.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBilinearFischerPairingMatrixEntryPolynomia
import Definitions.hex_f7.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetSNeZero
import Definitions.hex_28.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockInvariantSubspaceEquivariantProjectionStatement
import Definitions.hex_dd.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomogeneousComponentInRangeEmbeddingStatement
import Definitions.hex_75.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveRankEmbeddingStatement
import Definitions.hex_7c.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionCommutesWithEmbeddingStatement
import Definitions.hex_54.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionLowerLeftCommutesEmbeddingStatement
import Definitions.hex_d6.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionUpperLeftCommutesEmbeddingStatement
import Definitions.hex_50.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionLowerRightCommutesEmbeddingStatement
import Definitions.hex_20.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FischerPairingAdjointMixedUpperStatement
import Definitions.hex_60.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FischerPairingAdjointMixedLowerStatement
import Definitions.hex_1e.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FischerPairingAdjointUpperBlockStatement
import Definitions.hex_76.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FischerPairingAdjointLowerBlockStatement
import Definitions.hex_fa.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonzeroEquivariantPairingHasFormStatement
import Definitions.hex_18.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions.TH GlobalTheory.CharPair
open GlobalTheory GlobalTheory.CharPair

theorem GlobalTheory.CharPair.L_tensor (P Q R S : ℕ) (x : ℚ) (b : Pol P Q R 0 →ₗ[ℂ] Pol P Q 0 S →ₗ[ℂ] ℂ) (hb : b ≠ 0)
    (hinv : ∀ Z f g, b (fockAct1 P Q R 0 Z f) g + b f (fockAct1 P Q 0 S Z g) = (x : ℂ) * Z.trace * b f g) :
    GlobalTheory.RealLift.HasForm P Q R S x := by sorry
