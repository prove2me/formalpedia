-- Prove2me | Theorems.hex_f1.hex_37.Thm_GlobalTheory_CartanFrame_exists_frame_of_isCartan
-- name    : GlobalTheory.CartanFrame.exists_frame_of_isCartan
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:00:36.917076+00:00
-- url     : https://prove2.me/theorems/f137b775-ae7b-58a9-a0c8-31613ee6eba5
-- title:
--   Cartan Frame: exists frame of is Cartan
-- statement:
--   The Cartan Frame construction uses the exists frame of is Cartan property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewHermitianRealPlaceSignatureNormal.lean#L117-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewHermitianRealPlaceSignatureNormal.lean#L117-L160

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_5d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFundamentalDomainMulRight
import Definitions.hex_25.hex_b8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_AdelicIsomorphismStatement
import Definitions.hex_45.hex_c4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_UnitaryPointsRankZeroSubsingleton
import Definitions.hex_e6.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BridgeSIsBridge
import Definitions.hex_04.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianRealPlaceSignatureNormal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThetaCplV
open Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CartanFrame

theorem GlobalTheory.CartanFrame.exists_frame_of_isCartan {n : ℕ} (H θ : Matrix (Fin n) (Fin n) ℂ) (hH : Hᴴ = H) (hc : IsCartan H θ)
    (a : ℝ) (ha : a ≠ 0) :
    ∃ (ε : Fin n → Bool) (P : Matrix (Fin n) (Fin n) ℂ), IsUnit P ∧ Pᴴ * ((a : ℂ) • Hᵀ) * P = Formalism.REAL.Jm ε ∧
      (P⁻¹ * θ * P = Formalism.REAL.Jm ε ∨ P⁻¹ * θ * P = -Formalism.REAL.Jm ε) := by sorry
