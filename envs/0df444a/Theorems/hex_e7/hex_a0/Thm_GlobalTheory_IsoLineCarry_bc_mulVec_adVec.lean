-- Prove2me | Theorems.hex_e7.hex_a0.Thm_GlobalTheory_IsoLineCarry_bc_mulVec_adVec
-- name    : GlobalTheory.IsoLineCarry.bc_mulVec_adVec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:49:54.542489+00:00
-- url     : https://prove2.me/theorems/e7a001a8-14ed-520a-a203-0db7034b508b
-- title:
--   Iso Line Carry: bc mul Vec ad Vec
-- statement:
--   The Iso Line Carry construction uses the bc mul Vec ad Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WittFrameLineCosetRepresentatives.lean#L60-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WittFrameLineCosetRepresentatives.lean#L60-L64

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_ae.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RationalVectorsSameLengthOneUnitaryOrbit
import Definitions.hex_d2.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameLineCosetRepresentatives
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.IsoLineCarry
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.IsoLineCarry.bc_mulVec_adVec {n : ℕ} (h : GL (Fin n) E) (x : Fin n → E) :
    ((Formalism.UG.bc (inclR (F := F) (AF F)) h : GL (Fin n) (AF F ⊗[F] E)) : Matrix (Fin n) (Fin n) (AF F ⊗[F] E)) *ᵥ
      GlobalTheory.EisMidHt.adVec F x = GlobalTheory.EisMidHt.adVec F ((h : Matrix (Fin n) (Fin n) E) *ᵥ x) := by sorry
