-- Prove2me | Theorems.hex_e9.hex_8a.Thm_GlobalTheory_CapFrame_qdet_frame_mem_adjoin
-- name    : GlobalTheory.CapFrame.qdet_frame_mem_adjoin
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T23:47:26.895748+00:00
-- url     : https://prove2.me/theorems/e98aa087-48cc-578a-8232-767fb9d2578c
-- title:
--   Cap Frame: qdet frame mem adjoin
-- statement:
--   The Cap Frame construction uses the qdet frame mem adjoin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuantumDetCentralCoeffsConj.lean#L41-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuantumDetCentralCoeffsConj.lean#L41-L51

import Mathlib
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_96.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNilRad
import Definitions.hex_0c.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_QdetPolyMapMonic
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_88.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffMemSubmoduleOfComplexPolyValuesMemStatement
import Definitions.hex_fa.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuantumDetCentralCoeffsConj
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.TorFin Formalism.REAL
open GlobalTheory GlobalTheory.CapFrame
variable {n : ℕ} {A : Type} [Ring A] [Algebra ℂ A]

theorem GlobalTheory.CapFrame.qdet_frame_mem_adjoin (ρ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] A) (P P' : Matrix (Fin n) (Fin n) ℂ) (u : ℂ) :
    qdet (fun a b => ρ (P * Matrix.single a b 1 * P')) u ∈ Algebra.adjoin ℂ (Set.range ρ) := by sorry
