-- Prove2me | Theorems.hex_e8.hex_52.Thm_GlobalTheory_CompanionTheory_PairMult_COU_Ts_comm
-- name    : GlobalTheory.CompanionTheory.PairMult.COU.Ts_comm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:07:27.532933+00:00
-- url     : https://prove2.me/theorems/e8521e0c-8965-582a-a1a3-e67618575381
-- title:
--   COU: Ts comm
-- statement:
--   The COU construction uses the Ts comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AnnEqZeroOfDegreeZero.lean#L217-L241
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AnnEqZeroOfDegreeZero.lean#L217-L241

import Mathlib
import Definitions.hex_35.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveWedgeHighestCoefficient
import Definitions.hex_85.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SgMulSelf
import Definitions.hex_55.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AnnEqZeroOfDegreeZero
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_3c.hex_c9.Thm_Formalism_FourierDecayAlt_P_Mx8_Ts_comm
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_9a.hex_14.Thm_GlobalTheory_CompanionTheory_RealMult_BdSqProof_cp_jacobi
import Theorems.hex_f4.hex_d3.Thm_GlobalTheory_CompanionTheory_RealMult_BdSqProof_d_sq
import Theorems.hex_a1.hex_3e.Thm_GlobalTheory_CompanionTheory_RealMult_BdSqProof_sum_cp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PairMult GlobalTheory.CompanionTheory.PairMult.COU
open GlobalTheory.CompanionTheory.PairMult
open GlobalTheory.CompanionTheory.RealMult (cp)
open GlobalTheory.CompanionTheory.RealMult.BdSqProof (d_sq sum_cp cp_jacobi)
open CompanionTheory.D.LK (Pos key)
open Formalism.REAL (GlRel)
variable {n : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.CompanionTheory.PairMult.COU.Ts_comm {E1 E2 : Fin n → Fin n → Module.End ℂ V} (h : PairRel E1 E2) (s t : Bool) (a b c d : Fin n) :
    Ts E1 E2 s a b * Ts E1 E2 t c d - Ts E1 E2 t c d * Ts E1 E2 s a b =
      (if b = c then Ts E1 E2 (s == t) a d else 0) - (if d = a then Ts E1 E2 (s == t) c b else 0) := by sorry
