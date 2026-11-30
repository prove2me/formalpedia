-- Prove2me | Theorems.hex_ff.hex_4d.Thm_GlobalTheory_EquivConst_hf_scal
-- name    : GlobalTheory.EquivConst.hf_scal
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:02:25.072286+00:00
-- url     : https://prove2.me/theorems/ff4db534-2049-55ec-a92b-0ee56a28e223
-- title:
--   Equiv Const: hf scal
-- statement:
--   The Equiv Const construction uses the hf scal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ConstOfGaussSign.lean#L231-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ConstOfGaussSign.lean#L231-L234

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_ac.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdxEqRelIndex
import Definitions.hex_fb.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryThetaConstantEqInverseDeterminantPhase
import Definitions.hex_22.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConstOfGaussSign
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.RatEqui GlobalTheory.InertParity
open scoped BigOperators Pointwise
noncomputable section
open GlobalTheory GlobalTheory.EquivConst
open GlobalTheory.SymConst

theorem GlobalTheory.EquivConst.hf_scal {D : D7} {N N' : ℕ} (T : Tor D) (b : D.host.E) (x y : VC D N N') :
    Hf D T (scal D N N' b x) y = Hf D T x (scal D N N' (D.host.conj b) y) := by sorry
