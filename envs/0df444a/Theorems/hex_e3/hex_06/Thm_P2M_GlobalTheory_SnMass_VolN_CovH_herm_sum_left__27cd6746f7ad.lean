-- Prove2me | Theorems.hex_e3.hex_06.Thm_P2M_GlobalTheory_SnMass_VolN_CovH_herm_sum_left__27cd6746f7ad
-- name    : P2M_GlobalTheory_SnMass_VolN_CovH_herm_sum_left__27cd6746f7ad
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:14:20.308425+00:00
-- url     : https://prove2.me/theorems/e306da41-9256-58b1-8c1f-5b15efdda41f
-- title:
--   P2 M Global Theory Sn Mass Vol N Cov H herm sum left  27cd6746f7ad: P2 M Global Theory Sn Mass Vol N Cov H herm sum left  27cd6746f7ad
-- statement:
--   The P2 M Global Theory Sn Mass Vol N Cov H herm sum left  27cd6746f7ad construction uses the P2 M Global Theory Sn Mass Vol N Cov H herm sum left  27cd6746f7ad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CovolumeMiddleLatticeHomLatticeIdeal.lean#L312-L314
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CovolumeMiddleLatticeHomLatticeIdeal.lean#L312-L314

import Mathlib
import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
import Definitions.hex_61.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingOfBall
import Definitions.hex_21.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameDualTupleIdealsCastAdd
import Definitions.hex_ce.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralUnipotentMiddleRowMemHomLattice
import Definitions.hex_db.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeInverseDifferentPowMulLattice
import Definitions.hex_4c.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeMiddleLatticeHomLatticeIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN
open scoped TensorProduct ENNReal nonZeroDivisors
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.VolN GlobalTheory.SnMass.VolN.CovH
open GlobalTheory.HomCovolume GlobalTheory.SnMass.FrameDual GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase

theorem P2M_GlobalTheory_SnMass_VolN_CovH_herm_sum_left__27cd6746f7ad {n : ℕ} {ι : Type} (H : Matrix (Fin n) (Fin n) ℂ) (S : Finset ι) (g : ι → Fin n → ℂ)
    (y : Fin n → ℂ) : herm H (∑ c ∈ S, g c) y = ∑ c ∈ S, herm H (g c) y := by sorry

alias «GlobalTheory».«SnMass».«VolN».«CovH».«herm_sum_left'» := P2M_GlobalTheory_SnMass_VolN_CovH_herm_sum_left__27cd6746f7ad
