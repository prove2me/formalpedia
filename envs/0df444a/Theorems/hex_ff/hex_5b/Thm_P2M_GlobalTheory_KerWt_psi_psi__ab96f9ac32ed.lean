-- Prove2me | Theorems.hex_ff.hex_5b.Thm_P2M_GlobalTheory_KerWt_psi_psi__ab96f9ac32ed
-- name    : P2M_GlobalTheory_KerWt_psi_psi__ab96f9ac32ed
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:35:21.094493+00:00
-- url     : https://prove2.me/theorems/ff5b3dc0-0475-5f84-823c-5ec0868fc956
-- title:
--   P2 M Global Theory Ker Wt psi psi  ab96f9ac32ed: P2 M Global Theory Ker Wt psi psi  ab96f9ac32ed
-- statement:
--   The P2 M Global Theory Ker Wt psi psi  ab96f9ac32ed construction uses the P2 M Global Theory Ker Wt psi psi  ab96f9ac32ed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ThetaDistributionUnfolded.lean#L760-L768
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ThetaDistributionUnfolded.lean#L760-L768

import Mathlib
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_ee.hex_32.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_DualWeylPoint
import Definitions.hex_79.hex_7f.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_TensorBasis
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_ac.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ProdFinEqProdCastLE
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaDistributionUnfolded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.KerWt
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Th1.H
open MvPolynomial Formalism.L2.DIV Formalism.GradedWeylDivisibility
variable {K : Type} [Field K] {n : ℕ} {ι : Type}

theorem P2M_GlobalTheory_KerWt_psi_psi__ab96f9ac32ed (τ : ι) (p : MvPolynomial (Off ι n τ) (MvPolynomial (Fin n × Fin n) K)) : psi τ (psi' τ p) = p := by sorry

alias «GlobalTheory».«KerWt».«psi_psi'» := P2M_GlobalTheory_KerWt_psi_psi__ab96f9ac32ed
