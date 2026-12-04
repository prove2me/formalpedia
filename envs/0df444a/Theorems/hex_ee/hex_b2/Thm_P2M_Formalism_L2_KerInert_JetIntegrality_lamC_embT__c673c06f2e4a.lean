-- Prove2me | Theorems.hex_ee.hex_b2.Thm_P2M_Formalism_L2_KerInert_JetIntegrality_lamC_embT__c673c06f2e4a
-- name    : P2M_Formalism_L2_KerInert_JetIntegrality_lamC_embT__c673c06f2e4a
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:56:15.901383+00:00
-- url     : https://prove2.me/theorems/eeb2825d-c31d-5989-8c27-0f307c4143d7
-- title:
--   P2 M Formalism L2 Ker Inert Jet Integrality lam C emb T  c673c06f2e4a: P2 M Formalism L2 Ker Inert Jet Integrality lam C emb T  c673c06f2e4a
-- statement:
--   The P2 M Formalism L2 Ker Inert Jet Integrality lam C emb T  c673c06f2e4a construction uses the P2 M Formalism L2 Ker Inert Jet Integrality lam C emb T  c673c06f2e4a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/TestVectorMemSchwartzBruhat.lean#L362-L366
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/TestVectorMemSchwartzBruhat.lean#L362-L366

import Definitions.hex_86.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementJets
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
import Definitions.hex_5b.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_ThirdClauseIntegralCombination
import Definitions.hex_5a.hex_b3.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThU
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_b7.hex_b7.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_TestVectorMemSchwartzBruhat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open Formalism.L2.KerInert.JetIntegrality
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
variable {D : D7} {N N' r : ℕ} {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p])

theorem P2M_Formalism_L2_KerInert_JetIntegrality_lamC_embT__c673c06f2e4a (τ : D.what₂.Tau) (x : D.host.E) :
    lamC lam (embT D τ x) = lam (RestC.embQ (D := D) τ x) := by sorry

alias «Formalism».«L2».«KerInert».«JetIntegrality».«lamC_embT'» := P2M_Formalism_L2_KerInert_JetIntegrality_lamC_embT__c673c06f2e4a
