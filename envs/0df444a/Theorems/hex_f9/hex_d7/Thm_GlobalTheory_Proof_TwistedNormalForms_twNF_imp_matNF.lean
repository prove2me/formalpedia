-- Prove2me | Theorems.hex_f9.hex_d7.Thm_GlobalTheory_Proof_TwistedNormalForms_twNF_imp_matNF
-- name    : GlobalTheory.Proof.TwistedNormalForms.twNF_imp_matNF
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T06:53:26.854279+00:00
-- url     : https://prove2.me/theorems/f9d7eeba-aa1d-59b3-87a5-61a460b1bbc0
-- title:
--   Twisted Normal Forms: tw NF imp mat NF
-- statement:
--   The Twisted Normal Forms construction uses the tw NF imp mat NF property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TwistedNormalForms.lean#L62-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TwistedNormalForms.lean#L62-L103

import Mathlib
import Definitions.hex_07.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_IdxMatNF
import Definitions.hex_48.hex_11.Def_Formalism_LocalToGlobal_Columns_ChainTw
import Definitions.hex_b5.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ToLinNfMatEqSumNfGen
import Definitions.hex_7d.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LatticeSandwichOfLatticeNormalForm
import Definitions.hex_72.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistedNormalForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.TwistedNormalForms
open GlobalTheory.IndefiniteRowSideFullHecke.SandwichNormalForm GlobalTheory.QNormal

theorem GlobalTheory.Proof.TwistedNormalForms.twNF_imp_matNF : ∀ (X : Fields) (Pr : Primes X) (R : Ranks) (j : ℕ) (P : HeightOneSpectrum (𝓞 X.E)),
    P ∉ Pr.vGs → ∀ h : AutY X R j, TwNF (Pr := Pr) j P h → GlobalTheory.QNF.MatNF Pr R j P h := by sorry
