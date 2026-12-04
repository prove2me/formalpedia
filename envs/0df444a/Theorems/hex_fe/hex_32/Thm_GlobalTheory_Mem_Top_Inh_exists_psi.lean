-- Prove2me | Theorems.hex_fe.hex_32.Thm_GlobalTheory_Mem_Top_Inh_exists_psi
-- name    : GlobalTheory.Mem.Top.Inh.exists_psi
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T08:27:55.689626+00:00
-- url     : https://prove2.me/theorems/fe321f62-a6d8-5c6c-867f-a1f87b2f6105
-- title:
--   Inh: exists psi
-- statement:
--   The Inh construction uses the exists psi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsBaseJointFld.lean#L19-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsBaseJointFld.lean#L19-L39

import Mathlib
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
import Definitions.hex_bf.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TrueColumnChoicesHeckeCharReferenceEqOne
import Definitions.hex_ff.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ToMapSurj
import Definitions.hex_a8.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResCharConj
import Definitions.hex_8d.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsResidueCharPow
import Definitions.hex_42.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPreHasLetters
import Definitions.hex_33.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDiagSpacesOfCh
import Definitions.hex_5b.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsRichSmall
import Definitions.hex_ac.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsBaseOfRich
import Definitions.hex_fe.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_JointQOfSmallField
import Definitions.hex_a6.hex_58.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsBaseJointFld
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Inh
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.FrobeniusOrbits Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem NumberField IsDedekindDomain

theorem GlobalTheory.Mem.Top.Inh.exists_psi (P : Pre) (l : ℕ) (hl : l.Prime) (A : Finset ℕ) :
    ∃ (Q : Finset (HeightOneSpectrum (𝓞 P.host.E))) (k : ℕ) (ψ : HChar P.host.E), IsPsi (H := P.host) l Q ψ ∧ ψ.OrderDvd (l ^ k) ∧
      Chr.IsTwist P.host (offSet P) ψ ∧ (∀ v ∈ Q, ((l : ℕ) : 𝓞 P.host.E) ∉ v.asIdeal) ∧ (∀ v ∈ Q, Ideal.absNorm v.asIdeal ∉ A) ∧
      ψ ≠ 1 := by sorry
