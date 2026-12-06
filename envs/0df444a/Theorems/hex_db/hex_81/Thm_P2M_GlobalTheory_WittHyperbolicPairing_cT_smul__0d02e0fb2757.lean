-- Prove2me | Theorems.hex_db.hex_81.Thm_P2M_GlobalTheory_WittHyperbolicPairing_cT_smul__0d02e0fb2757
-- name    : P2M_GlobalTheory_WittHyperbolicPairing_cT_smul__0d02e0fb2757
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:42:08.804484+00:00
-- url     : https://prove2.me/theorems/db812e04-f9ff-5da5-a009-c618b1dc1040
-- title:
--   P2 M Global Theory Witt Hyperbolic Pairing c T smul  0d02e0fb2757: P2 M Global Theory Witt Hyperbolic Pairing c T smul  0d02e0fb2757
-- statement:
--   The P2 M Global Theory Witt Hyperbolic Pairing c T smul  0d02e0fb2757 construction uses the P2 M Global Theory Witt Hyperbolic Pairing c T smul  0d02e0fb2757 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsotropicVectorNonzeroPairings.lean#L32-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsotropicVectorNonzeroPairings.lean#L32-L34

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_af.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPurelyImaginaryElement
import Definitions.hex_b3.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHermNDSmulSkewForm
import Definitions.hex_ba.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicVectorNonzeroPairings
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open GlobalTheory GlobalTheory.WittHyperbolicPairing
variable {E : Type} [Field E] {n : ℕ}

theorem P2M_GlobalTheory_WittHyperbolicPairing_cT_smul__0d02e0fb2757 (σ : E →+* E) (c : E) (a : Matrix (Fin n) (Fin 1) E) :
    Formalism.UG.cT σ (c • a) = σ c • Formalism.UG.cT σ a := by sorry

alias «GlobalTheory».«WittHyperbolicPairing».«cT_smul'» := P2M_GlobalTheory_WittHyperbolicPairing_cT_smul__0d02e0fb2757
