-- Prove2me | Theorems.hex_e5.hex_04.Thm_GlobalTheory_SignInvolDarboux_piInf_smul
-- name    : GlobalTheory.SignInvolDarboux.piInf_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:56:43.149233+00:00
-- url     : https://prove2.me/theorems/e5041b0e-dae3-5fd8-be86-25e142c7f4be
-- title:
--   Sign Invol Darboux: pi Inf smul
-- statement:
--   The Sign Invol Darboux construction uses the pi Inf smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsDarbouxComplexStructureTwoInvolutions.lean#L138-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsDarbouxComplexStructureTwoInvolutions.lean#L138-L140

import Mathlib
import Definitions.hex_6f.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrPairApply
import Definitions.hex_f1.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchActionReadingsCompatible
import Definitions.hex_a3.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueArchimedeanMatrixAdeleExtensionOfComStatement
import Definitions.hex_50.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealScalarArchimedeanAdeleSmulMatrixRealPlaceStatement
import Definitions.hex_f8.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDarbouxComplexStructureTwoInvolutions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.VacLn
open GlobalTheory GlobalTheory.SignInvolDarboux
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {α β : Type}

theorem GlobalTheory.SignInvolDarboux.piInf_smul {w : InfinitePlace F} (τ : EmbOver E w) (a : AF F) (z : AE F E) :
    piInf τ (a • z) = InfinitePlace.Completion.extensionEmbedding w (a.1 w) * piInf τ z := by sorry
