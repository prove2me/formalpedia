-- Prove2me | Theorems.hex_fa.hex_a4.Thm_GlobalTheory_SplitEmb_triMat_mul
-- name    : GlobalTheory.SplitEmb.triMat_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T05:44:45.876114+00:00
-- url     : https://prove2.me/theorems/faa48d1e-5acb-565d-8b48-283c52390bcf
-- title:
--   Split Emb: tri Mat mul
-- statement:
--   The Split Emb construction uses the tri Mat mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHomTrivOutsideLoc.lean#L23-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHomTrivOutsideLoc.lean#L23-L37

import Mathlib
import Definitions.hex_8f.hex_39.Def_Formalism_LocalToGlobal_GaloisLevelStructure_DefsAut
import Definitions.hex_78.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdelicUnitaryTrivialOutsideSplitPlaceLocEq
import Definitions.hex_99.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHomTrivOutsideLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2
noncomputable section
open GlobalTheory GlobalTheory.SplitEmb
open GlobalTheory.SplitLift
variable {n : ℕ} {K : Type*} (A : Type*) [CommRing K] [CommRing A]

theorem GlobalTheory.SplitEmb.triMat_mul (M N : GL (Fin n) K) : triMat A (M * N) = triMat A M * triMat A N := by sorry
