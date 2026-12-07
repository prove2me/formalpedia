-- Prove2me | Theorems.hex_f1.hex_a4.Thm_GlobalTheory_ThK_HypSplit_invol
-- name    : GlobalTheory.ThK.HypSplit.invol
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:17:54.133626+00:00
-- url     : https://prove2.me/theorems/f1a40f77-d1e5-5dc3-a377-e33e0a420fa0
-- title:
--   Hyp Split: invol
-- statement:
--   The Hyp Split construction uses the invol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHermitianOfSkew.lean#L11-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHermitianOfSkew.lean#L11-L14

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_27.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_PosIndexMapEqCardOfCongrDiagonal
import Definitions.hex_95.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHermitianOfSkew
import Theorems.hex_a1.hex_50.Thm_GlobalTheory_WeilM_IsQuad_invol

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.HypSplit
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ThK.HypSplit.invol (h : IsCMExt F E σ) (z : E) : σ (σ z) = z := by sorry
