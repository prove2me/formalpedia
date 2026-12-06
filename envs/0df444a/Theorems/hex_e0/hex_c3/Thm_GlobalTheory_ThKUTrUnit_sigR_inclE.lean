-- Prove2me | Theorems.hex_e0.hex_c3.Thm_GlobalTheory_ThKUTrUnit_sigR_inclE
-- name    : GlobalTheory.ThKUTrUnit.sigR_inclE
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:12:47.176697+00:00
-- url     : https://prove2.me/theorems/e0c3699b-8229-529e-9461-2fcebf9cf6d4
-- title:
--   Th KUTr Unit: sig R incl E
-- statement:
--   The Th KUTr Unit construction uses the sig R incl E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanNormalFormUnitary.lean#L54-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanNormalFormUnitary.lean#L54-L57

import Mathlib
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombineApply
import Definitions.hex_a4.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanNormalFormUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Matrix TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ThKUTrUnit
open Matrix

theorem GlobalTheory.ThKUTrUnit.sigR_inclE {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E)
    (R : Type) [CommRing R] [Algebra F R] (e : E) :
    Formalism.UG.sigR σ R (Formalism.UG.inclE (F := F) R e) = Formalism.UG.inclE (F := F) R (σ e) := by sorry
