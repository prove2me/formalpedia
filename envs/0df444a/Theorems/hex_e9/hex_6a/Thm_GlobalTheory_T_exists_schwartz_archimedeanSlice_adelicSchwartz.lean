-- Prove2me | Theorems.hex_e9.hex_6a.Thm_GlobalTheory_T_exists_schwartz_archimedeanSlice_adelicSchwartz
-- name    : GlobalTheory.T.exists_schwartz_archimedeanSlice_adelicSchwartz
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:27:13.004632+00:00
-- url     : https://prove2.me/theorems/e96ace13-90e7-5c66-b15f-a196a1191c0c
-- title:
--   T: exists schwartz archimedean Slice adelic Schwartz
-- statement:
--   The T construction uses the exists schwartz archimedean Slice adelic Schwartz property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsSchwartzArchimedeanSliceAdelicSchwartzStatement.lean#L7-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsSchwartzArchimedeanSliceAdelicSchwartzStatement.lean#L7-L9

import Mathlib
import Definitions.hex_17.hex_08.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSchwartzArchimedeanSliceAdelicSchwartz
import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_26.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSchwartzArchimedeanSliceAdelicSchwartzStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_schwartz_archimedeanSlice_adelicSchwartz : ∀ {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ], ∀ Φ ∈ schA F κ, ∃ g : SInf F κ, ∀ t : κ → mixedEmbedding.mixedSpace F,
    g t = Φ (fun i => (((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm (t i), (0 : FiniteAdeleRing (𝓞 F) F)) : AF F)) := by sorry
