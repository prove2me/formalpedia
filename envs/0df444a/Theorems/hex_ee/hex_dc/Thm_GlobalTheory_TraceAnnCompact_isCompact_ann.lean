-- Prove2me | Theorems.hex_ee.hex_dc.Thm_GlobalTheory_TraceAnnCompact_isCompact_ann
-- name    : GlobalTheory.TraceAnnCompact.isCompact_ann
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:13:09.186011+00:00
-- url     : https://prove2.me/theorems/eedc5cb8-b928-503b-ad6c-db4b8bcfb8f1
-- title:
--   Trace Ann Compact: is Compact ann
-- statement:
--   The Trace Ann Compact construction uses the is Compact ann property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceCharacterAnnihilatorCompact.lean#L27-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceCharacterAnnihilatorCompact.lean#L27-L50

import Mathlib
import Definitions.hex_a9.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UAtMemIsoB
import Definitions.hex_ea.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceCharacterAnnihilatorCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ConeSoB
open scoped TensorProduct GlobalTheory.VacAny
open Matrix
open GlobalTheory GlobalTheory.TraceAnnCompact

theorem GlobalTheory.TraceAnnCompact.isCompact_ann {K A ι : Type} [NormedField K] [ProperSpace K] [AddCommGroup A] [Module K A]
    [TopologicalSpace A] [IsModuleTopology K A] [Fintype ι] (b : Module.Basis ι K A) (c : ι → A)
    (B : A →ₗ[K] A →ₗ[K] K) (hB : ∀ i l, B (c i) l = b.repr l i) (ψ : AddChar K ℂ) (hc : Continuous ψ)
    (hψ : ψ ≠ 1) {U : Set A} (hU : U ∈ nhds (0 : A)) :
    IsCompact {l : A | ∀ t ∈ U, ψ (B t l) = 1} := by sorry
