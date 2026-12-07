-- Prove2me | Theorems.hex_e1.hex_bb.Thm_P2M_GlobalTheory_CompanionTheory_BochIw_wR_pos__977e095a2982
-- name    : P2M_GlobalTheory_CompanionTheory_BochIw_wR_pos__977e095a2982
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:50:36.858925+00:00
-- url     : https://prove2.me/theorems/e1bbbce5-a589-5e65-a2f9-5ac869b1ffa3
-- title:
--   P2 M Global Theory Companion Theory Boch Iw w R pos  977e095a2982: P2 M Global Theory Companion Theory Boch Iw w R pos  977e095a2982
-- statement:
--   The P2 M Global Theory Companion Theory Boch Iw w R pos  977e095a2982 construction uses the P2 M Global Theory Companion Theory Boch Iw w R pos  977e095a2982 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableIwasawaPullback.lean#L45-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableIwasawaPullback.lean#L45-L46

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_60.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Th
import Definitions.hex_51.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableIwasawaPullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.DampedZetaMajorant
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BochIw
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem P2M_GlobalTheory_CompanionTheory_BochIw_wR_pos__977e095a2982 (p : Fˣ × Fˣ × GL (Fin 2) F) : 0 < wR p := by sorry

alias «GlobalTheory».«CompanionTheory».«BochIw».«wR_pos'» := P2M_GlobalTheory_CompanionTheory_BochIw_wR_pos__977e095a2982
