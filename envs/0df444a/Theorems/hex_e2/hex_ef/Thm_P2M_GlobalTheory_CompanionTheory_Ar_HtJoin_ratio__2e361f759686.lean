-- Prove2me | Theorems.hex_e2.hex_ef.Thm_P2M_GlobalTheory_CompanionTheory_Ar_HtJoin_ratio__2e361f759686
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_HtJoin_ratio__2e361f759686
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:38:40.650444+00:00
-- url     : https://prove2.me/theorems/e2ef4393-6ff8-5011-ac9d-affccadff43b
-- title:
--   P2 M Global Theory Companion Theory Ar Ht Join ratio  2e361f759686: P2 M Global Theory Companion Theory Ar Ht Join ratio  2e361f759686
-- statement:
--   The P2 M Global Theory Companion Theory Ar Ht Join ratio  2e361f759686 construction uses the P2 M Global Theory Companion Theory Ar Ht Join ratio  2e361f759686 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FiniteExtensionCoordsCompare.lean#L91-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FiniteExtensionCoordsCompare.lean#L91-L98

import Mathlib
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_d8.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProjectiveModelNonempty
import Definitions.hex_7f.hex_6b.Def_Development_WeilBound_CoreStatements_VolumeEquality_RegularFunctionChartAdjoin
import Definitions.hex_36.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueDominatingMapStatement
import Definitions.hex_01.hex_af.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsNormalisationStatement
import Definitions.hex_91.hex_22.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteExtensionCoordsCompare
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HtJoin
variable {X Y : Scheme.{0}} {Ω : Type} [Field Ω] {κ κ₁ κ₂ κ₃ : Type} {s : κ → Ω} {u₁ : κ₁ → Ω} {u₂ : κ₂ → Ω} {u₃ : κ₃ → Ω}
  {π₁ : κ → κ₁} {π₂ : κ → κ₂} {π₃ : κ → κ₃}

theorem P2M_GlobalTheory_CompanionTheory_Ar_HtJoin_ratio__2e361f759686 (hs : ∀ c, s c = u₁ (π₁ c) * u₂ (π₂ c) * u₃ (π₃ c))
    (ho : ∀ c₁ c₂ c₃, ∃ c, π₁ c = c₁ ∧ π₂ c = c₂ ∧ π₃ c = c₃) {c : κ} (h : s c ≠ 0) (j : κ₂) :
    ∃ c', s c' / s c = u₂ j / u₂ (π₂ c) := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«HtJoin».«ratio₂» := P2M_GlobalTheory_CompanionTheory_Ar_HtJoin_ratio__2e361f759686
