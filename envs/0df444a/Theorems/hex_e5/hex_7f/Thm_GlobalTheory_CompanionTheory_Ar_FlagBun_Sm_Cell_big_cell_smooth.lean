-- Prove2me | Theorems.hex_e5.hex_7f.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Sm_Cell_big_cell_smooth
-- name    : GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.Cell.big_cell_smooth
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:26:39.274463+00:00
-- url     : https://prove2.me/theorems/e57fb290-1489-4866-aaf2-f10c8d99bad8
-- title:
--   Cell: big cell smooth
-- statement:
--   The Cell construction uses the big cell smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FrameMatricesRegularGeneric.lean#L27-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FrameMatricesRegularGeneric.lean#L27-L169

import Mathlib
import Definitions.hex_f0.hex_17.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUnitOfSumEqOne
import Definitions.hex_c3.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NormalizedMinorExtendsStatement
import Definitions.hex_0f.hex_79.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsPermNormalizedMinorsStatement
import Definitions.hex_dd.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LuDecompositionOfMinorsStatement
import Definitions.hex_cc.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AlgebraicIndependentOfAdjoinStatement
import Definitions.hex_81.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalizationClosureSmoothStatement
import Definitions.hex_d6.hex_91.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalizationClosureEqualStatement
import Definitions.hex_27.hex_50.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameMatricesRegularGeneric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Sm GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.Cell
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Sm GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.Cell

theorem GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.Cell.big_cell_smooth : ∀ (Ω : Type) [Field Ω] (S : Type) [Fintype S] (r n : S → ℕ) (R : Subring Ω) (O : Subring (GenField Ω r)) [IsLocalRing O] (T : ∀ s, Matrix (Fin (r s)) (Fin (r s)) Ω) (M : ∀ s, Matrix (Fin (n s)) (Fin (r s)) Ω) (N : ∀ s, Matrix (Fin (r s)) (Fin (n s)) Ω) (J : (q : Σ s, Fin (r s)) → Fin ((q.2 : ℕ) + 1) → Fin (n q.1)), (∀ a ∈ R, algebraMap Ω (GenField Ω r) a ∈ O) → (∀ s, (T s).det ≠ 0) → (∀ s j l, M s j l ∈ R) → (∀ s l j, N s l j ∈ R) → (∀ s, N s * M s = 1) → (∀ q, stepMinor (flagB M T q.1) q.2 (J q) ≠ 0) → (∀ (q : Σ s, Fin (r s)) (J' : Fin ((q.2 : ℕ) + 1) → Fin (n q.1)), stepMinor (flagB M T q.1) q.2 J' / stepMinor (flagB M T q.1) q.2 (J q) ∈ O) → ∃ t ∈ ratioRing R (flagB M T) J, t ≠ 0 ∧ t ∈ O ∧ t⁻¹ ∈ O ∧ ∃ h : ∀ a ∈ R, algebraMap Ω (GenField Ω r) a ∈ locSub (ratioRing R (flagB M T) J) t, (((algebraMap Ω (GenField Ω r)).comp R.subtype).codRestrict (locSub (ratioRing R (flagB M T) J) t) (fun a => h a a.2)).Smooth := by sorry
