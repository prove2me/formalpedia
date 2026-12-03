-- Prove2me | Theorems.hex_fe.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_Ht_TopLower_i5_of_hasRef_of_fibreInput
-- name    : GlobalTheory.CompanionTheory.Ar.Ht.TopLower.i5_of_hasRef_of_fibreInput
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T23:31:37.74846+00:00
-- url     : https://prove2.me/theorems/fec436c1-9296-5b0b-8cbf-2a7813ee5f8a
-- title:
--   Top Lower: i5 of has Ref of fibre Input
-- statement:
--   The Top Lower construction uses the i5 of has Ref of fibre Input property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TowerI5OfFibreInput.lean#L10-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TowerI5OfFibreInput.lean#L10-L15

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_ed.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RefLowerOfFibreInputStatement
import Definitions.hex_66.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TowerI5OfReferenceStatement
import Definitions.hex_3c.hex_25.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TowerI5OfFibreInput
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Ht GlobalTheory.CompanionTheory.Ar.Ht.TopLower

theorem GlobalTheory.CompanionTheory.Ar.Ht.TopLower.i5_of_hasRef_of_fibreInput : ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (j k : ℕ) (T : RootTower Ψ (j + 1 + (k + 1)))
    (II : IntersectionSystem) (R : T.Comp → RootModel Ψ (j + 1 + (k + 1))), IsIntersectionSystem II → HasRef T R →
    (∀ c, AmpleQ (R c).y (R c).A.a ∧ FlatUnit (R c) ∧ FibreInput (R c)) → T.I5 II := by sorry
