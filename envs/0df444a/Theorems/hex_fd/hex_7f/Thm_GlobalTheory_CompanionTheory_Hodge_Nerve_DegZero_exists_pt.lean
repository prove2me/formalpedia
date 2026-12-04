-- Prove2me | Theorems.hex_fd.hex_7f.Thm_GlobalTheory_CompanionTheory_Hodge_Nerve_DegZero_exists_pt
-- name    : GlobalTheory.CompanionTheory.Hodge.Nerve.DegZero.exists_pt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:54:53.633882+00:00
-- url     : https://prove2.me/theorems/fd7f8487-9f0a-53bf-ad8b-6d3f505b5381
-- title:
--   Deg Zero: exists pt
-- statement:
--   The Deg Zero construction uses the exists pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NerveCechDegreeZeroCompatible.lean#L20-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NerveCechDegreeZeroCompatible.lean#L20-L27

import Mathlib
import Definitions.hex_d3.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CubeResApply
import Definitions.hex_f1.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NerveCechDegreeZeroCompatible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.CompanionTheory.Hodge.Nerve
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hodge GlobalTheory.CompanionTheory.Hodge.Nerve GlobalTheory.CompanionTheory.Hodge.Nerve.DegZero
variable {R : Type} [CommRing R]
variable {C : Type} [Category.{0} C]

theorem GlobalTheory.CompanionTheory.Hodge.Nerve.DegZero.exists_pt (c : Fin (0 + 1) ⥤ C) : ∃ a, c = pt a := by sorry
