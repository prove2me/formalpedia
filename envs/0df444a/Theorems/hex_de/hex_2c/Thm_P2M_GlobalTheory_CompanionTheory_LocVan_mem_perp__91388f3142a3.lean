-- Prove2me | Theorems.hex_de.hex_2c.Thm_P2M_GlobalTheory_CompanionTheory_LocVan_mem_perp__91388f3142a3
-- name    : P2M_GlobalTheory_CompanionTheory_LocVan_mem_perp__91388f3142a3
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:09:40.026886+00:00
-- url     : https://prove2.me/theorems/de2c3072-72af-5a24-8e1d-bf9cca40c7a5
-- title:
--   P2 M Global Theory Companion Theory Loc Van mem perp  91388f3142a3: P2 M Global Theory Companion Theory Loc Van mem perp  91388f3142a3
-- statement:
--   The P2 M Global Theory Companion Theory Loc Van mem perp  91388f3142a3 construction uses the P2 M Global Theory Companion Theory Loc Van mem perp  91388f3142a3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousConjNilSymm.lean#L90-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousConjNilSymm.lean#L90-L91

import Mathlib
import Definitions.hex_6f.hex_a2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_OnlyIsotropic
import Definitions.hex_87.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousConjNilSymm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory PositivityTheory.Rg.BcB PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocVan
variable {n : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_LocVan_mem_perp__91388f3142a3 (W : Submodule ℂ (Fin n → ℂ)) (y : Fin n → ℂ) :
    y ∈ perp (starRingEnd ℂ) W ↔ ∀ x ∈ W, star x ⬝ᵥ y = 0 := by sorry

alias «GlobalTheory».«CompanionTheory».«LocVan».«mem_perp'» := P2M_GlobalTheory_CompanionTheory_LocVan_mem_perp__91388f3142a3
