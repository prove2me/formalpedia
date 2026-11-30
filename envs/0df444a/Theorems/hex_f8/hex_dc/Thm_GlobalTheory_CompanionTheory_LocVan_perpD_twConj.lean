-- Prove2me | Theorems.hex_f8.hex_dc.Thm_GlobalTheory_CompanionTheory_LocVan_perpD_twConj
-- name    : GlobalTheory.CompanionTheory.LocVan.perpD_twConj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:03:55.302913+00:00
-- url     : https://prove2.me/theorems/f8dc03e9-d334-5233-a510-96e64809b045
-- title:
--   Loc Van: perp D tw Conj
-- statement:
--   The Loc Van construction uses the perp D tw Conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousConjNilSymm.lean#L108-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousConjNilSymm.lean#L108-L113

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

theorem GlobalTheory.CompanionTheory.LocVan.perpD_twConj (d q : GL (Fin n) ℂ) (W : Submodule ℂ (Fin n → ℂ)) :
    perpD (starRingEnd ℂ) (twConj (thC n) q d) (img q⁻¹ W) =
      img q⁻¹ (perpD (starRingEnd ℂ) d W) := by sorry
